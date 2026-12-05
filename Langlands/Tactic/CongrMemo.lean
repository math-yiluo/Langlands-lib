import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.CongrTheorems

/-!
# Closing a goal by a congruence proof along shared subterms

`congr_memo h` closes a goal `G` with a term `h : H` when `H` and `G` have the same application
structure down to leaves at which they differ, and each pair of differing leaves is either a pair
of proofs or a pair of closed definitionally equal terms. The goal may be a proposition or a type
of data: `H` and `G` lie in a common sort `Sort u`, and the tactic fails otherwise. It builds a
proof of `H ≍ G` by `hcongr` congruence lemmas (`Lean.Meta.mkHCongrWithArity`) along the common
application structure, with `proof_irrel_heq` at pairs of proofs and `HEq.refl` at pairs of
definitionally equal terms, and closes the goal with `Eq.mp (eq_of_heq p) h`, where `eq_of_heq`
is taken at level `u + 1` (it equates the types `H G : Sort u`) and `Eq.mp` at level `u`.

The traversal descends into two applications `f a₁ … aₙ` and `f b₁ … bₙ` of a common head only
when `mkHCongrWithArity f n` builds an `hcongr` theorem of `f` with `n` arguments. This fails
when the type of `f` shows fewer than `n` arguments before earlier arguments are reduced, for
instance when the result type of `f` is a family that becomes a function type only at particular
values of an earlier argument; such a pair of applications is then compared as a whole by
definitional equality, like any other leaf.

The kernel then compares only the differing leaves. This matters when `exact h` is correct but its
kernel check is too expensive: for an application whose head is a projection of a structure, such
as `CategoryStruct.comp`, `Functor.obj` or `Functor.map`, the kernel may reduce both sides before
it compares the arguments, and when the structure arguments are large concrete terms this
reduction can exceed every heartbeat limit, although the two sides differ only in a few small
places.

The traversal memoizes its result for each distinct pair of subterms that it compares, and caches
the `hcongr` lemmas by head function and arity. Its cost therefore depends on the number of
distinct pairs of subterms that the common application structure aligns, which can exceed the
number of distinct subterms of `H` and `G`, and on the cost of the definitional equality checks
at the leaves.
-/

open Lean Meta Elab Tactic

namespace Langlands.Tactic.CongrMemo

/-- Remove all metadata annotations from an expression. -/
partial def stripMData (e : Expr) : Expr :=
  e.replace fun t ↦ if let .mdata _ b := t then some (stripMData b) else none

/-- State of `heqProof`: the memoized results, the cached `hcongr` lemmas, and counters for the
report of `congr_memo?`. -/
structure CSt where
  /-- Results of `heqProof` on pairs already visited. -/
  memo : Std.HashMap (Expr × Expr) (Option Expr) := {}
  /-- The `hcongr` lemmas already requested, by head function and arity: the lemma, or `none`
  when `mkHCongrWithArity` could not build it. -/
  lemmas : Std.HashMap (Expr × Nat) (Option CongrTheorem) := {}
  /-- Number of congruence steps in the proof. -/
  nodes : Nat := 0
  /-- Number of pairs of differing proofs. -/
  proofLeaves : Nat := 0
  /-- The pairs of differing terms that are not proofs. -/
  dataLeaves : Array (Expr × Expr) := #[]

/-- The `hcongr` theorem of `f` with `n` arguments, cached; `none` when `mkHCongrWithArity` fails,
for instance when the type of `f` shows fewer than `n` arguments before its earlier arguments are
reduced. -/
def getHCongr? (f : Expr) (n : Nat) : StateRefT CSt MetaM (Option CongrTheorem) := do
  if let some t := (← get).lemmas[(f, n)]? then return t
  let t ← (observing? (mkHCongrWithArity f n) : MetaM (Option CongrTheorem))
  modify fun s ↦ { s with lemmas := s.lemmas.insert (f, n) t }
  return t

/-- A proof of `a ≍ b`, or `none` when `a == b`, built by `hcongr` congruence along the common
application structure of `a` and `b`. The leaves are closed proofs (by `proof_irrel_heq`) and
closed definitionally equal terms (by `HEq.refl`). Two applications of a common head whose
`hcongr` theorem at their arity is unavailable are compared as a leaf. The result for each
distinct pair of subterms is memoized, so each such pair is processed once. -/
partial def heqProof (a b : Expr) : StateRefT CSt MetaM (Option Expr) := do
  if a == b then return none
  if let some r := (← get).memo[(a, b)]? then return r
  let r ← heqProofCore a b
  modify fun s ↦ { s with memo := s.memo.insert (a, b) r }
  return r
where
  /-- The uncached step of `heqProof`. -/
  heqProofCore (a b : Expr) : StateRefT CSt MetaM (Option Expr) := do
    if a.hasLooseBVars || b.hasLooseBVars then
      throwError "congr_memo: differing terms under a binder{indentExpr a}\nand{indentExpr b}"
    if (← isProof a) && (← isProof b) then
      modify fun s ↦ { s with proofLeaves := s.proofLeaves + 1 }
      return some (mkApp4 (mkConst ``proof_irrel_heq) (← inferType a) (← inferType b) a b)
    let fa := a.getAppFn
    let fb := b.getAppFn
    let as := a.getAppArgs
    let bs := b.getAppArgs
    if fa == fb && as.size == bs.size && as.size > 0 then
      -- Without an `hcongr` theorem at this arity, `a` and `b` are compared as a leaf below.
      if let some thm ← getHCongr? fa as.size then
        let mut ps : Array (Option Expr) := #[]
        for i in [:as.size] do
          ps := ps.push (← heqProof as[i]! bs[i]!)
        if ps.all Option.isNone then return none
        modify fun s ↦ { s with nodes := s.nodes + 1 }
        let mut args : Array Expr := #[]
        for i in [:as.size] do
          let x := as[i]!
          let y := bs[i]!
          args := args.push x |>.push y
          let pf ← match ps[i]!, thm.argKinds[i]! with
            | none, .eq => mkEqRefl x
            | none, _ => mkHEqRefl x
            | some p, .eq => do
              let α ← inferType x
              pure (mkApp4 (mkConst ``eq_of_heq [← getLevel α]) α x y p)
            | some p, _ => pure p
          args := args.push pf
        return some (mkAppN thm.proof args)
    unless (← isDefEq a b) do
      throwError "congr_memo: the terms differ at{indentExpr a}\nand{indentExpr b}"
    modify fun s ↦ { s with dataLeaves := s.dataLeaves.push (a, b) }
    let α ← inferType a
    return some (mkApp2 (mkConst ``HEq.refl [← getLevel α]) α a)

/-- Close the main goal `G` with `h : H` by a congruence proof of `H = G`, where `H` and `G` lie in
a common sort `Sort u` (a proposition or a type of data); with `report`, log the size of the proof
and the first pairs of differing terms that are not proofs. -/
def congrMemo (h : Expr) (report : Bool) : TacticM Unit := do
  let g ← getMainGoal
  let H := stripMData (← instantiateMVars (← inferType h))
  let G := stripMData (← instantiateMVars (← g.getType))
  let (p?, st) ← (heqProof H G).run {}
  if report then
    let mut log := s!"{st.nodes} congruence nodes, {st.proofLeaves} proof leaves, " ++
      s!"{st.dataLeaves.size} data leaves\n"
    for (a, b) in st.dataLeaves.toList.take 8 do
      let opts := fun (o : Options) ↦ (o.set `pp.maxSteps (80 : Nat)).setBool `pp.proofs false
      let pa ← withOptions opts (do return toString (← ppExpr a))
      let pb ← withOptions opts (do return toString (← ppExpr b))
      log := log ++ s!"  leaf: {pa.take 200}\n   vs: {pb.take 200}\n"
    logInfo log
  match p? with
  | none => g.assign h
  | some p =>
    -- `H` and `G` are types of the same sort `Sort u`, which may be `Prop` or a universe of data.
    let u ← getLevel H
    unless ← isLevelDefEq u (← getLevel G) do
      throwError "congr_memo: the types{indentExpr H}\nand{indentExpr G}\nlie in different sorts"
    let u ← instantiateLevelMVars u
    let e := mkApp4 (mkConst ``eq_of_heq [.succ u]) (.sort u) H G p
    g.assign (mkApp4 (mkConst ``Eq.mp [u]) H G e h)
  replaceMainGoal []

/-- `congr_memo h` closes the goal with `h` when the type of `h` and the goal lie in the same sort
and differ only by closed proofs and closed definitionally equal terms, by a congruence proof
whose kernel check compares only the differing leaves. The goal may be a proposition or a type of
data. -/
elab "congr_memo " h:term : tactic => withMainContext do
  congrMemo (← elabTerm h none) false

/-- `congr_memo? h` is `congr_memo h`, logging the size of the congruence proof and the first
pairs of differing terms that are not proofs. -/
elab "congr_memo? " h:term : tactic => withMainContext do
  congrMemo (← elabTerm h none) true

end Langlands.Tactic.CongrMemo
