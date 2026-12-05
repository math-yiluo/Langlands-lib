import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.CongrTheorems

/-!
# Applying a lemma by structural matching of its conclusion

`apply_syntactic e` closes the main goal `G` with `e` applied to new metavariables `?x₁ … ?xₙ`,
one for each leading `∀` of the type of `e`. The conclusion `C[?x₁, …, ?xₙ]` of `e` is matched
against `G` by a structural walk (`matchSyntactic`) instead of a unification `C =?= G`:

* equal subterms are accepted;
* an unassigned metavariable of the conclusion is assigned the corresponding subterm of `G`,
  without comparing its type with the type of the subterm;
* two applications with the same head constant (with the same number of universe levels, which
  are unified) or the same head local variable and the same number of arguments are matched
  argument by argument, from the last argument to the first, and so are two projections with the
  same structure and index;
* any other pair of subterms is **closed** if the subterm of the conclusion contains no
  unassigned metavariable, and **open** otherwise. A closed pair is accepted without a
  comparison. An open pair is postponed until the rest of the walk is done; it is then walked
  again if its metavariables have been assigned meanwhile, and otherwise compared by `isDefEq`.

Metavariables that occur only in the types of other metavariables are determined by walking,
in the same way, the type of each assigned metavariable against the inferred type of its value.
The metavariables that remain unassigned become the new goals, in the order of the binders of
`e`. The tactic checks neither the closed pairs nor the types of the assignments: the kernel
checks the proof term when the declaration is added, and a pair that is not definitionally equal
makes that check fail, with an error at the declaration rather than at the tactic.

The tactic is meant for goals that are large terms built from derived functors in which the same
category or object occurs in several presentations that are definitionally equal but not
syntactically equal, for instance with two different instance terms for the same structure, or
with an object written once through an abbreviation and once unfolded. A unification `C =?= G`
assigns the metavariables of `C` at the first occurrence it meets and compares every later
occurrence, and the types of the assigned terms, with the assigned value; each comparison of two
presentations may unfold the derived functors far, and the elaborator repeats such comparisons
where the kernel, which compares the same pairs once the proof term is complete, does not.
-/

namespace Langlands.Tactic.ApplySyntactic

open Lean Meta Elab Tactic

/-- The state of the walk: the pairs already matched and the postponed open pairs. -/
structure State where
  matched : Std.HashSet (Expr × Expr) := {}
  postponed : Array (Expr × Expr) := #[]

/-- Whether `p` and `e` are applications with the same head constant (whose universe levels are
then unified) or the same head local variable and the same number of arguments. -/
def sameHead (p e : Expr) : MetaM Bool := do
  unless p.isApp && e.isApp && p.getAppNumArgs == e.getAppNumArgs do return false
  match p.getAppFn, e.getAppFn with
  | .const n₁ ls₁, .const n₂ ls₂ =>
    if n₁ == n₂ && ls₁.length == ls₂.length then
      (List.zip ls₁ ls₂).allM fun (a, b) => isLevelDefEq a b
    else pure false
  | .fvar a, .fvar b => pure (a == b)
  | _, _ => pure false

/-- Walk the pattern `p`, whose metavariables may be assigned, against the term `e`. -/
partial def matchSyntactic (p e : Expr) : StateRefT State MetaM Unit := do
  let p := (← instantiateMVars p).consumeMData
  let e := e.consumeMData
  if p == e then return
  if (← get).matched.contains (p, e) then return
  if let .mvar m := p then
    unless ← m.isDelayedAssigned do
      m.assign e
      return
  if ← sameHead p e then
    let ap := p.getAppArgs
    let ae := e.getAppArgs
    -- last arguments first: explicit arguments determine the implicit ones
    for j in [0:ap.size] do
      let i := ap.size - 1 - j
      matchSyntactic ap[i]! ae[i]!
    modify fun s => { s with matched := s.matched.insert (p, e) }
    return
  if let .proj n₁ i₁ s₁ := p then
    if let .proj n₂ i₂ s₂ := e then
      if n₁ == n₂ && i₁ == i₂ then
        matchSyntactic s₁ s₂
        return
  if p.hasExprMVar then
    modify fun s => { s with postponed := s.postponed.push (p, e) }

/-- Treat the postponed open pairs: walk again those whose metavariables have been assigned
since they were postponed, accept those that have become closed, and compare the others by
`isDefEq`. -/
partial def treatPostponed : StateRefT State MetaM Unit := do
  let ps := (← get).postponed
  if ps.isEmpty then return
  modify fun s => { s with postponed := #[] }
  for (p, e) in ps do
    let p' ← instantiateMVars p
    if !p'.hasExprMVar then
      continue
    else if p' != p then
      matchSyntactic p' e
    else
      unless ← isDefEq p' e do
        throwError "apply_syntactic: the subterm{indentExpr p'}\nof the conclusion does not \
          unify with the subterm{indentExpr e}\nof the goal"
  treatPostponed

/-- Determine the metavariables that occur only in the types of other metavariables: for each
assigned metavariable of `mvs` whose type still contains unassigned metavariables, walk its type
against the inferred type of its value. -/
def matchTypes (mvs : Array Expr) : StateRefT State MetaM Unit := do
  for x in mvs do
    let x' ← instantiateMVars x
    if x'.isMVar then continue
    let ty ← instantiateMVars (← inferType x)
    if ty.hasExprMVar then
      matchSyntactic ty (← inferType x')

/-- `apply_syntactic e` closes the main goal with `e` applied to new metavariables, matching the
conclusion of `e` against the goal structurally (`matchSyntactic`). Closed subterms that differ
are left to the kernel. The unassigned metavariables become the new goals. -/
syntax (name := applySyntactic) "apply_syntactic " term : tactic

@[tactic applySyntactic]
def evalApplySyntactic : Tactic := fun stx => do
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let e ← instantiateMVars (← elabTerm stx[1] none true)
    let ty ← instantiateMVars (← inferType e)
    let (mvs, _, concl) ← forallMetaTelescope ty
    let ((), _) ← (do matchSyntactic concl tgt; matchTypes mvs; treatPostponed).run {}
    let pf ← instantiateMVars (mkAppN e mvs)
    goal.assign pf
    let gs ← getMVarsNoDelayed pf
    replaceMainGoal gs.toList

/-! ### Closing the goal through a congruence proof -/

/-- The heartbeat budget (in thousands) of the comparison of two subterms at which the
conclusion and the goal differ. -/
def leafHeartbeats : Nat := 20000

/-- Whether `p` and `e` are definitionally equal by `isDefEq`, within the budget
`leafHeartbeats`; a failure, an error and an exhausted budget all count as `false`. No
metavariable is assigned. -/
def leafDefEq (p e : Expr) : MetaM Bool := do
  let now ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context
      ({ · with maxHeartbeats := leafHeartbeats * 1000, initHeartbeats := now })
      (withoutModifyingState (withNewMCtxDepth (isDefEq p e))))
    fun _ => pure false

/-- The state of the construction of a congruence proof: the `hcongr` theorems already built,
indexed by head function and number of arguments, and the results already obtained, indexed by
the two sides and the kind of equality. -/
structure CongrState where
  thms : Std.HashMap (Expr × Nat) (Option CongrTheorem) := {}
  proofs : Std.HashMap (Expr × Expr × Bool) (Option Expr) := {}
  /-- The pairs of different subterms closed by a reflexivity proof. -/
  leaves : Array (Expr × Expr) := #[]

/-- The `hcongr` theorem of `f` with `n` arguments, if it can be built. -/
def hcongrThm (f : Expr) (n : Nat) : StateRefT CongrState MetaM (Option CongrTheorem) := do
  if let some t := (← get).thms[(f, n)]? then return t
  let t ← try some <$> mkHCongrWithArity f n catch _ => pure none
  modify fun s => { s with thms := s.thms.insert (f, n) t }
  return t

/-- A proof that `p` and `e` are equal, built along their common structure: a proof of
`@Eq α p e` if `heq` is `false` and of `HEq p e`, with `p : α`, if `heq` is `true`.

Where `p` and `e` are applications of the same function to the same number of arguments, the
proof applies the `hcongr` theorem of the function to proofs for the arguments. Where they are
not, or where the arguments are not all equal although `p` and `e` may be (as for
`F.obj (G.obj X)` and `(G ⋙ F).obj X`), the proof is a reflexivity proof, which the kernel
checks by comparing `p` with `e`; such a pair is first compared by `leafDefEq`, and the result
is `none` if that comparison fails, so that the reflexivity proof is moved to an enclosing pair.
-/
partial def congrProof (p e : Expr) (heq : Bool) (α : Expr) :
    StateRefT CongrState MetaM (Option Expr) := do
  let p := p.consumeMData
  let e := e.consumeMData
  if let some pf := (← get).proofs[(p, e, heq)]? then return pf
  let refl : MetaM Expr := do
    let u ← getLevel α
    if heq then return mkApp2 (mkConst ``HEq.refl [u]) α p
    else return mkApp2 (mkConst ``Eq.refl [u]) α p
  let mut res : Option Expr := none
  if p == e then
    res := some (← refl)
  else if p.isApp && e.isApp && p.getAppNumArgs == e.getAppNumArgs &&
      p.getAppFn == e.getAppFn && (p.getAppFn.isConst || p.getAppFn.isFVar) then
    let ap := p.getAppArgs
    let ae := e.getAppArgs
    if let some thm ← hcongrThm p.getAppFn ap.size then
      let mut ty := thm.type
      let mut args : Array Expr := #[]
      let mut ok := true
      for i in [0:ap.size] do
        if ok then
          match ty with
          | .forallE _ _ b₁ _ =>
            match b₁.instantiate1 ap[i]! with
            | .forallE _ _ b₂ _ =>
              match b₂.instantiate1 ae[i]! with
              | .forallE _ H b₃ _ =>
                let sub : Option (Bool × Expr) :=
                  match H.eq?, H.heq? with
                  | some (A, _, _), _ => some (false, A)
                  | _, some (A, _, _, _) => some (true, A)
                  | _, _ => none
                match sub with
                | some (hq, A) =>
                  match ← congrProof ap[i]! ae[i]! hq A with
                  | some h =>
                    ty := b₃.instantiate1 h
                    args := args.push ap[i]! |>.push ae[i]! |>.push h
                  | none => ok := false
                | none => ok := false
              | _ => ok := false
            | _ => ok := false
          | _ => ok := false
      if ok && ty.heq?.isSome then
        let thmPf := mkAppN thm.proof args
        if heq then
          res := some thmPf
        else
          let u ← getLevel α
          res := some (mkApp4 (mkConst ``eq_of_heq [u]) α p e thmPf)
  if res.isNone then
    if ← leafDefEq p e then
      res := some (← refl)
      modify fun s => { s with leaves := s.leaves.push (p, e) }
  modify fun s => { s with proofs := s.proofs.insert (p, e, heq) res }
  return res

/-- Rebuild the application `pf = f a₁ … aₙ`, replacing each proof argument `aᵢ` whose inferred
type `Tᵢ'` is not syntactically the type `Tᵢ` of the binder of `f` by `Eq.mp hᵢ aᵢ`, with
`hᵢ : Tᵢ' = Tᵢ` built by `congrProof`. Returns the new application and its type, read off the
type of `f`. -/
def castProofArgs (pf : Expr) : StateRefT CongrState MetaM (Expr × Expr) := do
  let fn := pf.getAppFn
  let mut fty ← instantiateMVars (← inferType fn)
  let mut newArgs : Array Expr := #[]
  for a in pf.getAppArgs do
    unless fty.isForall do fty ← whnf fty
    match fty with
    | .forallE _ T b _ =>
      let mut a' := a
      if ← isProp T then
        let Ta ← instantiateMVars (← inferType a)
        if Ta != T then
          if let some h ← congrProof Ta T false (mkSort .zero) then
            a' := mkApp4 (mkConst ``Eq.mp [.zero]) Ta T h a
      newArgs := newArgs.push a'
      fty := b.instantiate1 a'
    | _ => throwError "apply_syntactic_congr: too many arguments"
  return (mkAppN fn newArgs, fty)

/-- `apply_syntactic_congr e` works as `apply_syntactic e`, but closes the goal `G` with
`Eq.mp h (e' ?x₁ … ?xₙ)`, where `e'` is `e` with its proof arguments cast to the types of the
binders by `castProofArgs`, and `h : C = G` is a proof built by `congrProof` along the common
structure of the instantiated conclusion `C` and `G`. The kernel then compares only the
subterms at which `C` and `G`, or the type of a proof argument and the type of its binder,
differ (and the types of the arguments of the congruence theorems), never the large terms that
contain them. -/
syntax (name := applySyntacticCongr) "apply_syntactic_congr " term : tactic

@[tactic applySyntacticCongr]
def evalApplySyntacticCongr : Tactic := fun stx => do
  let goal ← getMainGoal
  goal.withContext do
    let tgt ← instantiateMVars (← goal.getType)
    let e ← instantiateMVars (← elabTerm stx[1] none true)
    let ty ← instantiateMVars (← inferType e)
    let (mvs, _, concl) ← forallMetaTelescope ty
    let ((), _) ← (do matchSyntactic concl tgt; matchTypes mvs; treatPostponed).run {}
    let pf₀ ← instantiateMVars (mkAppN e mvs)
    let ((pf, concl), st) ← (castProofArgs pf₀).run {}
    let concl ← instantiateMVars concl
    if concl == tgt then
      goal.assign pf
    else
      let u ← getLevel tgt
      let s := mkSort u
      let (h?, _) ← (congrProof concl tgt false s).run st
      let some h := h? | throwError "apply_syntactic_congr: the conclusion{indentExpr concl}\n\
        could not be shown equal to the goal{indentExpr tgt}"
      goal.assign (mkApp4 (mkConst ``Eq.mp [u]) concl tgt h pf)
    let gs ← getMVarsNoDelayed pf
    replaceMainGoal gs.toList

end Langlands.Tactic.ApplySyntactic
