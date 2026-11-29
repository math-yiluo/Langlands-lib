import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Closure

/-!
# Closing a goal with a term whose type differs from it only in proofs

`exact_mod_proofs e` closes a goal `G` with a term `e : G'` when a structural comparison of `G`
and `G'` succeeds: the two are the same expression except at subterms that are proofs, and for
each pair of proofs at which they differ, the propositions that Lean infers for the two proofs
pass the same comparison in turn. The comparison is syntactic. It unfolds no definition and
reduces nothing, so it can fail on types that are definitionally equal and differ only at proofs:
for `def Alias : Prop := True`, `F : True → Prop`, `p : True` and `q : Alias`, the propositions
`F p` and `F q` differ only at the proof argument, and the tactic refuses to pass from one to the
other, because the inferred propositions `True` and `Alias` are distinct constants. `exact`
accepts that case. The proof term the tactic produces is cheap for the kernel, which matters when
the two types are large and the kernel's definitional unfolding of their non-proof parts is
expensive.

Such pairs of types arise when a proposition is elaborated twice from the same source text: the
elaboration of a definition replaces the proofs nested in its body by auxiliary theorems
(`_proof_1`, `_proof_2`, ...), while a fresh elaboration of the same text keeps the proofs
inline. The two results are equal up to proof irrelevance, but the kernel's check
`G' ≡ G` need not reach the proofs at all: for applications of projections such as
`CategoryStruct.comp` or `Functor.map` it reduces both sides before it compares arguments.

The tactic walks `G` and `G'` side by side and collects the maximal proof subterms at which they
differ, `r₁, …, rₙ` in `G` and `q₁, …, qₙ` in `G'`. A proof under binders is abstracted over those
of the binders crossed on the way on which it depends, and only those. When the propositions
inferred for `rᵢ` and `qᵢ` differ, the tactic compares them by the same walk: if they differ only
at proofs, in the same sense, the type of the hole is rebuilt from them and may depend on earlier
holes, and if the walk reaches subterms that differ and are not proofs, such as two distinct
constants, the tactic fails, also when the two propositions are definitionally equal. The tactic adds an auxiliary definition `M`, closed over the local
context, with `M r₁ … rₙ` unfolding to `G` and `M q₁ … qₙ` unfolding to `G'`, and closes the goal
with `Eq.mp (Eq.refl (M r₁ … rₙ)) e`, the equality being stated to have type `M q₁ … qₙ = G`.

The kernel checks `M r₁ … rₙ ≡ M q₁ … qₙ`, two applications of the same constant with regular
reducibility hints, by comparing their arguments first; these are proofs, compared through their
types by proof irrelevance. It unfolds `M` to compare `M r₁ … rₙ` with `G` and `M q₁ … qₙ` with
`G'`, which are then syntactically equal except at the β-redexes left by holes abstracted over
binders. Such redexes sit at proof positions, but a comparison of applications of projections
above them may again reduce both sides first; abstracting each hole over the binders it needs,
rather than over all binders crossed, keeps them to the proofs that do depend on a bound variable.

The closure of `M` over the local context is computed with `zetaDelta := true`, which replaces the
local definitions occurring in the goal by their values and skips the `MetaM` type check of the
body of `M`: that check meets the same expensive unfoldings as a direct conversion. The kernel
checks `M` when it is added to the environment.

Subterms that are not proofs must agree as written, in `G` and `G'` and in the inferred
propositions of the differing proofs; the tactic fails with an error naming the first pair that
does not.
-/

namespace Langlands.Tactic.ExactModProofs

open Lean Meta Elab Tactic

/-- A binder crossed by the walk: its free variable, its type in the goal, its type in the type of
the term, and its rebuilt type. -/
structure Binder where
  fvar : Expr
  goalType : Expr
  termType : Expr
  rebuiltType : Expr
  deriving Inhabited

/-- A proof subterm at which the two types differ: the free variable standing for it in the
motive, its rebuilt type, and the two proofs, from the goal and from the given term, all three
abstracted over the binders crossed on which the proofs depend. -/
structure Hole where
  fvarId : FVarId
  type : Expr
  goalProof : Expr
  termProof : Expr

/-- The state of the walk: the holes found, an index of them by their pair of proofs, and a cache
of the rebuilt subterms. -/
structure State where
  holes : Array Hole := #[]
  index : Std.HashMap (Expr × Expr) FVarId := {}
  cache : Std.HashMap (Expr × Expr × Array Expr) Expr := {}

/-- Abstract the free variables `xs` of `e` and bind them by `λ` (if `lam`) or `∀`, with the
binder types `tys` (in which the earlier variables of `xs` may occur). -/
def bindAll (lam : Bool) (xs tys : Array Expr) (e : Expr) : MetaM Expr := do
  let mut r := e.abstract xs
  for i in (List.range xs.size).reverse do
    let decl ← xs[i]!.fvarId!.getDecl
    let ty := tys[i]!.abstractRange i xs
    r := if lam then .lam decl.userName ty r decl.binderInfo
      else .forallE decl.userName ty r decl.binderInfo
  return r

/-- The binders among `bs` on which `a` or `b` depends, directly or through the types of later
binders in the list. -/
def neededBinders (bs : Array Binder) (a b : Expr) : Array Binder := Id.run do
  let mut sub : Array Binder := #[]
  let mut es : Array Expr := #[a, b]
  for i in (List.range bs.size).reverse do
    let x := bs[i]!
    if es.any (·.containsFVar x.fvar.fvarId!) then
      sub := sub.push x
      es := es ++ #[x.goalType, x.termType, x.rebuiltType]
  return sub.reverse

/-- `rebuild a b bs` returns `a` with every maximal proof subterm at which `a` and `b` differ
replaced by a free variable of the motive, applied to those of the binders `bs` crossed so far on
which the two proofs depend. When the inferred types of the two proofs differ, they are rebuilt in
the same way, so that the type of the new free variable specializes to the type of either proof;
this fails if the two types differ at subterms that are not proofs. -/
partial def rebuild (a b : Expr) (bs : Array Binder) : StateRefT State MetaM Expr := do
  if a == b then return a
  let xs := bs.map (·.fvar)
  if let some r := (← get).cache[(a, b, xs)]? then return r
  let r ← go
  modify fun s => { s with cache := s.cache.insert (a, b, xs) r }
  return r
where
  go : StateRefT State MetaM Expr := do
    let a' := a.consumeMData
    let b' := b.consumeMData
    if a' == b' then return a
    if ← isProof a' then
      let sub := neededBinders bs a' b'
      let ys := sub.map (·.fvar)
      let ra ← bindAll true ys (sub.map (·.goalType)) a'
      let rb ← bindAll true ys (sub.map (·.termType)) b'
      if let some p := (← get).index[(ra, rb)]? then
        return mkAppN (.fvar p) ys
      let ta ← inferType a'
      let tb ← inferType b'
      let t ← if ta == tb then pure ta else rebuild ta tb bs
      let ty ← bindAll false ys (sub.map (·.rebuiltType)) t
      let p ← mkFreshFVarId
      modify fun s => { s with
        holes := s.holes.push { fvarId := p, type := ty, goalProof := ra, termProof := rb }
        index := s.index.insert (ra, rb) p }
      return mkAppN (.fvar p) ys
    match a', b' with
    | .app f₁ x₁, .app f₂ x₂ =>
      return .app (← rebuild f₁ f₂ bs) (← rebuild x₁ x₂ bs)
    | .lam n t₁ c₁ bi, .lam _ t₂ c₂ _ =>
      let t ← rebuild t₁ t₂ bs
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuild (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t })
        return .lam n t (c.abstract #[x]) bi
    | .forallE n t₁ c₁ bi, .forallE _ t₂ c₂ _ =>
      let t ← rebuild t₁ t₂ bs
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuild (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t })
        return .forallE n t (c.abstract #[x]) bi
    | .proj s i e₁, .proj _ j e₂ =>
      if i == j then return .proj s i (← rebuild e₁ e₂ bs)
      throwError "exact_mod_proofs: the projections{indentExpr a'}\nand{indentExpr b'}\ndiffer"
    | _, _ =>
      throwError "exact_mod_proofs: the subterms{indentExpr a'}\nof the goal and{indentExpr b'}\n\
        of the type of the term differ and are not proofs"

/-- `exact_mod_proofs e` closes the main goal with `e` when the type of `e` and the goal are the
same expression except at proof subterms, and the inferred propositions of each differing pair of
proofs agree in the same sense, through a cast along an auxiliary motive whose kernel check
compares only the differing proofs. The comparison is syntactic: it unfolds no definition, and
fails at two subterms that differ and are not proofs even if they are definitionally equal. -/
elab "exact_mod_proofs " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let pf ← instantiateMVars (← elabTerm e none)
  if pf.hasMVar then
    throwError "exact_mod_proofs: the term{indentExpr pf}\nhas unassigned metavariables"
  let G' ← instantiateMVars (← inferType pf)
  if G == G' then
    g.assign pf
    replaceMainGoal []
    return
  let (body, s) ← (rebuild G G' #[]).run {}
  let holes := s.holes
  let ps := holes.map fun h => Expr.fvar h.fvarId
  let mut motive := body.abstract ps
  for h in holes.reverse, i in (List.range holes.size).reverse do
    motive := .lam (.mkSimple s!"h{i}") (h.type.abstractRange i ps) motive .default
  let M ← mkAuxDefinition (← mkAuxDeclName `_motive) (← inferType motive) motive
    (zetaDelta := true) (compile := false)
  let Mr := mkAppN M (holes.map (·.goalProof))
  let Mq := mkAppN M (holes.map (·.termProof))
  let u ← getLevel G
  let h := mkApp2 (mkConst ``Eq.refl [mkLevelSucc u]) (mkSort u) Mr
  g.assign (mkApp4 (mkConst ``Eq.mp [u]) Mq G h pf)
  replaceMainGoal []

end Langlands.Tactic.ExactModProofs
