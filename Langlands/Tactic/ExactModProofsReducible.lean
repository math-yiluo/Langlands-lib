import Langlands.Tactic.ExactModProofs

/-!
# Closing a goal up to proofs whose propositions agree up to reducible unfolding

`exact_mod_proofs_reducible e` is `exact_mod_proofs e` (module `Langlands.Tactic.ExactModProofs`)
with one relaxation. The goal `G` and the type `G'` of `e` must still be the same expression
except at proof subterms. For each pair of proofs at which they differ, `exact_mod_proofs`
requires the two inferred propositions to be the same expression except at proofs; here they may
also differ at subterms that are not proofs, provided the two subterms are definitionally equal
with reducible transparency (`withReducible isDefEq`), as `Ab` and `AddCommGrpCat` are: `Ab` is an
abbreviation of `AddCommGrpCat`. At such a pair the subterm of the goal's proposition is kept, so
the type of the corresponding hole of the motive is built from the goal, and the kernel checks the
proof taken from `e` against it by unfolding the reducible definitions involved.

Such pairs arise when an instance argument that is a proof is synthesized twice, once in a context
that writes a category as `Ab` and once in one that writes it as `AddCommGrpCat`: the two proofs
then have propositions that differ only at these spellings, which `exact_mod_proofs` refuses.

Outside the inferred propositions of differing proofs the comparison is that of
`exact_mod_proofs`: subterms of `G` and `G'` that are not proofs must agree as written.
-/

namespace Langlands.Tactic.ExactModProofs

open Lean Meta Elab Tactic

/-- The state of the walk of `exact_mod_proofs_reducible`: the holes found, an index of them by
their pair of proofs, and a cache of the rebuilt subterms keyed also by whether the walk compares
two inferred propositions. -/
structure ReducibleState where
  holes : Array Hole := #[]
  index : Std.HashMap (Expr × Expr) FVarId := {}
  cache : Std.HashMap (Expr × Expr × Array Expr × Bool) Expr := {}

/-- `rebuildReducible a b bs inProp` is `rebuild a b bs`, except that when `inProp` holds, that is
when `a` and `b` are parts of the inferred propositions of two differing proofs, a pair of
subterms on which the structural comparison fails is accepted if the two are definitionally equal
with reducible transparency, and the subterm of `a` is kept. -/
partial def rebuildReducible (a b : Expr) (bs : Array Binder) (inProp : Bool) :
    StateRefT ReducibleState MetaM Expr := do
  if a == b then return a
  let xs := bs.map (·.fvar)
  if let some r := (← get).cache[(a, b, xs, inProp)]? then return r
  let r ← go
  modify fun s => { s with cache := s.cache.insert (a, b, xs, inProp) r }
  return r
where
  go : StateRefT ReducibleState MetaM Expr := do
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
      let t ← if ta == tb then pure ta else rebuildReducible ta tb bs true
      let ty ← bindAll false ys (sub.map (·.rebuiltType)) t
      let p ← mkFreshFVarId
      modify fun s => { s with
        holes := s.holes.push { fvarId := p, type := ty, goalProof := ra, termProof := rb }
        index := s.index.insert (ra, rb) p }
      return mkAppN (.fvar p) ys
    if inProp then
      let s ← get
      try structural
      catch ex =>
        set s
        if ← withReducible (isDefEq a' b') then return a else throw ex
    else structural
  structural : StateRefT ReducibleState MetaM Expr := do
    let a' := a.consumeMData
    let b' := b.consumeMData
    match a', b' with
    | .app f₁ x₁, .app f₂ x₂ =>
      return .app (← rebuildReducible f₁ f₂ bs inProp) (← rebuildReducible x₁ x₂ bs inProp)
    | .lam n t₁ c₁ bi, .lam _ t₂ c₂ _ =>
      let t ← rebuildReducible t₁ t₂ bs inProp
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuildReducible (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t }) inProp
        return .lam n t (c.abstract #[x]) bi
    | .forallE n t₁ c₁ bi, .forallE _ t₂ c₂ _ =>
      let t ← rebuildReducible t₁ t₂ bs inProp
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuildReducible (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t }) inProp
        return .forallE n t (c.abstract #[x]) bi
    | .proj s i e₁, .proj _ j e₂ =>
      if i == j then return .proj s i (← rebuildReducible e₁ e₂ bs inProp)
      throwError "exact_mod_proofs_reducible: the projections{indentExpr a'}\nand{indentExpr b'}\n\
        differ"
    | _, _ =>
      throwError "exact_mod_proofs_reducible: the subterms{indentExpr a'}\nof the goal and\
        {indentExpr b'}\nof the type of the term differ and are not proofs"

/-- `exact_mod_proofs_reducible e` closes the main goal with `e` as `exact_mod_proofs e` does,
except that the inferred propositions of two differing proofs may also differ at subterms that are
definitionally equal with reducible transparency. -/
elab "exact_mod_proofs_reducible " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let pf ← instantiateMVars (← elabTerm e none)
  if pf.hasMVar then
    throwError "exact_mod_proofs_reducible: the term{indentExpr pf}\nhas unassigned metavariables"
  let G' ← instantiateMVars (← inferType pf)
  if G == G' then
    g.assign pf
    replaceMainGoal []
    return
  let (body, s) ← (rebuildReducible G G' #[] false).run {}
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
