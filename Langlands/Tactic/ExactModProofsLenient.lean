import Langlands.Tactic.ExactModProofs

/-!
# Closing a goal up to proofs whose propositions differ by unfolding

`exact_mod_proofs_lenient e` is the tactic `exact_mod_proofs e` of the module
`Langlands.Tactic.ExactModProofs` with one change. When the propositions inferred for two proofs at
which the goal and the type of `e` differ do not themselves agree up to proofs, for instance because
one mentions an abbreviation (`Ab`) where the other mentions its value (`AddCommGrpCat`), the tactic
does not fail: it takes the proposition of the proof in the goal as the type of the hole. The kernel
then checks that the proposition of the proof from the type of `e` is definitionally equal to it,
which is cheap for such differences, while the rest of the goal is still compared syntactically.
-/

namespace Langlands.Tactic.ExactModProofs

open Lean Meta Elab Tactic

/-- `rebuildLenient a b bs` is `rebuild a b bs`, except that, at a pair of differing proofs whose
inferred propositions do not agree up to proofs, it takes the proposition of the proof from `a` as
the type of the hole. -/
partial def rebuildLenient (a b : Expr) (bs : Array Binder) : StateRefT State MetaM Expr := do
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
      let t ← if ta == tb then pure ta else do
        let saved ← get
        try rebuildLenient ta tb bs
        catch _ =>
          set saved
          pure ta
      let ty ← bindAll false ys (sub.map (·.rebuiltType)) t
      let p ← mkFreshFVarId
      modify fun s => { s with
        holes := s.holes.push { fvarId := p, type := ty, goalProof := ra, termProof := rb }
        index := s.index.insert (ra, rb) p }
      return mkAppN (.fvar p) ys
    match a', b' with
    | .app f₁ x₁, .app f₂ x₂ =>
      return .app (← rebuildLenient f₁ f₂ bs) (← rebuildLenient x₁ x₂ bs)
    | .lam n t₁ c₁ bi, .lam _ t₂ c₂ _ =>
      let t ← rebuildLenient t₁ t₂ bs
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuildLenient (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t })
        return .lam n t (c.abstract #[x]) bi
    | .forallE n t₁ c₁ bi, .forallE _ t₂ c₂ _ =>
      let t ← rebuildLenient t₁ t₂ bs
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuildLenient (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t })
        return .forallE n t (c.abstract #[x]) bi
    | .proj s i e₁, .proj _ j e₂ =>
      if i == j then return .proj s i (← rebuildLenient e₁ e₂ bs)
      throwError "exact_mod_proofs_lenient: the projections{indentExpr a'}\nand{indentExpr b'}\n\
        differ"
    | _, _ =>
      throwError "exact_mod_proofs_lenient: the subterms{indentExpr a'}\nof the goal and\
        {indentExpr b'}\nof the type of the term differ and are not proofs"

/-- `exact_mod_proofs_lenient e` closes the main goal with `e` when the type of `e` and the goal are
the same expression except at proof subterms, through a cast along an auxiliary motive whose kernel
check compares only the differing proofs. Unlike `exact_mod_proofs`, it accepts differing proofs
whose inferred propositions do not agree up to proofs, leaving their definitional equality to the
kernel. -/
elab "exact_mod_proofs_lenient " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let pf ← instantiateMVars (← elabTerm e none)
  if pf.hasMVar then
    throwError "exact_mod_proofs_lenient: the term{indentExpr pf}\nhas unassigned metavariables"
  let G' ← instantiateMVars (← inferType pf)
  if G == G' then
    g.assign pf
    replaceMainGoal []
    return
  let (body, s) ← (rebuildLenient G G' #[]).run {}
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
