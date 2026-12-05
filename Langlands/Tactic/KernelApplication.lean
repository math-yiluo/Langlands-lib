import Lean.Elab.Tactic.ElabTerm
import Langlands.Tactic.AbstractDefinitionalEquality
import Langlands.Tactic.ExactModProofsReducible

/-!
# Applications and conversions left to the kernel

Elaboration helpers for statements about large categorical terms, such as composites of
derived functors, where the elaborator's definitional unification is too slow.

* `dom_hom% F, A, B, e` elaborates a morphism `e : A ⟶ B` in the domain category of a functor
  `F`, with the category instance recorded in the type of `F`.
* `note_dom h := f` adds the hypothesis `h := f ?x` for a function `f` and leaves the argument
  `?x` as a new goal, whose type is the domain of `f` as it stands.
* `exact_conv h` closes the goal with a hypothesis whose type is definitionally equal to the goal,
  through `Langlands.Tactic.castWithOpaque`.
* `note_term h := t` adds the hypothesis `h := t` with the inferred type of `t`, as it stands.
* `exact_mod_proofs_defeq e` closes a goal that differs from the type of `e` only at proofs
  (whose propositions may differ up to definitional equality), through an auxiliary motive whose
  arguments are the differing proofs.
* `canon_all h₁ … hₙ` replaces the visited proof subterms without loose bound variables in the
  goal and in the hypotheses `hᵢ` by one representative per proposition, up to unfolding of
  aliases and instance arguments; bare local and bound variables stay in place.
-/

namespace Langlands.Tactic.KernelApplication

open Lean Meta Elab Term Tactic

/-- `dom_hom% F, A, B, e` elaborates the morphism `e : A ⟶ B` in the domain category of the
functor `F`, with the category instance recorded in the type of `F`. -/
elab "dom_hom% " F:term ", " A:term ", " B:term ", " e:term : term => do
  let Fv ← elabTerm F none
  synthesizeSyntheticMVarsNoPostponing
  let ty ← whnfR (← instantiateMVars (← inferType Fv))
  unless ty.isAppOfArity `CategoryTheory.Functor 4 do
    throwError "dom_hom%: expected a functor, got{indentExpr ty}"
  let C := ty.getArg! 0
  let instC := ty.getArg! 1
  let X ← elabTerm A none
  let Y ← elabTerm B none
  synthesizeSyntheticMVarsNoPostponing
  let cs ← mkAppOptM `CategoryTheory.Category.toCategoryStruct #[C, instC]
  let q ← mkAppOptM `CategoryTheory.CategoryStruct.toQuiver #[C, cs]
  let hom ← mkAppOptM `Quiver.Hom #[C, q, ← instantiateMVars X, ← instantiateMVars Y]
  let v ← elabTermEnsuringType e hom
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars v

/-- `note_dom h := f`, for a local hypothesis `f : A → B`, adds the hypothesis `h : B` with value
`f ?x` and puts the new goal `?x : A` first. The domain `A` is taken from the type of `f` as it
stands, so the new goal can be closed by a tactic that compares `A` with the type of a proof
syntactically, such as `Langlands.Tactic.ExactModProofs`' `exact_mod_proofs`. -/
elab "note_dom " n:ident " := " f:ident : tactic => withMainContext do
  let g ← getMainGoal
  let fv := (← getLocalDeclFromUserName f.getId).toExpr
  let tf ← whnfR (← instantiateMVars (← inferType fv))
  let .forallE _ dom body _ := tf | throwError "note_dom: {f} is not a function"
  if body.hasLooseBVars then throwError "note_dom: the type of {f} is dependent"
  let x ← mkFreshExprSyntheticOpaqueMVar dom
  let (_, g') ← g.note n.getId (mkApp fv x) body
  replaceMainGoal [x.mvarId!, g']

/-- `exact_conv h` closes the goal with the local hypothesis `h` whose type is definitionally
equal to the goal, without a comparison by the elaborator. The proof is
`Langlands.Tactic.castWithOpaque #[] h goal`: an auxiliary theorem `T → G` with the free
variables as parameters, checked by the kernel when it is added, applied to `h`. -/
elab "exact_conv " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let hv := (← getLocalDeclFromUserName h.getId).toExpr
  g.assign (← castWithOpaque #[] hv (← g.getType))
  replaceMainGoal []

/-- `note_term h := t` elaborates `t` without an expected type, solves its pending elaboration
problems, and adds the hypothesis `h` whose type is the inferred type of `t`, as it stands. -/
elab "note_term " h:ident " := " t:term : tactic => withMainContext do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "note_term: the term{indentExpr e}\nhas metavariables"
  let ty ← instantiateMVars (← inferType e)
  let (_, g) ← (← (← getMainGoal).assert h.getId ty e).intro1P
  replaceMainGoal [g]

/-- `boundedMeta n x` runs `x` with a fresh budget of `n` heartbeats (in thousands, as for the
option `maxHeartbeats`) and returns `none` when the budget, or another runtime limit, is
exhausted; the state is then restored. -/
def boundedMeta {α : Type} (n : Nat) (x : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  let now ← IO.getNumHeartbeats
  tryCatchRuntimeEx
    (withTheReader Core.Context
      (fun c => { c with maxHeartbeats := n * 1000, initHeartbeats := now }) (some <$> x))
    (fun ex => do
      if ex.isRuntime then
        s.restore
        return none
      throw ex)

/-- One unfolding step for `unfoldTo`: the head definition of `e` is unfolded; when the head of
`e` is a projection of a structure value that is not a constructor application, the head of that
value is unfolded instead. -/
partial def unfoldStep? (e : Expr) : MetaM (Option Expr) := do
  if let .proj n i s := e.getAppFn then
    let s ← whnfCore s
    let some s' ← unfoldStep? s | return none
    return some (mkAppN (.proj n i s') e.getAppArgs)
  unfoldDefinition? e

/-- `unfoldTo e c n` puts `e` in weak head normal form without delta reduction (projections of
structures are reduced, unfolding their argument) and unfolds its head definition, at most `n`
times with all transparency, until the head is the constant `c`. -/
def unfoldTo (e : Expr) (c : Name) : Nat → MetaM (Option Expr)
  | 0 => return none
  | n + 1 => do
    let some (some e') ← boundedMeta 20000 (withTransparency .all do
        let e ← whnfCore e
        if e.isAppOf c || e.isConstOf c then return some (Sum.inl e)
        let some e' ← unfoldStep? e | return none
        return some (Sum.inr e')) | return none
    match e' with
    | .inl e => return some e
    | .inr e' => unfoldTo e' c n

open Langlands.Tactic.ExactModProofs in
/-- `rebuildDefEq a b bs inProp` is the walk of `exact_mod_proofs_reducible`, except that a pair of
subterms with different head constants is first compared after unfolding one head to the other
(`unfoldTo`), and inside the inferred propositions of two differing proofs (`inProp`) a pair of
subterms on which the structural comparison fails is accepted when the two are definitionally
equal with all transparency; the subterm of `a` is kept. Other non-proof differences are recorded
in `errs`, with the head constants of the enclosing applications in `path`. -/
partial def rebuildDefEq (a b : Expr) (bs : Array Binder) (inProp : Bool)
    (errs : IO.Ref (Array MessageData)) (path : IO.Ref (Array Name)) :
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
      path.modify (·.push `«[proposition]»)
      let t ← if ta == tb then pure ta else rebuildDefEq ta tb bs true errs path
      path.modify (·.pop)
      let ty ← bindAll false ys (sub.map (·.rebuiltType)) t
      let p ← mkFreshFVarId
      modify fun s => { s with
        holes := s.holes.push { fvarId := p, type := ty, goalProof := ra, termProof := rb }
        index := s.index.insert (ra, rb) p }
      return mkAppN (.fvar p) ys
    if inProp then
      let s₀ ← get
      let es₀ ← errs.get
      let r ← compare
      let es₁ ← errs.get
      if es₁.size == es₀.size then return r
      let s₁ ← get
      set s₀
      errs.set es₀
      match ← boundedMeta 20000 (withTransparency .all (isDefEq a' b')) with
      | some true => return a
      | some false =>
        set s₁
        errs.set es₁
      | none =>
        set s₁
        errs.set es₁
        let p ← path.get
        let ctx := (p.extract (p.size - min p.size 12) p.size).toList
        errs.modify (·.push m!"[inside a proposition] at {ctx}: the definitional equality check \
          ran out of its budget, heads {a'.getAppFn.constName?} and {b'.getAppFn.constName?}")
      return r
    compare
  compare : StateRefT ReducibleState MetaM Expr := do
    let a' := a.consumeMData
    let b' := b.consumeMData
    let ha := a'.getAppFn
    let hb := b'.getAppFn
    if ha.isConst && hb.isConst && ha.constName! != hb.constName! then
      let s₀ ← get
      let es₀ ← errs.get
      let mut inner : Array MessageData := #[]
      if let some a'' ← unfoldTo a' hb.constName! 16 then
        let r ← rebuildDefEq a'' b' bs inProp errs path
        let es₁ ← errs.get
        if es₁.size == es₀.size then return r
        inner := es₁.extract es₀.size (es₀.size + 2)
        set s₀
        errs.set es₀
      else if let some b'' ← unfoldTo b' ha.constName! 16 then
        let r ← rebuildDefEq a' b'' bs inProp errs path
        let es₁ ← errs.get
        if es₁.size == es₀.size then return r
        inner := es₁.extract es₀.size (es₀.size + 2)
        set s₀
        errs.set es₀
      let r ← mismatch a' b'
      unless inner.isEmpty do
        errs.modify fun es => if es.isEmpty then es else
          es.set! (es.size - 1) (es[es.size - 1]! ++ m!"\n  after unfolding a head, first \
            differences:\n" ++ MessageData.joinSep inner.toList m!"\n  ..\n")
      return r
    if ha.isConst && a'.isApp then
      path.modify (·.push ha.constName!)
      let r ← structural
      path.modify (·.pop)
      return r
    structural
  structural : StateRefT ReducibleState MetaM Expr := do
    let a' := a.consumeMData
    let b' := b.consumeMData
    match a', b' with
    | .app f₁ x₁, .app f₂ x₂ =>
      return .app (← rebuildDefEq f₁ f₂ bs inProp errs path)
        (← rebuildDefEq x₁ x₂ bs inProp errs path)
    | .lam n t₁ c₁ bi, .lam _ t₂ c₂ _ =>
      let t ← rebuildDefEq t₁ t₂ bs inProp errs path
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuildDefEq (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t }) inProp errs path
        return .lam n t (c.abstract #[x]) bi
    | .forallE n t₁ c₁ bi, .forallE _ t₂ c₂ _ =>
      let t ← rebuildDefEq t₁ t₂ bs inProp errs path
      withLocalDecl n bi t₁ fun x => do
        let c ← rebuildDefEq (c₁.instantiate1 x) (c₂.instantiate1 x)
          (bs.push { fvar := x, goalType := t₁, termType := t₂, rebuiltType := t }) inProp errs path
        return .forallE n t (c.abstract #[x]) bi
    | .proj s i e₁, .proj _ j e₂ =>
      if i == j then return .proj s i (← rebuildDefEq e₁ e₂ bs inProp errs path)
      mismatch a' b'
    | _, _ => mismatch a' b'
  /- A non-proof difference, recorded. Inside a proposition, the enclosing comparisons in `go`
  then try a definitional equality. -/
  mismatch (a' b' : Expr) : StateRefT ReducibleState MetaM Expr := do
    let p ← path.get
    let p := p.foldl (init := #[]) fun acc n => if acc.back? == some n then acc else acc.push n
    let ctx := (p.extract (p.size - min p.size 30) p.size).toList
    if (← errs.get).size < 10000 then
      errs.modify (·.push m!"{if inProp then "[inside a proposition] " else ""}at {ctx}: \
        the subterms{indentExpr a'}\nof the goal and{indentExpr b'}\nof the type of the term")
    return a

open Langlands.Tactic.ExactModProofs in
/-- `convertModProofsFun src G limit? label` is a proof of `src → G` for a proposition `src` that
differs from `G` only at proofs, in the sense of `rebuildDefEq`. The differing proofs become the
arguments of an auxiliary motive, so that the kernel compares them as arguments of a regular
definition. With `limit? = some n`, the implication is added as an auxiliary theorem, closed over
the local context and checked by the kernel with `maxHeartbeats n`. Error messages start with
`label`. The second component is the number of differing proofs. -/
def convertModProofsFun (src G : Expr) (limit? : Option Nat) (label : MessageData) :
    MetaM (Expr × Nat) := do
  if G == src then return (.lam `x src (.bvar 0) .default, 0)
  let errs ← IO.mkRef #[]
  let path ← IO.mkRef #[]
  let (body, s) ← (rebuildDefEq G src #[] false errs path).run {}
  let es ← errs.get
  unless es.isEmpty do
    throwError (m!"{label}: {es.size} non-proof differences (the first 12 \
      shown):\n" ++ MessageData.joinSep (es.toList.take 12) m!"\n----\n")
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
  let conv := Expr.lam `x src (mkApp4 (mkConst ``Eq.mp [u]) Mq G h (.bvar 0)) .default
  let some n := limit? | return (conv, holes.size)
  let t0 ← IO.monoMsNow
  let c ← tryCatchRuntimeEx
    (withOptions (fun o => maxHeartbeats.set o n) <|
      mkAuxTheorem (.forallE `x src G .default) conv (zetaDelta := true))
    (fun ex => do
      let t1 ← IO.monoMsNow
      throwError m!"{label}: the conversion lemma ({holes.size} holes) failed after \
        {t1 - t0} ms: {ex.toMessageData}")
  return (c, holes.size)

/-- `convertModProofs pf G` is a proof of `G` built from the proof `pf` whose type differs from
`G` only at proofs, through `convertModProofsFun`. The second component is the number of differing
proofs. -/
def convertModProofs (pf G : Expr) (limit? : Option Nat := none)
    (label : MessageData := "exact_mod_proofs_defeq") : MetaM (Expr × Nat) := do
  let src ← instantiateMVars (← inferType pf)
  if G == src then return (pf, 0)
  let (f, n) ← convertModProofsFun src G limit? label
  return ((mkApp f pf).headBeta, n)

/-- `exact_mod_proofs_defeq e` closes the main goal with `e` as `exact_mod_proofs_reducible e`
does, except that the inferred propositions of two differing proofs may differ at subterms that
are definitionally equal with all transparency. -/
elab "exact_mod_proofs_defeq " lim:(num)? e:term : tactic => withMainContext do
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let pf ← instantiateMVars (← Tactic.elabTerm e none)
  if pf.hasMVar then
    throwError "exact_mod_proofs_defeq: the term{indentExpr pf}\nhas unassigned metavariables"
  let (p, _) ← convertModProofs pf G (lim.map (·.getNat))
  g.assign p
  replaceMainGoal []

/-- A placeholder for erased instance arguments in `skeleton`. -/
private def skeletonHole : Expr := mkSort (.param `skeletonHole)

/-- The value of a reducible constant that is neither a projection function nor an instance and
whose value, under its binders, is a constant applied to bound variables, constants or sorts, with
its universe levels instantiated: an alias such as `Ab.{u}`, which unfolds to
`AddCommGrpCat.{u}`. -/
def aliasValue? (c : Name) (ls : List Level) : MetaM (Option Expr) := do
  if (← getReducibilityStatus c) != .reducible then return none
  if (← getProjectionFnInfo? c).isSome then return none
  if (← isInstance c) then return none
  let some info := (← getEnv).find? c | return none
  unless info.hasValue do return none
  if info.levelParams.length != ls.length then return none
  let v ← instantiateValueLevelParams info ls
  let rec body : Expr → Expr
    | .lam _ _ b _ => body b
    | e => e
  let b := body v
  unless b.getAppFn.isConst do return none
  unless b.getAppArgs.all (fun x => x.isBVar || x.isConst || x.isSort) do return none
  return some v

/-- Whether each explicit binder of the declared type of the constant `c` is instance-implicit,
read from the type without reduction. -/
def instImplicitFlags (c : Name) : MetaM (Array Bool) := do
  let some info := (← getEnv).find? c | return #[]
  let rec go : Expr → Array Bool → Array Bool
    | .forallE _ _ b bi, acc => go b (acc.push bi.isInstImplicit)
    | _, acc => acc
  return go info.type #[]

/-- The skeleton of a proposition: the proposition with every alias constant (`aliasValue?`)
unfolded, every universe level normalized, and every instance-implicit argument of a constant
replaced by a placeholder. Two proofs whose propositions have the same skeleton are taken to prove
definitionally equal propositions. The argument `fuel` bounds the number of unfoldings along a
branch. -/
partial def skeleton (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let .const c ls := f then
      if fuel > 0 then
        if let some v ← aliasValue? c ls then
          return ← skeleton (v.beta args) (fuel - 1)
    let infos ← if let .const c _ := f then instImplicitFlags c else pure #[]
    let mut out := #[]
    for i in [0:args.size] do
      if h : i < infos.size then
        if infos[i] then
          out := out.push skeletonHole
          continue
      out := out.push (← skeleton args[i]! fuel)
    return mkAppN (← skeleton f fuel) out
  | .const c ls =>
    if fuel > 0 then
      if let some v ← aliasValue? c ls then
        return ← skeleton v (fuel - 1)
    return .const c (ls.map Level.normalize)
  | .sort l => return .sort l.normalize
  | .lam n t b bi => return .lam n (← skeleton t fuel) (← skeleton b fuel) bi
  | .forallE n t b bi => return .forallE n (← skeleton t fuel) (← skeleton b fuel) bi
  | .letE n t v b nd =>
    return .letE n (← skeleton t fuel) (← skeleton v fuel) (← skeleton b fuel) nd
  | .mdata _ b => skeleton b fuel
  | .proj s i b => return .proj s i (← skeleton b fuel)
  | _ => return e

/-- The state of `canonProofs`: the results for subterms already visited and a representative
proof for each skeleton of a proposition. -/
structure CanonState where
  /-- Results for visited subterms. -/
  cache : Std.HashMap Expr Expr := {}
  /-- The representative proof of each skeleton. -/
  reps : Std.HashMap Expr Expr := {}

/-- `canonProofs e` traverses `e` and replaces each visited proof subterm without loose bound
variables by the first such proof visited whose proposition has the same skeleton; it does not
descend into a proof it has handled. Bare local variables, bound variables, metavariables, sorts
and literals are returned unchanged, and a proof with loose bound variables is not replaced
itself (the traversal descends into it). -/
partial def canonProofs (e : Expr) : StateRefT CanonState MetaM Expr := do
  if let some r := (← get).cache[e]? then return r
  let r ← go
  modify fun s => { s with cache := s.cache.insert e r }
  return r
where
  go : StateRefT CanonState MetaM Expr := do
    match e with
    | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. => return e
    | _ => pure ()
    if !e.hasLooseBVars then
      let isPf ← tryCatchRuntimeEx (Meta.isProof e) (fun _ => pure false)
      if isPf then
        let key ← skeleton (← instantiateMVars (← inferType e))
        if let some rep := (← get).reps[key]? then return rep
        modify fun s => { s with reps := s.reps.insert key e }
        return e
    match e with
    | .app f a => return e.updateApp! (← canonProofs f) (← canonProofs a)
    | .lam _ t b _ => return e.updateLambdaE! (← canonProofs t) (← canonProofs b)
    | .forallE _ t b _ => return e.updateForallE! (← canonProofs t) (← canonProofs b)
    | .letE _ t v b _ =>
      return e.updateLetE! (← canonProofs t) (← canonProofs v) (← canonProofs b)
    | .mdata _ b => return e.updateMData! (← canonProofs b)
    | .proj _ _ b => return e.updateProj! (← canonProofs b)
    | _ => return e

/-- `canon_all h₁ … hₙ` replaces the goal and the hypotheses `h₁ … hₙ` by statements in which
each visited proof subterm without loose bound variables is replaced by a common
representative: the first such proof, visiting the goal first, whose proposition has the same
skeleton (`skeleton`). Bare local and bound variables stay in place (see `canonProofs`). The new statements differ from the old ones only
at proofs and are connected to them by `convertModProofs`. With a numeral `n` before the
hypotheses, each conversion is an auxiliary theorem checked by the kernel with `maxHeartbeats n`. -/
elab "canon_all" lim:(ppSpace num)? hs:(ppSpace colGt ident)* : tactic => withMainContext do
  let lim? := lim.map (·.getNat)
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let mut hyps : Array (Name × Expr × Expr) := #[]
  for h in hs do
    let d ← getLocalDeclFromUserName h.getId
    hyps := hyps.push (h.getId, d.toExpr, ← instantiateMVars d.type)
  let (G', ts') ← (do
      let G' ← canonProofs G
      let ts' ← hyps.mapM fun (x : Name × Expr × Expr) => canonProofs x.2.2
      return (G', ts')).run' {}
  let g' ← mkFreshExprSyntheticOpaqueMVar G' (← g.getTag)
  let (pG, _) ← convertModProofs g' G lim? "canon_all (goal)"
  g.assign pG
  let mut m := g'.mvarId!
  for (n, e, t) in hyps, t' in ts' do
    if t == t' then continue
    let (p, _) ← convertModProofs e t' lim? m!"canon_all ({n})"
    let (_, m') ← m.note n p t'
    m := m'
  replaceMainGoal [m]

end Langlands.Tactic.KernelApplication
