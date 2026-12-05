import Lean.Elab.Tactic.ElabTerm
import Lean.Meta.Transform
import Lean.Meta.Closure

/-!
# Applying an abstract lemma to a large goal without elaborator checks

Equations between morphisms built from derived functors, adjunctions and comparison isomorphisms
are expressions with much sharing whose unfoldings are very expensive. An abstract diagram chase
proves such an equation for arbitrary functors, adjunctions and morphisms; applying it to the
concrete goal by `exact` or `apply` makes the elaborator unify the abstract statement with the
concrete one, which can unfold the concrete terms. The tools of this module let the elaborator
build the application syntactically and leave all checking to the kernel.

* `canonicalize_proofs` replaces the closed proof arguments that its traversal of the goal meets,
  without entering them, by the first one met with the same expected type, so that terms
  differing only in such proofs become one term.
* `generalize_found x := e` replaces the goal `G` by `∀ x, G[x]`, where the occurrences of `e`
  found in `G` become `x`, and closes `G` with the first occurrence found.
* `apply_unchecked c with [x₁ := e₁, …] using [h₁, …, hₙ]` closes the goal by the constant `c`
  applied to the given terms and to arguments read off syntactically from the goal and from the
  types of the `hᵢ`.
* `zeta_type% e` is `e` with every `let` in its type instantiated.

None of these tools type-checks the terms it builds, and none of them emits diagnostics beyond
its failure messages. The kernel checks the final proof term, so they cannot produce an unsound
proof: the declaration is accepted exactly when the assembled term has the stated type up to
conversion, and fails otherwise.
-/

namespace Langlands.Tactic.ApplyUnchecked

open Lean Meta Elab Tactic

/-! ### `canonicalize_proofs` -/

/-- The state of the traversal of `canonicalize_proofs`: the first proof argument met for each
expected type (`reps`), the replaced arguments with their expected types and representatives
(`holes`), the free variable standing for each replaced argument (`index`), the results already
computed (`cache`) and the types already known to be propositions or not (`props`). -/
private structure CanonState where
  reps : Std.HashMap Expr Expr := {}
  holes : Array (FVarId × Expr × Expr × Expr) := #[]
  index : Std.HashMap (Expr × Expr) FVarId := {}
  cache : Std.HashMap Expr Expr := {}
  props : Std.HashMap Expr Bool := {}

/-- Whether `d` is a proposition, remembered in the state. -/
private def isPropCached (d : Expr) : StateRefT CanonState MetaM Bool := do
  if let some b := (← get).props[d]? then return b
  let b ← try isProp d catch _ => pure false
  modify fun s => { s with props := s.props.insert d b }
  return b

/-- The traversal of `canonicalize_proofs`. An argument `a` of an application is a *proof leaf*
when `a` has no loose bound variables and its expected type `d` has neither loose bound variables
nor metavariables and is a proposition. A proof leaf is not entered: the first proof leaf met with
expected type `d`, in the order of the traversal (the head of an application, then its arguments
from left to right), is kept as the representative of `d`, and every later proof leaf with
expected type `d` that is not equal to it as an expression is replaced by a free variable, the
same one for equal leaves with equal expected types, which the tactic later replaces by the
representative.
Every other argument, the head of an application and the parts of binders, `let`s, metadata and
projections are traversed; bound variables are not instantiated. The expected type of an argument
is read off the type of the head of its application, when that head has no loose bound variables,
instantiated with the preceding arguments; when this type is not syntactically a `∀` and has no
loose bound variables, it is put in weak head normal form at reducible transparency, and when it
is then not a `∀`, the remaining arguments of the application have no expected type. Results are
cached by structural equality. -/
private partial def canonWalk (e : Expr) : StateRefT CanonState MetaM Expr := do
  if let some r := (← get).cache[e]? then return r
  let r ← go
  modify fun s => { s with cache := s.cache.insert e r }
  return r
where
  canonArg (a : Expr) (dom : Option Expr) : StateRefT CanonState MetaM Expr := do
    if let some d := dom then
      if !d.hasLooseBVars && !a.hasLooseBVars && !d.hasMVar then
        if (← isPropCached d) then
          match (← get).reps[d]? with
          | none =>
            modify fun s => { s with reps := s.reps.insert d a }
            return a
          | some rep =>
            if rep == a then return a
            if let some h := (← get).index[(a, d)]? then return .fvar h
            let h ← mkFreshFVarId
            modify fun s => { s with
              holes := s.holes.push (h, d, a, rep)
              index := s.index.insert (a, d) h }
            return .fvar h
    canonWalk a
  go : StateRefT CanonState MetaM Expr := do
    match e with
    | .app .. =>
      let f := e.getAppFn
      let args := e.getAppArgs
      let f' ← canonWalk f
      let mut fty ← if f.hasLooseBVars then pure none
        else (try some <$> inferType f catch _ => pure none)
      let mut args' : Array Expr := #[]
      for a in args do
        let mut dom : Option Expr := none
        if let some t := fty then
          let t ← if t.isForall || t.hasLooseBVars then pure t
            else (try whnfR t catch _ => pure t)
          if let .forallE _ d b _ := t then
            dom := some d
            fty := some (b.instantiate1 a)
          else
            fty := none
        args' := args'.push (← canonArg a dom)
      return mkAppN f' args'
    | .lam n t b bi => return .lam n (← canonWalk t) (← canonWalk b) bi
    | .forallE n t b bi => return .forallE n (← canonWalk t) (← canonWalk b) bi
    | .letE n t v b nd => return .letE n (← canonWalk t) (← canonWalk v) (← canonWalk b) nd
    | .mdata d e' => return .mdata d (← canonWalk e')
    | .proj s i e' => return .proj s i (← canonWalk e')
    | _ => return e

/-- `canonicalize_proofs` replaces, in the main goal `G`, the proof leaves met by its traversal
by the first proof leaf met with the same expected type, in the order of the traversal (the head
of an application, then its arguments from left to right). A *proof leaf* is an argument of an
application that has no loose bound variables and whose expected type has neither loose bound
variables nor metavariables and is a proposition. The expected type of an argument is read off the
type of the head of its application, instantiated with the preceding arguments; when this type is
not syntactically a `∀` and has no loose bound variables, it is put in weak head normal form at
reducible transparency. Hence an argument has no expected type, and is not a proof leaf, when the
head of its application mentions a variable bound in `G`, or when the instantiated type of the
head at that argument mentions such a variable and is not syntactically a `∀`, or when that type
is not a `∀` even after this normalization.

The traversal treats every proof leaf as a leaf: it does not enter a proof leaf, whether the leaf
is replaced or is the first of its expected type, so proofs occurring inside a proof leaf are
left as they are. It enters every other argument, the heads of applications, binders, `let`s,
metadata and projections, without instantiating bound variables.

The new goal `G'` and the old goal are the two instances of an auxiliary definition `M`
abstracted over the replaced positions: the old goal is closed by `Eq.mp (Eq.refl (M ps)) n`,
where `ps` are the original proofs and `n` is the metavariable of the new goal. The kernel thus has
to check `M ps ≡ M rs`, two applications of the same definition (declared with regular
reducibility hints) whose arguments differ only in proofs with the same expected types. -/
elab "canonicalize_proofs" : tactic => withMainContext do
  let g ← getMainGoal
  let G ← instantiateMVars (← g.getType)
  let (body, s) ← (canonWalk G).run {}
  if s.holes.isEmpty then
    return
  let ps := s.holes.map fun (h, _, _, _) => Expr.fvar h
  let mut motive := body.abstract ps
  for (_, d, _, _) in s.holes.reverse, i in (List.range s.holes.size).reverse do
    motive := .lam (.mkSimple s!"h{i}") (d.abstractRange i ps) motive .default
  let M ← mkAuxDefinition (← mkAuxDeclName `_canon) (← inferType motive) motive
    (zetaDelta := true) (compile := false)
  let Mo := mkAppN M (s.holes.map fun (_, _, a, _) => a)
  let Mr := mkAppN M (s.holes.map fun (_, _, _, r) => r)
  let G' := body.replaceFVars ps (s.holes.map fun (_, _, _, r) => r)
  let n ← mkFreshExprSyntheticOpaqueMVar G' (← g.getTag)
  let u ← getLevel G
  let h := mkApp2 (mkConst ``Eq.refl [mkLevelSucc u]) (mkSort u) Mo
  g.assign (mkApp4 (mkConst ``Eq.mp [u]) Mr G h n)
  replaceMainGoal [n.mvarId!]

/-! ### `generalize_found` -/

/-- `generalize_found x := e` replaces the main goal `G` by `∀ x, G[x]`, where `G[x]` is `G` with
the found occurrences of `e` replaced by the bound variable `x`, and closes the old goal by
`id m s₀`, where `m` is the metavariable of the new goal and `s₀` the first occurrence found.

The occurrences are searched among the subterms visited by `Lean.Core.transform`, which descends
to the head and the arguments of an application (skipping its intermediate prefixes), into
binders, `let`s and projected structures without instantiating bound variables, stops at an
occurrence, and caches its results by structural equality. A visited subterm is an occurrence when
it mentions no variable bound in `G`, has the head symbol and number of arguments of `e`, and is
equal to `e` as an expression or definitionally equal to `e` at instances transparency. Subterms
that mention a variable bound in `G` are never occurrences. Search and replacement visit the same
subterms, so every occurrence found is replaced, and `s₀` lies in the context of `G`. The tactic
fails when it finds no occurrence. The new goal is not type-checked by the elaborator. -/
elab "generalize_found " x:ident " := " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let e ← Term.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let tgt ← instantiateMVars (← g.getType)
    let forms ← IO.mkRef (#[] : Array Expr)
    discard <| Core.transform tgt (pre := fun s => do
      if !s.hasLooseBVars && s.toHeadIndex == e.toHeadIndex &&
          s.headNumArgs == e.headNumArgs then
        if s == e || (← withTransparency .instances (isDefEq s e)) then
          unless (← forms.get).contains s do forms.modify (·.push s)
          return .done s
      return .continue)
    let fs ← forms.get
    if fs.isEmpty then throwError "generalize_found {x.getId}: no occurrence found"
    let s₀ := fs[0]!
    let ty ← inferType s₀
    let body ← withLocalDeclD x.getId ty fun v => do
      let r ← Core.transform tgt (pre := fun s => do
        if !s.hasLooseBVars && fs.contains s then return .done v
        return .continue)
      mkForallFVars #[v] r
    let ng ← mkFreshExprSyntheticOpaqueMVar body (← g.getTag)
    let u ← getLevel body
    g.assign (mkApp (mkApp2 (mkConst ``id [u]) body ng) s₀)
    replaceMainGoal [ng.mvarId!]

/-! ### `apply_unchecked` -/

/-- Assign the unassigned metavariables of the pattern `p` from the corresponding subterms of
`t`, after removing metadata. The matching descends through applications with the same number
of arguments whose heads are the same constant with the same number of universe levels, the same
free variable, or equal expressions other than metavariables; through the domains and bodies of
binders; and through projections with the same field index. Universe levels of equal constants
and of sorts are unified as far as possible. Every other difference between `p` and `t` is
ignored, as are applications whose head in `p` is a metavariable. A metavariable that is neither
assigned nor delayed-assigned, meeting a subterm `t` without loose bound variables, first has its
type matched against the type of `t`, and is then assigned `t` unless that matching assigned it.
An assigned metavariable is left as it is, whatever it meets. Pairs already visited, and patterns
without metavariables, are skipped. -/
private partial def laxMatch (visited : IO.Ref (Std.HashSet (Expr × Expr))) (p t : Expr) :
    MetaM Unit := do
  let p := p.consumeMData
  let t := t.consumeMData
  if !p.hasMVar then return
  if (← visited.get).contains (p, t) then return
  visited.modify (·.insert (p, t))
  match p, t with
  | .mvar m, t =>
    if t.hasLooseBVars then return
    if (← m.isAssigned) then return
    if (← m.isDelayedAssigned) then return
    laxMatch visited (← instantiateMVars (← m.getType)) (← inferType t)
    unless (← m.isAssigned) do m.assign t
  | p@(.app ..), t@(.app ..) =>
    let pf := p.getAppFn
    let tf := t.getAppFn
    let pa := p.getAppArgs
    let ta := t.getAppArgs
    if pa.size != ta.size then return
    let same ← match pf, tf with
      | .const n us, .const n' vs =>
        if n == n' && us.length == vs.length then
          for u in us, v in vs do discard <| isLevelDefEq u v
          pure true
        else pure false
      | .fvar a, .fvar b => pure (a == b)
      | .mvar _, _ => pure false
      | _, _ => pure (pf == tf)
    if !same then return
    for i in [0:pa.size] do laxMatch visited pa[i]! ta[i]!
  | .const n us, .const n' vs =>
    if n == n' && us.length == vs.length then
      for u in us, v in vs do discard <| isLevelDefEq u v
  | .sort u, .sort v => discard <| isLevelDefEq u v
  | .lam _ d₁ b₁ _, .lam _ d₂ b₂ _ => laxMatch visited d₁ d₂; laxMatch visited b₁ b₂
  | .forallE _ d₁ b₁ _, .forallE _ d₂ b₂ _ => laxMatch visited d₁ d₂; laxMatch visited b₁ b₂
  | .proj _ i e₁, .proj _ j e₂ => if i == j then laxMatch visited e₁ e₂
  | _, _ => pure ()

/-- `apply_unchecked c with [x₁ := e₁, …] using [h₁, …, hₙ]` closes the main goal by the
constant `c` applied to one argument for each binder of the `∀`-telescope of its type, read
syntactically (without unfolding). Each binder gets a fresh metavariable, and the steps are:

1. the binders named `xᵢ` are assigned the terms `eᵢ`, elaborated without expected type, so that
   a named binder always receives its term; naming a binder twice, or a name that is not a binder
   of `c`, is an error;
2. the type of each named binder is matched against the type of its term, and then the
   conclusion of `c` against the goal, by the syntactic matching described at `laxMatch`;
3. the binders that are not named and whose types, with the assignments made so far
   instantiated, are propositions are listed in order; their number must be `n`, and the `i`-th
   of them has its type matched against the type of `hᵢ` and is then assigned `hᵢ` unless it is
   already assigned (a binder assigned by an earlier matching keeps its assignment and still uses
   up `hᵢ`). A binder whose type becomes a proposition only through the matchings of this step
   is not in the list; such a binder can be named in step 1.

The tactic fails when a binder remains unassigned. No assignment and no type is checked by the
elaborator, and no diagnostic is emitted for subterms that do not fit together: the kernel checks
the resulting proof term. -/
elab "apply_unchecked " c:ident " with " "[" xs:(ident " := " term),* "]" " using " "["
    hs:term,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let name ← realizeGlobalConstNoOverloadWithInfo c
  let f ← mkConstWithFreshMVarLevels name
  let mut ty ← inferType f
  let mut ms : Array Expr := #[]
  let mut names : Array Name := #[]
  while ty.isForall do
    let .forallE n d b _ := ty | unreachable!
    let m ← mkFreshExprMVar d (userName := n)
    ms := ms.push m
    names := names.push n
    ty := b.instantiate1 m
  let visited ← IO.mkRef ({} : Std.HashSet (Expr × Expr))
  let mut named : Std.HashSet MVarId := {}
  let mut given : Array (Expr × Expr) := #[]
  for x in xs.getElems do
    let n := x.raw[0].getId
    let some i := names.findIdx? (· == n) | throwError "apply_unchecked: no binder {n}"
    let m := ms[i]!.mvarId!
    if named.contains m then throwError "apply_unchecked: binder {n} named twice"
    let v ← Term.elabTerm x.raw[2] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    m.assign v
    named := named.insert m
    given := given.push (ms[i]!, v)
  for (m, v) in given do
    laxMatch visited (← m.mvarId!.getType) (← instantiateMVars (← inferType v))
  laxMatch visited ty (← instantiateMVars (← g.getType))
  let mut props : Array Expr := #[]
  for m in ms do
    if !named.contains m.mvarId! then
      let d ← instantiateMVars (← m.mvarId!.getType)
      if (← try isProp d catch _ => pure false) then props := props.push m
  let hs := hs.getElems
  if hs.size != props.size then
    throwError "apply_unchecked: {props.size} propositional binders, {hs.size} terms"
  for h in hs, m in props do
    let hv ← instantiateMVars (← Term.elabTerm h none)
    laxMatch visited (← m.mvarId!.getType) (← instantiateMVars (← inferType hv))
    unless (← m.mvarId!.isAssigned) do m.mvarId!.assign hv
  let v ← instantiateMVars (mkAppN f ms)
  if v.hasMVar then
    let mut un : Array Name := #[]
    for m in ms, n in names do
      if (← instantiateMVars m).hasMVar then un := un.push n
    throwError "apply_unchecked: unassigned binders {un}"
  g.assign v
  replaceMainGoal []

/-! ### `zeta_type%` -/

/-- `zeta_type% e` is the term `e` with the type obtained from its type by instantiating every
`let`, given through `mkExpectedTypeHint`. It turns the equation lemma of a definition whose body
contains `let`s into an equation without them. -/
elab "zeta_type% " e:term : term => do
  let e ← Term.elabTerm e none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t ← instantiateMVars (← inferType e)
  let t' ← Core.transform t (pre := fun x => match x with
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | _ => return .continue)
  mkExpectedTypeHint e t'

end Langlands.Tactic.ApplyUnchecked
