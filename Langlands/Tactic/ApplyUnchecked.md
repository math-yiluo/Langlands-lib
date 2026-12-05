# The tactics `canonicalize_proofs`, `generalize_found` and `apply_unchecked`

Module `Langlands.Tactic.ApplyUnchecked`. It defines three tactics and one term elaborator, in the
namespace `Langlands.Tactic.ApplyUnchecked`, and proves no mathematics. It imports
`Lean.Elab.Tactic.ElabTerm`, `Lean.Meta.Transform` and `Lean.Meta.Closure` from Lean itself and
nothing else.

## Purpose

Equations between morphisms built from derived functors, adjunctions and comparison isomorphisms
are large expressions with much sharing, and unfolding them is very expensive. Such an equation
is best proved by an abstract diagram chase: a lemma about arbitrary categories, functors,
adjunctions and morphisms, whose hypotheses are the defining equations and coherence identities
of the concrete situation. Applying that lemma by `exact` or `apply` makes the elaborator unify
the abstract statement with the concrete goal and the hypotheses, and this unification can unfold
the concrete terms. The tools of this module build the application syntactically and leave all
checking to the kernel. They build terms without type-checking them, so they cannot produce an
unsound proof: the kernel accepts the declaration exactly when the assembled term has the stated
type up to conversion, and otherwise the declaration fails.

When two applications of the same projection function (such as `Functor.map`, `NatTrans.app`,
`Iso.hom` or `CategoryStruct.comp`) differ syntactically, kernel conversion can unfold their
structure arguments, even if the difference comes only from proof arguments. The tactics
therefore make the proof term as uniform as possible: equal propositions get the same proof, and
each isomorphism or adjunction occurs in one syntactic form, as a variable.

## The tools

- `canonicalize_proofs` replaces, in the main goal `G`, the *proof leaves* met by its traversal by
  the first proof leaf met with the same expected type (in the order of the traversal: the head of
  an application, then its arguments from left to right). A proof leaf is an argument of an
  application that has no loose bound variables and whose expected type has neither loose bound
  variables nor metavariables and is a proposition. The expected type of an argument is read off the
  type of the head of its application, instantiated with the preceding arguments, which may mention
  variables bound in `G`; when this type is not syntactically a `∀` and has no loose bound
  variables, it is put in weak head normal form at reducible transparency. Hence an argument is not
  a proof leaf when the head of its application mentions a variable bound in `G`, when the
  instantiated type of the head at that argument mentions such a variable and is not syntactically a
  `∀`, or when that type is not a `∀` even after this normalization; closed proofs in applications
  whose other arguments mention bound variables (such as `P n p` under `∀ n`) are proof leaves. The
  traversal treats each proof leaf as a leaf: it does not enter it, whether the leaf is replaced or
  is the first of its expected type, so proofs inside a proof leaf are left as they are: with
  hypotheses `p q : True`, `f : True → 0 = 0` and `Q : 0 = 0 → Prop`, the goal `P 0 p ∧ Q (f q)`
  stays unchanged, because the leaf `f q` is the first of its expected type and is not entered, so
  `q` is not met. The traversal enters every other argument, the heads of applications, binders,
  `let`s, metadata and projections, without instantiating bound variables, and caches its results by
  structural equality. The new goal `G'` and the old goal are the instances of an auxiliary
  definition `M`, abstracted over the replaced positions, at the replacing and at the original
  proofs. The old goal is closed by `Eq.mp (Eq.refl (M ps)) n`, with `ps` the original proofs and
  `n` the metavariable of the new goal. The kernel thus has to check that `M ps` and `M rs` agree:
  two applications of the same definition (declared with regular reducibility hints) whose
  arguments differ only in proofs with the same expected types.
- `generalize_found x := e` replaces the main goal `G` by `∀ x, G[x]`, where the found occurrences
  of `e` become the bound variable `x`, and closes `G` by `id m s₀`, with `m` the metavariable of
  the new goal and `s₀` the first occurrence found. The search visits the subterms that
  `Lean.Core.transform` visits: the head and arguments of an application (not its intermediate
  prefixes), binders, `let`s and projected structures, without instantiating bound variables; it
  stops at an occurrence and caches by structural equality. A visited subterm is an occurrence if it
  mentions no variable bound in `G`, has the head symbol and the number of arguments of `e`, and is
  equal to `e` as an expression or definitionally equal to `e` at instances transparency. A
  subterm that mentions a variable bound in `G` is never an occurrence, even if it is definitionally
  equal to `e` for every value of that variable. The replacement visits the same subterms in the
  same way, so every occurrence found is replaced, under binders too, and `s₀` lies in the context
  of `G`. The tactic fails if there is no occurrence; it emits no other message. Occurrences of
  different forms are all replaced by `x`, and the kernel then has to convert between them and
  `s₀`. The new goal is not type-checked by the elaborator. The `id` keeps `instantiateMVars` from
  β-reducing the application and substituting `s₀` back.
- `apply_unchecked c with [x₁ := e₁, …] using [h₁, …, hₙ]` closes the main goal by the constant `c`
  applied to one argument per binder of the `∀`-telescope of its type (read syntactically). Each
  binder gets a fresh metavariable. First, the binders named `xᵢ` are assigned the terms `eᵢ`
  (elaborated without expected type), so a named binder always gets its term, whatever the later
  matchings meet at its place; naming a binder twice, or naming no binder of `c`, is an error.
  Second, the types of the named binders are matched against the types of the `eᵢ`, and the
  conclusion of `c` against the goal. Third, the binders that are not named and whose types, with
  the assignments made so far instantiated, are propositions are listed in order; there must be
  `n` of them, and the `i`-th has its type matched against the type of `hᵢ` and is assigned `hᵢ`
  unless an earlier matching assigned it (it then keeps that assignment and still uses up `hᵢ`).
  For `readAny (α : Sort u) (x : α)`, the call `[α := True] using [True.intro]` lists `x`, whose
  type is `True` once `α` is assigned. A binder whose type becomes a proposition only through the
  matchings of the third step is not listed; it can be named instead. The matching descends only
  through applications with the same number of arguments whose heads are the same constant, the
  same free variable, or equal expressions other than metavariables, through the domains and
  bodies of binders and through projections with the same field index, unifies the universe
  levels of equal constants and of sorts, and ignores every other difference. It assigns a
  metavariable that is not yet assigned the first subterm without loose bound variables that it
  meets (after matching their types), and leaves an assigned metavariable as it is, whatever it
  meets. It skips patterns without metavariables and pairs already visited. The tactic fails if a
  binder remains unassigned. It checks no assignment and no type, and emits no diagnostic when
  terms do not fit together. In particular, when a named term and a matched subterm disagree at
  the place of a named binder, matching keeps the named term. The only check is the kernel's: it
  checks the assembled application against the goal and accepts it whenever the types agree up to
  conversion, also when matching met different terms at the place of an assigned binder (for
  instance two different indices of a family whose members all reduce to the same type).
- `zeta_type% e` is the term `e` with every `let` in its type instantiated, given through
  `mkExpectedTypeHint`. It turns the equation lemma `f.eq_1` of a definition whose body contains
  `let`s into an equation without them.

## Comparison with the other Library tactics

`Langlands.Tactic.GeneralizeUnchecked` defines `generalize_unchecked`, on which `generalize_found`
is modelled; `generalize_found` differs in closing the old goal with the first occurrence found
(rather than `e` as elaborated) and in never treating a subterm that mentions a variable bound in
the goal as an occurrence.
`Langlands.Tactic.ExactModProofs` defines `exact_mod_proofs`, which closes a goal by a term whose
type agrees with it up to proofs; `canonicalize_proofs` uses the same auxiliary-motive device to
make proofs uniform inside one goal.

## Use

In the Library, the proof of `traitGenericFibreAction_comp_comparison` (module
`Langlands.Correspondence.Laumon.TraitGenericFibreAction`) uses all four tools: it states the
equation lemmas of the Library constructions with `zeta_type%`, makes the proofs of the goal
uniform with `canonicalize_proofs`, replaces thirty-two isomorphisms, adjunctions and defined
morphisms by variables with `generalize_found`, and applies an abstract diagram chase with
`apply_unchecked`.
