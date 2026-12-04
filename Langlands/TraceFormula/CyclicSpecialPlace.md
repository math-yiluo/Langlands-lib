# Special places for cyclic base change by simple trace formulas

The module `Langlands.TraceFormula.CyclicSpecialPlace` defines two predicates. Four
statement modules use them; together they form a package of cyclic base change for cuspidal
classes with two special supercuspidal places:

- `CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement`: existence of the lift;
- `CuspidalCyclicBaseChangeLocalComponentsAtSpecialPlacesStatement`: the local components of a
  lift;
- `CyclicStableCuspidalDescentAtSpecialPlacesStatement`: descent of a `σ`-stable class;
- `CyclicStableCuspidalDescentFibreAtSpecialPlacesStatement`: the fibre of the descent.

The module defines and proves nothing else. This page explains the two predicates and records
where the simple trace formula stops, so that no statement of the package asks for more.

## The definitions

**`IsCyclicSpecialPlace σ l v`** (namespace `Langlands.TraceFormula`, universes `uF uE` of
`K` and `L`, both implicit). For a number field `K`, a `K`-algebra `L` that is a field, an
automorphism `σ : L ≃ₐ[K] L`, `l : ℕ` and a finite place `v` of `K`, it is the disjunction

`IsCyclicShiftSplit K L (v.adicCompletion K) σ l ∨ l.Prime`.

The first alternative (module `Langlands.TraceFormula.CyclicFieldGlobalizationStatement`) says
that `K_v ⊗_K L ≅ K_vˡ` as `K_v`-algebras with `id ⊗ σ` acting as the cyclic shift. When
`IsCyclicAlgebra σ l` holds and `l` is prime, every finite place splits in this way or has a
single place of `L` above it (`primeCyclicFinitePlaceDichotomy`, module
`Langlands.TraceFormula.PrimeCyclicFinitePlaceDichotomy`). So a special place is cyclic-shift
split or, in prime degree, has a single place above it. In degree `l = 1` the algebra `L` is
`K` itself, every finite place is cyclic-shift split and has a single place above it, and every
finite place is special by the first alternative. In composite degree a place that is not
cyclic-shift split is never special; this covers a place with an intermediate number of places
above it and a place with a single place above it (limit 5 below).

**`CuspidalOperatorRealization.HasLiftableSupercuspidalComponent S L η v`** (namespace
`Langlands.Automorphic.CuspidalOperatorRealization`, universes `uF uE uV`: those of `K`, of `L`
and of the spectral presentations of `S`). For a cuspidal operator realization `S` of
`GL_{r+1}` over `K` (with `CompactSpace (AdeleQuotient K)`), a number field `L` with
`[Algebra K L]`, a Hecke character `η` of `K` and a finite place `v` of `K`, it is the
conjunction of

1. `IsoClass.HasSupercuspidalComponent S.isoClass v` (module
   `Langlands.Automorphic.SupercuspidalComponent`): some spectral presentation of `S` has a
   supercuspidal local component at `v`;
2. if `v` has a single place of `L` above it (`∃ w₀ : FinitePlacesAbove L v, ∀ w, w = w₀`),
   then `¬ S.HasTwistStableSupercuspidalComponent η v` (module
   `Langlands.Automorphic.Unramified.NonsplitTwistStablePair`): no spectral presentation of `S`
   has at `v` a supercuspidal component whose class equals that of its twist by
   `η_v ∘ det`.

Two presentations of `S` with irreducible components at `v` have isomorphic components there
(`CuspidalSpectralPresentation.localComponent_isoClass_eq`, module
`Langlands.Automorphic.AssociatedPresentationComparison`). So, writing `S_v` for the local
component, the predicate says: `S_v` is supercuspidal and, if `v` has a single place above it,
`S_v ≇ S_v ⊗ (η_v ∘ det)`.

In the statements of the package `L` is a cyclic `K`-algebra of degree `l` with generator `σ`
(`IsCyclicAlgebra σ l`) and `η.HasNormKernel L`: `η` takes the value `1` exactly on the norms
of idele classes of `L`.

- If `l ≥ 2` and `v` is cyclic-shift split, then `v` has `l` places above it, condition 2 is
  empty, and a supercuspidal component at `v` is liftable.
- If `l = 1`, then the idele-class norm is surjective, so `η` is trivial, every place has a
  single place above it and every component is isomorphic to its twist by `η_v ∘ det`. So
  `HasLiftableSupercuspidalComponent` never holds, although every place is cyclic-shift split,
  and the statements that assume it are empty in degree one.
- If `l` is prime and `v` has a single place above it, then `η_v` has order `l` and kernel the
  local norm group, and condition 2 says that the stabilizer of `S_v` in the group of
  characters `η_vⁱ ∘ det` is trivial.

## Origin of the conditions

Arthur and Clozel prove the local base change and its global comparison by the simple trace
formula of `GL_n` over `K` and its twisted form over `L` (Arthur–Clozel 1989, Chapter 1,
§6.3, printed pp. 54–57; the simple formulas are Lemmas I.2.4 and I.2.5, printed pp. 13–14).
The simple formulas need, at one place, test functions with vanishing constant terms (cusp
forms) on both sides that see the given representation, and at a second place test functions
supported on the elliptic set. Arthur and Clozel take both places split. At a split place a
pseudo-coefficient `f` of a supercuspidal component and the tensor `f ⊗ e ⊗ ⋯ ⊗ e`
(`e` a normalized idempotent) are matching cusp forms; this is the first branch of
`splitSupercuspidalAuxiliaryTests` (module `Langlands.BaseChange.SplitSupercuspidalAuxiliaryTests`).

At a place with a single place `w` above it, in prime degree, matching cusp forms that see
`S_v` come from a `σ`-lift `Π_w` of `S_v`. If the stabilizer of `S_v` in the characters
`η_vⁱ ∘ det` is trivial, `Π_w` is irreducible and supercuspidal (Henniart–Lemaire 2011,
II.4.12, printed p. 96; `CuspidalSigmaLiftStructureStatement`), and the matching of cusp forms
for the `σ`-stable supercuspidal `Π_w` (`TwistedSupercuspidalCuspFormMatchingStatement`) gives
them. The `σ`-lift of a supercuspidal `S_v` is supercuspidal exactly when that stabilizer is
trivial: if `S_v ≅ S_v ⊗ η_v`, the `σ`-lift is an irreducible representation induced from a proper
parabolic subgroup (II.4.12 with stabilizer of order `l`), and there are no such cusp forms. This
is condition 2.

The elliptic place only needs a supercuspidal component: its character does not vanish on the
regular elliptic norms, and functions supported there have concordant partners
(`ellipticTransfer`, module `Langlands.BaseChange.EllipticTransfer`). This is why the second
special place of the lift needs no liftability.

## Where the simple trace formula stops

The statements of the package ask for nothing beyond the following limits.

1. If `l > 1` and `S ≅ S ⊗ (η ∘ det)`, the base change of `S` is a proper isobaric sum and
   does not lie in the cuspidal spectrum (Arthur–Clozel, Theorem III.4.2, printed p. 202, in
   prime degree). No existence statement of the package covers it. The lift is stated under a
   liftable supercuspidal component at `v₁`. If `v₁` has a single place above it, this excludes
   the case directly: `S ≅ S ⊗ (η ∘ det)` gives `S_{v₁} ≅ S_{v₁} ⊗ (η_{v₁} ∘ det)`, which
   condition 2 of `HasLiftableSupercuspidalComponent` forbids. If `v₁` is cyclic-shift split,
   the argument of the lift produces a cuspidal lift, so a class with a supercuspidal component
   at a split place is not in this case. In degree one `η` is trivial, every class is
   isomorphic to its twist, and its base change is the class itself, which is cuspidal; the
   limit does not apply there, and the lift statement is empty there because no component is
   liftable (see above).
2. If both special places are not cyclic-shift split (so `l` is prime and each of them has a
   single place above it) and both components are twist-stable, neither group has a place for
   matching cusp forms that see the class. The case is stated separately as
   `RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement` (module
   `Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement`).
   The package asks for one liftable place. A cyclic-shift split place always carries matching
   cusp forms (this includes every place in degree one).
3. Special components that are discrete series but not supercuspidal need pseudo-coefficients
   of discrete series and the invariant trace formula. The package assumes supercuspidal
   components.
4. At a special place the trace formula gives the elliptic identity, that is, the twisted trace
   identity for test functions supported on the elliptic set, and not the `σ`-lift identity for
   all concordant pairs. Clause (c) of the local components statement is stated in that form.
5. For `l > 1`, at a special place that is not cyclic-shift split the local theory of `σ`-lifts
   is used in prime degree (Henniart–Lemaire II.4.12). `IsCyclicSpecialPlace` encodes this: a
   place that is not cyclic-shift split is special only in prime degree, and then it has a
   single place above it. In degree one every place has a single place above it and is special
   because it is cyclic-shift split; no local theory of `σ`-lifts is needed there.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989), registered as
`arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`; PDF page = printed page
+ 14): Chapter 1, Lemmas 2.4 and 2.5, printed pp. 13–14; §6.3, printed pp. 54–57.

G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mém. SMF 124 (2011), registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`; PDF page = printed page
+ 8): II.4.12, printed p. 96.

The two predicates are derived content, formulated for this Library. Neither source names
them.
