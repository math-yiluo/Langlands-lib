# Local components of a cyclic base change with two special supercuspidal places

The module `Langlands.TraceFormula.CuspidalCyclicBaseChangeLocalComponentsAtSpecialPlacesStatement`
defines the proposition `CuspidalCyclicBaseChangeLocalComponentsAtSpecialPlacesStatement` and
does not prove it. Its universe parameters are `u uV uW`: `K` and `L` live in `u`, and `uV`,
`uW` are the universes of the spectral presentations `D` of `S` and `P` of `T`.

It describes the local components of a weak base change at every finite place where the simple
trace formula determines them. It belongs to the package described on the page of
`Langlands.TraceFormula.CyclicSpecialPlace`.

## The statement

The fields `K L : Type u`, `σ`, `l`, the hypothesis on the infinite places and the character `η`
with `η.HasNormKernel L` are as in `CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement`.
Further:

- `S` is a cuspidal operator realization of `GL_{r+1}` over `K` with unitary central character
  and `D : CuspidalSpectralPresentation.{u, uV} S`; `T` is a cuspidal operator realization of
  `GL_{r+1}` over `L` and `P : CuspidalSpectralPresentation.{u, uW} T`;
- every finite local component of `D` and of `P` is irreducible and admissible;
- `P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem` (module
  `Langlands.Representation.Unramified.WeakTransfer`);
- `v₁ ≠ v₂` are special places (`IsCyclicSpecialPlace σ l`), with
  `S.HasLiftableSupercuspidalComponent L η v₁` and `(D.localComponent v₂).IsSupercuspidal`.

Write `π_v = D.localComponent v` and `Π_w = P.localComponent w`. The conclusion is the
conjunction of three clauses.

- **(a)** For every finite `v` with `IsCyclicShiftSplit K L (v.adicCompletion K) σ l` and every
  place `w` above `v`, the representation `completionPlaceAboveRepresentation v w Π_w` of
  `GL_{r+1}(K_v)` (the pullback along `K_v → L_w`, module
  `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftStatement`) is equivalent to `π_v`.
- **(b)** For every finite `v ≠ v₁, v₂` with a single place `w` above it, give `K_v ⊗_K L` its
  module topology and put `σv = id ⊗ σ` and
  `PiV = tensorPlaceAboveRepresentation v w Π_w` (the pullback along `K_v ⊗_K L → L_w`). Then
  `π_v` and `PiV` are admissible, and there are a `σv`-intertwiner `A` of `PiV` and `c` with
  `IsSigmaLift σv l π_v hπ PiV hP A c` (module `Langlands.BaseChange.TwistedCharacter`;
  Henniart–Lemaire II.2.7): `c ≠ 0` and `tr(PiV(φ) ∘ A) = c · tr π_v(f)` for all Haar measures
  and all concordant Schwartz–Bruhat functions. This is the form of clause 5 of
  `CuspidalCyclicBaseChangeLiftAnyDegreeStatement`.
- **(c)** For `v = v₂`, and for `v = v₁` when moreover `S.HasLiftableSupercuspidalComponent L η v₂`,
  and for a single place `w` above `v`: with the same `σv` and `PiV`, `π_v` and `PiV` are
  admissible and there are a `σv`-intertwiner `A` and `c ≠ 0` with
  `tr(PiV(φ) ∘ A) = c · tr π_v(f)` (for `μL` and `μK`) for all Haar measures `μK` on
  `GL_{r+1}(K_v)` and `μL` on `GL_{r+1}(K_v ⊗_K L)` (Borel σ-algebras) and all Schwartz–Bruhat
  `φ` supported in the `σv`-elliptic set (`IsSigmaEllipticSupported`) and `f` supported in the
  regular elliptic set (`IsEllipticSupported`), with `det g` a norm from `(K_v ⊗_K L)ˣ` whenever
  `f g ≠ 0`, that are concordant for `μK` and `μL`. This is the conclusion of
  `CyclicBaseChangeEllipticTraceIdentityStatement` (module
  `Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement`); its `PiV` is the same
  representation, written out.

The statement says nothing at a place with an intermediate number of places above it, and at a
special place with a single place above it gives the elliptic identity only (limits 4 and 5 on
the page of `CyclicSpecialPlace`). In degree `l = 1` it is empty.

## Instances and related statements

- If `v₁` and `v₂` split, clauses (a) and (b) are clauses 4 and 5 of
  `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` for the pair `(D, P)` (there every place other
  than `v₁, v₂` with a single place above it is covered by (b), and `v₁, v₂` are covered by (a)).
- Clause (c) and `CyclicBaseChangeEllipticTraceIdentityStatement` (module
  `Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement`) have the same
  conclusion: at a place `v` with a single place `w` above it, `π_v` and `Π_w` are admissible
  and there are a `σv`-intertwiner `A` and `c ≠ 0` with `tr(Π_w(φ) ∘ A) = c · tr π_v(f)` for all
  Haar measures and all concordant `φ`, `f` with `φ` supported in the `σv`-elliptic set and `f`
  in the regular elliptic set with determinants in the local norms. The hypotheses differ.

  *Hypotheses of `CyclicBaseChangeEllipticTraceIdentityStatement`:* `l` prime; `L/K` unramified
  at the infinite places; two finite places `v ≠ v'` of `K` with single places `w`, `w'` of `L`
  above them; a cuspidal realization `S` over `K` with unitary central character, a cuspidal
  realization `T` over `L` whose class is a weak base change of that of `S`, and a presentation
  of `T` with **supercuspidal upper components** at `w` and at `w'`; a presentation of `S` with
  irreducible admissible component at `v`. Nothing is assumed about the lower components.

  *Hypotheses of clause (c):* every infinite place of `K` cyclic-shift split; presentations `D`,
  `P` with irreducible admissible finite components in arithmetic weak base change; two special
  places `v₁ ≠ v₂`; a **liftable supercuspidal lower component** at `v₁` and a **supercuspidal
  lower component** at `v₂`. The clause is asserted at `v = v₂`, and at `v = v₁` when the lower
  component at `v₂` is liftable as well. Nothing is assumed about the upper components.

  The local fact that relates the two sets is Henniart–Lemaire II.4.12 (printed p. 96;
  `CuspidalSigmaLiftStructureStatement`, module `Langlands.BaseChange.CuspidalSigmaLiftStructureStatement`).
  A `σ`-lift `Π` of an irreducible supercuspidal `π` is irreducible by definition
  (Henniart–Lemaire II.2.7, printed p. 67). Let `s` be the order of the stabilizer of `π` among
  the characters `η_vⁱ ∘ det`. Then `Π ≅ Π₁ × Π₁^σ × ⋯ × Π₁^{σ^{s-1}}`, normalized parabolic
  induction (`sigmaOrbitProduct`) of `s` conjugate supercuspidal factors. So **`Π` is
  supercuspidal exactly when the stabilizer is trivial**, that is, when `π` is liftable:
  - for `s = 1`, `Π ≅ Π₁` is supercuspidal;
  - for `s > 1`, `Π` is irreducible and induced from a proper parabolic subgroup, so its Jacquet
    module along that subgroup is not zero (by the adjunction of Bernstein–Zelevinsky 1977,
    Proposition 2.3(b)) and `Π` is not supercuspidal (§2.4 there).

  The Library derives `CuspidalSigmaLiftStructureStatement` from four local statements, two of
  which it states without proof (`cuspidalSigmaLiftStructure_from_selfPair`). Passing between
  the two sets of hypotheses also needs, at each place where it is made, the local–global
  compatibility of Arthur–Clozel, Theorem III.5.1 (printed p. 212): the upper component of a
  cuspidal weak base change in prime degree with unitary central character is a `σ`-lift of the
  lower one. The Library does not contain it.

  1. *From that statement to (c), with `v = v₂` and `v' = v₁`.* Supercuspidality of the lower
     components at `v` and `v'` is `RestrictedCyclicWeakBaseChangeSupercuspidalStatement`, stated
     without proof. Liftability at `v'` needs Theorem III.5.1 at `v'` and the criterion above: a
     supercuspidal `σ`-lift forces a trivial stabilizer.
  2. *From (c) to that statement.* Upper supercuspidality at both places needs Theorem III.5.1
     and liftability **at both places**. At `v₁` liftability is a hypothesis of (c). At `v₂` it is
     a hypothesis only in the second case of (c), where the lower component at `v₂` is liftable
     too.
  3. *The twist-stable case at `v₂`.* Clause (c) at `v₂` allows `π_{v₂} ≅ π_{v₂} ⊗ (η_{v₂} ∘ det)`.
     A non-split special place occurs only in prime degree, so then `s = l`. By Theorem III.5.1 and
     II.4.12, `Π_{w₂}` is the product of `l` conjugate supercuspidal representations of
     `GL_{(r+1)/l}(L_{w₂})`, which is properly induced and not supercuspidal. The hypotheses of
     `CyclicBaseChangeEllipticTraceIdentityStatement` then fail at `w₂`, and clause (c) at `v₂` is
     not an instance of it. In this case (c) comes only from the comparison below (paragraph (c)
     of the next section). There `π_{v₂}` serves as the elliptic place, and only its
     supercuspidality is used, through `supercuspidalEllipticNormTest`, which has no twist
     condition. Nothing about `Π_{w₂}` beyond its occurrence in `P` is used.

  The Library establishes none of these passages. The two statements are recorded with their own
  hypotheses.

This module contains none of these implications.

## How the statement can be proved

The argument is the comparison of the lift (page of
`CuspidalCyclicBaseChangeLiftAtSpecialPlacesStatement`, steps 0–5, same notation), applied to
the given pair, followed by a variation of the test functions at one place at a time, as in
Arthur–Clozel, Chapter 1, §6.3 and Theorem III.5.1. It is not formalized in this module. In
degree one the hypothesis on `v₁` never holds, so assume `l ≥ 2`.

**A. The pair.** Normalize as in step 0 of the lift: `weakBaseChangeSplitCentre` (module
`Langlands.Automorphic.Unramified.WeakBaseChangeSplitCentre`) twists `S` by `χ ∘ det` and `T` by
`χ ∘ N_{L/K} ∘ det`, `χ = ‖·‖_K^{it}`, so that both are trivial on the split centre, and
`isArithmeticWeakBaseChangeOf_heckeDeterminantTwist` keeps the arithmetic weak base change of the
twisted presentations; the twists change the local components by unramified characters, so the
conclusions for the twisted pair give those for `(S, T)`. The class of `T` is `σ`-stable by
`cuspidalWeakBaseChangeGaloisStability` with `cuspidalSpectralRigidity.2.2`, and
`cyclicScalarStableSummandOfGaloisStable` (module
`Langlands.TraceFormula.CyclicScalarStableSummandOfGaloisStable`) gives the unique
`σ`-fixed summand `Q_T` of the twisted cuspidal spectrum carrying `T`.

**B. The identity for the pair.** Use the global comparison of step 1 of the lift (one choice of
Haar measures and one constant `c > 0` for all levels, from
`cyclicScalarFactoredSpectralComparisonAtLevel`, archimedean tests from
`cyclicScalarLowerArchimedeanPositivity`) and reference arrays chosen as in steps 2–4 of the lift.
`cyclicScalarLiftFibre` (module `Langlands.TraceFormula.CyclicScalarLiftFibre`) gives a unique
`σ`-fixed upper summand with the base-changed Hecke character of `S`, which is `Q_T` because `T`
has that character, and a constant `k ≠ 0` such that for every matched test array at the level
whose lower tests are supported on norm determinants

`(upper weight of Q_T) = k · (lower weight of the summand of S)`.

`cyclicScalarWeightsAtPlace` (module `Langlands.TraceFormula.CyclicScalarWeightsAtPlace`) writes
both weights, for arrays whose pairs at the places other than `v` are fixed, as a coefficient
times the local factor at `v`; `cyclicScalarLowerPresentationFactor` identifies the lower factor
with `tr π_v(f_v)`, and `cyclicScalarUpperGroupedPresentationFactor` the upper factor with the
twisted trace of the components of `P` above `v`, grouped as a representation of
`GL_n(K_v ⊗_K L)`, against an intertwiner. On a reference array the lower local traces do not
vanish (steps 2–4 of the lift), so neither do the upper factors, and

`U_v(φ_v) = c_v · L_v(f_v)`, `c_v ≠ 0`,

for every concordant pair `(φ_v, f_v)` at `v` with `f_v` supported on norm determinants that can
replace the reference pair in a matched array: a pair of cusp forms at the cusp place, a pair with
elliptic support at the elliptic place, any such pair at the other places of the level (enlarge
the level to contain `v`). The constant does not depend on the Haar measures: replacing `μK` by
`s μK` and `μL` by `s' μL`, `(φ, f)` is concordant for the new measures exactly when
`(φ, (s/s') f)` is concordant for the old ones, and both sides scale accordingly.

**(a) Split places.** At a split `v` every test is supported on norm determinants
(`cyclicNormSupported_of_split`).
- If `v` is not the cusp place of the reference arrays, `cyclicScalarSplitComponentRecovery`
  (module `Langlands.TraceFormula.CyclicScalarSplitComponentRecovery`) gives the clause: it
  varies the test at `v` and identifies each upper component above `v`, transported to `K_v`,
  with `π_v`, using proportional trace separation, or elliptic trace rigidity when `v` is the
  elliptic place, where it needs `π_v` supercuspidal; at `v₂` this is a hypothesis.
- If `v = v₁` and `v₂` is split, exchange the two places: both are liftable, and
  `cyclicLiftMatchedFiniteTests` gives reference arrays with cusp place `v₂` and elliptic place
  `v₁`; the previous case applies.
- If `v = v₁` and `v₂` is not split, `v₁` is the only possible cusp place. B at `v₁` gives
  `λ tr ρ(g) = c_{v₁} tr π_{v₁}(g)` for the cusp forms `g`, where all components above `v₁` are
  isomorphic to one `ρ` by `σ`-stability, the upper test is `g ⊗ e ⊗ ⋯ ⊗ e`, and `λ ≠ 0`
  (`splitTensorTwistedTrace`). Take `g = f(z ·)` with `f` the cusp-form pseudo-coefficient of
  `π_{v₁}` (`exists_cuspForm_pseudoCoefficient`) and `z` central: `tr τ(f(z ·)) = ω_τ(z)⁻¹ tr τ(f)`
  gives `ω_ρ = ω_{π_{v₁}}` and `tr ρ(f) ≠ 0`, so `ρ ≅ π_{v₁}` by the vanishing property of the
  pseudo-coefficient. The Library has no theorem for this recovery at the cusp place; its
  inputs (`cyclicScalarWeightsAtPlace`, `cyclicScalarUpperGroupedPresentationFactor`,
  `splitTensorTwistedTrace`, `exists_cuspForm_pseudoCoefficient`) are proved.

**(b) Places with a single place above them, other than `v₁, v₂`.** B gives
`tr(PiV(φ) ∘ A) = c_v tr π_v(f)` for all concordant pairs with `f` supported on norm determinants.
A concordant `f` has orbital integrals vanishing off the norms, so `f · (1_{N_v} ∘ det)` has the
same regular semisimple orbital integrals (`N_v` is open of finite index,
`IsCyclicAlgebra.normRange_isOpen_finiteIndex`). The identity for every concordant pair, as
`IsSigmaLift` requires, then needs that `tr π_v(f)` depends only on the regular semisimple
orbital integrals of `f`: the Weyl integration formula (`WeylIntegrationFormulaStatement`,
module `Langlands.BaseChange.WeylIntegrationFormulaStatement`, stated without proof) and the
local integrability of characters (Henniart–Lemaire II.2.8, printed p. 68), which the Library
does not contain. These are the open inputs of clause (b).

**(c) The special places with a single place above them.** At `v = v₂`, the elliptic place, the
pairs of (c) have lower tests supported on norm determinants, and the reference pair of step 4 of
the lift has `L_{v₂}(f_{v₂}) ≠ 0`. So B gives the elliptic identity with `c = c_{v₂} ≠ 0`, with no
appeal to the Weyl integration formula. Whether `π_{v₂} ≅ π_{v₂} ⊗ η_{v₂}` plays no role: only its
supercuspidality enters step 4 (`supercuspidalEllipticNormTest` when `v₂` is not split). In the
twist-stable case `Π_{w₂}` is properly induced (item 3 of the comparison above), and the identity
obtained here is the only source of (c) at `v₂`. If `S` also has a liftable supercuspidal component at `v₂`,
exchange the roles of the two places (cusp forms at `v₂`, elliptic place `v₁`) and obtain the
same identity at `v₁`. Without that hypothesis the tests at a non-split `v₁` must stay cusp
forms, and the argument gives the identity there only for pairs of concordant cusp forms, which
the statement does not record.

**What the argument uses.** Besides the proved theorems named above, it uses the inputs of the
lift for its reference arrays: when the place carrying the cusp forms is not split,
`DiscreteSeriesSigmaLiftStatement`, `SigmaLiftSelfPairLFactorStatement` and
`SigmaStableSupercuspidalDescentStatement`, stated without proof, and, when a special place is
not split, the assembly of local pairs for which the Library has no theorem. Clause (b) uses in
addition the Weyl integration formula and the local integrability of characters, and clause (a)
at a split cusp place `v₁` with `v₂` not split the recovery argument above, which the Library
does not state.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula*, Annals of Mathematics Studies 120 (1989), registered as
`arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`; PDF page = printed page
+ 14): Chapter 1, §6.3, printed pp. 54–57 (the local identities obtained from the global one by
fixing the other places, identity at `v₃` on p. 57); Chapter III, Theorem 3.1, printed p. 201,
and Theorem 5.1 with its proof, printed p. 212 (the local identity at every place for a cuspidal
weak base change).

G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mém. SMF 124 (2011), registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61` (SHA-256
`7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`; PDF page = printed page
+ 8): II.2.7, printed p. 67 (definition of a `σ`-lift); II.2.8, printed p. 68; II.4.12, printed
p. 96 (structure of the `σ`-lift of a supercuspidal representation); II.6.3–II.6.20, printed
pp. 119–135 (the identity at `v₀` in II.6.13).

I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
Ann. Sci. ENS (4) 10 (1977), 441–472, registered as `bernstein-zelevinsky-1977-induced-i`:
§§2.3–2.4, printed pp. 446–447: Proposition 2.3(b), the Jacquet functor `r_{M,G}` is left
adjoint to parabolic induction `i_{G,M}`, so `Hom(r_{M,G}(i_{G,M} ρ), ρ) ≅ End(i_{G,M} ρ) ≠ 0`
for `ρ ≠ 0` and a representation induced from a proper parabolic subgroup has a nonzero Jacquet
module; §2.4, cuspidality is the vanishing of all proper Jacquet modules.

The statement is derived content, formulated for this Library. Neither source states these
local clauses for two special supercuspidal places in this form.
