# The λ-adic comparison and the Weil sheaves of weil-conjectures: design of the bridge

This note designs the module `Langlands/Geometry/LambdaAdicWeilSheaf.lean` (namespace
`Langlands.Geometry.LambdaAdicWeilSheaf`). The module joins the comparison of the Library's
λ-adic cohomology of lisse reduction systems with the pro-étale realization
(`Langlands.Geometry.LambdaAdicRealization`: `CoefficientPresentation`, `RealizationData`,
`ComparisonData`, `LambdaAdicComparisonStatement`) to the Weil sheaves of the pinned package
weil-conjectures (commit `a25955cd`), so that `SmoothProperLisseSystemPurityStatement` and
`ConstantSystemPurityStatement` (`Langlands.Geometry.EtaleSmoothProperPurity`) can be deduced
from the package theorem `AlgebraicGeometry.WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse`
(`WeilConjectures/ZetaFunction/LissePurity.lean`). The module contains definitions and
Prop-valued statements only. For each of six joints the note gives the declarations that meet,
the conventions on both sides, what the module defines or states, which steps of the later
proofs quote the package and which are new, and a size. Package paths below are relative to
`WeilConjectures/` in the package; package names are in the namespace `AlgebraicGeometry`
unless written otherwise.

## Setting and notation

- `k` is a finite field with `q = |k|` elements, `k̄ = AlgebraicClosure k`, `X₀` a scheme with
  `[X₀.Over (Spec k)]`, separated and of finite type; `f₀ = X₀ ↘ Spec k`.
- `X̄ = f₀.geometricFiber = X₀ ×_k k̄`, `p = f₀.geometricFiberProj : X̄ ⟶ X₀` and
  `a = f₀.geometricFiberToAlgebraicClosure : X̄ ⟶ Spec k̄`. The bridge regards `X̄` as the object
  `geometricFibre k X₀ : SeparatedFiniteType k̄` (base `Over.mk a`), so that `ComparisonData`
  over `Ω = k̄` applies to it.
- `σ = specGeometricFrobenius k = Spec γ`, with `γ` the inverse of `a ↦ a^q` on `k̄`;
  `Fr = f₀.geometricGaloisFrobenius = 𝟙 × σ`, an automorphism of `X̄` with `Fr ≫ p = p`
  (`Scheme.Hom.geometricGaloisFrobenius_hom_comp_geometricFiberProj`), semilinear over `k̄`.
- `Φ₀ = f₀.modelFrobenius` (the absolute `q`-power Frobenius of `X₀`) and
  `Φ = f₀.geometricFiberFrobenius = Φ₀ × 𝟙`, a morphism over `k̄`
  (`AlgebraicGeometry/GeometricFiberFrobenius.lean`).
- `F^{(q^j)}` is the absolute `q^j`-power Frobenius `Scheme.iterateFrobenius` of a scheme of
  characteristic `char k`.
- `ℓ ≠ char k` is prime, `𝒪`, `K`, `P : CoefficientPresentation ℓ 𝒪 K` are as in
  `LambdaAdicComparisonStatement`, `D : ComparisonData P` over `Ω = k̄`, `L` a lisse reduction
  system on `X₀` and `S = L ⋙ p^*` (`fibreSystem X₀ D.realization L`, the system
  `(D.realization.pull p).obj L`).
- `Λ = Profinite.padicAlgClRingObj ℓ` is the package's condensed ring `ℚ̲̄_ℓ`; the Library's
  `rationalRing ℓ X` is `condensedRingObj Λ X` and `Realized ℓ X` is its bounded constructible
  derived category. `E = ProEtale.adicSheafEquivCondensedMod ℓ X̄` is the package's equivalence
  between `ℓ`-adic sheaves (`ProEtale.AdicSheaf ℓ X̄`, the model in which `WeilSheaf` is
  defined) and modules over `condensedRingObj Λ X̄` (the model of the Library's realization).

## Declarations of the bridge

| Declaration | Content |
| --- | --- |
| `geometricFibre k X₀` | `X̄` as a separated finite-type scheme over `k̄` |
| `fibreSystem X₀ D.realization L` | `S = L ⋙ p^*` as a lisse system on `X̄` |
| `fibreFrobeniusCoefficient X₀ D.realization L j Fj hFj` | the Library's `Fj^* S ⟶ S` built from `frobeniusCoefficient` |
| `condensedCarrier F` | `E(F.carrier)`, the underlying sheaf of a Weil sheaf `F` as a `ℚ̲̄_ℓ`-module |
| `fibreGaloisFrobenius k X₀ j`, `fibreAbsoluteFrobenius k X₀ j` | `Frʲ` and `F^{(q^j)}` on `X̄` |
| `fibreFrobeniusPullbackIso j Fj hFr` | `Fj^* ≅ (Frʲ)^*` for `Fj = F^{(q^j)} ≫ Frʲ` (joint 1) |
| `condensedFrobeniusPowIso F j` | `(Frʲ)^* E(F) ≅ E(F)` from `WeilSheaf.frobeniusPowIso F j` |
| `derivedCarrier F hF` | `E(F)` in degree zero, an object of `Realized ℓ X̄` |
| `singlePullbackIso`, `singleIso` | derived pullback and isomorphisms of modules in degree zero |
| `derivedFrobeniusIso F hF j Fj hFr` | `L Fj^* (derived carrier) ≅ derived carrier` |
| `stalkDiagramIso` | the stalk diagram of `localOperator` versus that of `etaleStalk` |
| `WeilSheafData X₀ D L` | (W): Weil sheaf, lisseness, constructibility, isomorphism, Frobenius coherence |
| `WeilSheafData.CohomologyFrobenius` | (C) |
| `WeilSheafData.StalkFrobenius` | (S′): (S) at the geometric point `y` itself, with `F.stalkAt y j` |
| `WeilSheafData.ClosedPointStalkFrobenius` | (S): at `F.stalk x` with the power `j / deg x` |
| `LambdaAdicWeilSheafStatement` | existence of (W) with (S′) and (S), and with (C) whenever `X̄` is proper over `k̄` |
| `PointwisePurityTransportStatement` | `IsPointwisePure` ⇒ `IsPunctuallyPureOfWeight` |
| `PureEigenvalueWeilNumberStatement` | purity at every `ι : ℚ̄_ℓ →+* ℂ` ⇒ Weil numbers |
| `GeometricFibreIndependenceStatement` | independence of the square `(Ω, pr, s)` |

## Joint 1: the two Frobenius

**Library side.** For a pullback square `(pr, s)` of `X₀` over `Ω`, `j > 0`, and the lift
`Fj : X ⟶ X` with `Fj ≫ pr = pr ≫ Φ₀ʲ` and `Fj ≫ s = s` (unique, the square being cartesian),
`frobeniusCoefficient f₀ pr Fj j hFj : pr^* ⋙ Fj^* ⟶ pr^*`
(`Langlands/Geometry/EtaleFrobeniusCorrespondenceLefschetz.lean`) is the composite of the
base-change isomorphism of the square `Fj ≫ pr = pr ≫ Φ₀ʲ` (`inverseImageSquare`) with the
canonical isomorphism `(Φ₀ʲ)^* ≅ 𝟭` on étale sheaves of `X₀` (`Φ₀ʲ = F^{(q^j)}_{X₀}`,
`EtaleAbsoluteFrobenius.inverseImageFrobeniusIso`). This is Deligne's Frobenius correspondence
(SGA 4½, Rapport, 1.2, printed pp. 77–78) for `F_{(q^j)} = F_{(q)}ʲ` (1.5, p. 79), which acts on
cohomology as the geometric Frobenius `φ⁻¹` (1.8.1, p. 80). The Markdown of
`EtaleSmoothProperPurity` records the same reading on stalks: at a point fixed by `Fj`,
`localOperator` for the identity correspondence is the geometric Frobenius of the
`k_j`-rational point.

**Package side.** A Weil sheaf on `X₀` is an `ℓ`-adic sheaf on `X̄_proét` with
`Fr^* F ≅ F`, the pullback along `Fr` being realized as pushforward along `Fr⁻¹`
(`WeilSheaf.frobeniusPullback`, `WeilSheaf/Category.lean`). For an `ℓ`-adic sheaf `H` on `X₀`
the Weil structure of `p^* H` is the descent datum `Fr^* p^* H ≅ (Fr ≫ p)^* H = p^* H`
(`ProEtaleWeilSheaf.geometricFiberPullbackFrobeniusIso`, `WeilSheaf/GeometricFiberPullback.lean`).
Its iterates are `WeilSheaf.frobeniusPowIso F m : (Frᵐ)^* F ≅ F`, defined by the ordered composite
`(Frᵐ⁺¹)^* ≅ Fr^* (Frᵐ)^* → Fr^* F → F`.

**The join.** On the package's fibre, the lift `Fj` is `Φʲ`: both satisfy the two equations
that characterize a morphism into the pullback `X̄` (`geometricFiberFrobenius_comp_geometricFiberProj`,
`geometricFiberFrobenius_comp_geometricFiberToAlgebraicClosure`). The package factors the absolute
Frobenius as `F^{(q^j)}_{X̄} = Φʲ ≫ (Frʲ)⁻¹` (`Scheme.Hom.iterateFrobenius_geometricFiber_mul_eq`),
hence

`Fj = Φʲ = F^{(q^j)}_{X̄} ≫ Frʲ`.

The absolute Frobenius induces the identity on the pro-étale topos: the package gives
`F^{(q^j)*} ≅ 𝟭` on `ℚ̲̄_ℓ`-modules (`ProEtale.CondensedRing.upperStarIterateFrobeniusIso`). So
`Fj^* ≅ (F^{(q^j)} ≫ Frʲ)^* ≅ (Frʲ)^* ⋙ F^{(q^j)*} ≅ (Frʲ)^*`: the pullback along `Fj` is the
pullback along the **positive** power `Frʲ`, not along `Fr⁻ʲ`. This is the canonical isomorphism
`(id × F)^* ≅ F^*` of Weil II, 1.1.14 (printed p. 153), between pullback along the geometric
Frobenius of `Gal(k̄/k)` acting on `X̄` and pullback along the Frobenius endomorphism deduced from
that of `X₀`; there it turns a Weil sheaf, a sheaf on `X̄` with `Fr^* F ≅ F`, into a sheaf with a
Frobenius correspondence `Φ^* F ≅ F`, and the two descriptions of Weil sheaves are equivalent. The
bridge records it as `fibreFrobeniusPullbackIso` (`upperStarCongr`, `upperStarComp`,
`upperStarIterateFrobeniusIso`); for `j = 1` and `Fj = Φ` it is the package's
`ProEtale.CondensedRing.upperStarGeometricFiberFrobeniusIso` (`WeilSheaf/CondensedModelWeil.lean`).
For a sheaf `H` on `X₀` the Library-style structure of `p^* H`, built like `frobeniusCoefficient`
from `Φ₀` and the trivialization on `X₀`, agrees under `Φ^* ≅ Fr^*` with the package's descent
datum of `p^* H` by `ProEtale.CondensedRing.geometricFiberProjUpperStarModelFrobeniusIso_eq`
(`WeilSheaf/CondensedModelWeilCoherence.lean`, the case `j = 1`). The bridge does not use this
comparison (joint 3 explains why the Weil sheaf of the bridge is not taken of the form `p^* H`).

*Composition in `j`.* On the Library side `Φ₀ʲ⁺ʲ' = Φ₀ʲ ≫ Φ₀ʲ'` and the trivializations compose
(`Scheme.iterateFrobenius_add`); on the package side `frobeniusPowIso` is defined by composition.
The coherence (W) below is stated for every `j`; a proof may establish `j = 1` and use these two
compatibilities.

*Points.* If `y : Spec k̄ ⟶ X̄` is fixed by `Fj` then `y ≫ Frʲ = σʲ ≫ y`: the absolute Frobenius
commutes with `y`, and on `Spec k̄` it is `σ⁻ʲ` (`specGeometricFrobenius_inv_eq_iterateFrobenius`).
This is the hypothesis of the package's stalk `WeilSheaf.stalkAt F y j` (`WeilSheaf/Stalk.lean`),
whose Frobenius is `F_y ≅ F_{σʲ ≫ y} = F_{y ≫ Frʲ} ≅ F_y`, the reparametrization by `σʲ` followed
by `φ_j`. Under `Fj^* ≅ (Frʲ)^*` the Library's local operator `F_y ≅ (Fj^* F)_y ⟶ F_y` becomes
this composite: the canonical trivialization of `F^{(q^j)*}` at `y` is the reparametrization by
`F^{(q^j)}_{Spec k̄} = σ⁻ʲ`.

*Check on the Tate object.* Take `𝒪 = ℤ_ℓ` and `L_n = μ_{ℓ^{n+1}}` on `X₀`, and a point `y`
fixed by `Fj`. On the Library side the local operator is the geometric Frobenius `γʲ` of `k_j`
acting on `μ_{ℓ^{n+1}}(k̄)`, `ζ ↦ γʲ(ζ) = ζ^{q^{-j}}`; on `ℚ_ℓ ⊗ lim_n μ_{ℓ^{n+1}}(k̄)` it is
multiplication by `q⁻ʲ`, a Weil number of weight `−2` for `qʲ`. On the package side
`ℚ̄_ℓ(1)` is the constant Weil twist by `χ_ℓ(σ)` (`WeilSheaf/TateTwist.lean`: the Weil structure
of the roots of unity pulled back along `Fr = 𝟙 × σ` is the action of `σ`), and
`WeilSheaf.cyclotomicUnit_eq` gives `χ_ℓ(σ) = q⁻¹`; the stalk Frobenius of `stalkAt y j` is
`χ_ℓ(σ)ʲ = q⁻ʲ`, of weight `−2` (compare `two_mul_logb_norm_cyclotomicUnit_pow_eq`,
`ZetaFunction/LissePurity.lean`). The two operators agree, as the identification
`Fj^* ≅ (Frʲ)^*` predicts; with `(Fr⁻ʲ)^*` the package side would give `qʲ`, of weight `+2`. The
two conventions are therefore the same (both geometric) and no correction is needed.

*Size.* The identification is a definition (`fibreFrobeniusPullbackIso`). The equation
`Fj = F^{(q^j)} ≫ Frʲ` for the lift is a new lemma of about 30 lines (uniqueness into the pullback
and `iterateFrobenius_geometricFiber_mul_eq`).

## Joint 2: the geometric fibre

The Library's purity statements quantify over every algebraic closure `Ω` of `k` and every
pullback square `(pr, s)`; the comparison of `LambdaAdicComparisonStatement` is stated over any
such `Ω` with `SeparatedFiniteType Ω` objects; the package works with `AlgebraicClosure k` and
`f₀.geometricFiber`. The bridge works on the package's fibre (`geometricFibre k X₀`, with
`ComparisonData` over `Ω = AlgebraicClosure k`) and transfers by
`GeometricFibreIndependenceStatement`: for two squares `(Ω, pr, s)` and `(Ω', pr', s')`, for every
`i` the operators `frobeniusOperator i φ` and `frobeniusOperator i φ'` on `K ⊗ lim_n Hⁱ` are
conjugate by a `K`-linear isomorphism, and the two `localOperator`s are conjugate at
corresponding fixed points: for every isomorphism `e : Spec Ω' ≅ Spec Ω` over `Spec k` and every
isomorphism `g : X' ≅ X` of the squares (`g ≫ pr = pr'`, `g ≫ s = s' ≫ e`), at every `y'` fixed
by `Fj'` and `y` fixed by `Fj` with `y' ≫ g = e ≫ y`. Conjugacy gives equal eigenvalues, and equal
characteristic polynomials where the spaces are finite-dimensional, so the Library's statements
for the package's square give them for every square: pointwise purity passes from an arbitrary
square to the package's (a chosen `e` and `g` match each fixed point `y'` of the package's square
with the fixed point `e⁻¹ ≫ y' ≫ g` of the other), and cohomological purity back.

*Proof route (new).* A `k`-isomorphism `Ω ≅ Ω'` (`IsAlgClosure.equiv`) induces an isomorphism
`g : X' ≅ X` with `g ≫ pr = pr'`, intertwining `Fj'` and `Fj` by uniqueness; transport the
system by `inverseImageSquare`/`inverseImageComp`, the cohomology by `cohomologyPullback` along
`g`, and fixed points by composition with `g` and the reparametrization of `Spec Ω`
(`EtaleFrobeniusCorrespondenceLefschetz.fixedPointsEquivOfIso`). The package's
analogue on its own side is `WeilSheaf.cohomologyLinearEquivOfGeometricFiberIso`
(`WeilSheaf/CohomologyGeometricEquivalence.lean`, constant coefficients); it is not used. Size:
400–800 lines.

## Joint 3: the Weil sheaf of the system and the lattice

**The Weil structure that `D` gives.** By Weil II, 1.1.14 (p. 153), a Weil sheaf on `X₀` is the
same as a sheaf `F` on `X̄` with an isomorphism `Φ^* F ≅ F`; for the pullback of a sheaf on `X₀`
this is its Frobenius correspondence. The Library's `frobeniusCoefficient` is that correspondence
for `S`, at every level: `fibreFrobeniusCoefficient … j Fj hFj : Fj^* S ⟶ S`. Its image under
`D` is the morphism of realizations

`ψ_j = D.realization.pullbackCoefficient Fj (fibreFrobeniusCoefficient … j Fj hFj)
     = (D.realization.pullbackIso Fj).hom.app S ≫ (D.realization.realize X̄).map (…) :
     L Fj^* R ⟶ R`,  `R = (D.realization.realize X̄).obj S`,

an isomorphism (both factors are). This is the left side of the coherence (W) below. Its first
factor is the field `pullbackIso` of the arbitrary input `D`.

**Why the Weil sheaf is not taken of the form `p^* H`.** The comparison data `D` live over `Ω`:
`RealizationData.pullbackIso` is given for morphisms of schemes over `Ω`, and the projection
`p : X̄ ⟶ X₀` is not one, so `D` says nothing about a pullback from `X₀` directly. One could take a
lisse model `H` on `X₀`, for instance `E⁻¹` of the rationalized integral limit of `L` on `X₀`, and
`F = WeilSheaf.geometricFiberPullback hH` with its canonical descent datum. The coherence would
then compare `ψ_j` with the canonical structure `ψ⁰_j` that the lattice construction gives at
`Fj` (the base change of the integral limit along `Fj ≫ p = p ≫ Φ₀ʲ` and the trivialization of
`Φ₀ʲ` on `X₀`), and for an arbitrary `D` it would require the following comparison:

**(R)** there is an automorphism `g` of `R` with `ψ_j = (L Fj^*)(g) ≫ ψ⁰_j ≫ g⁻¹` for all
`j > 0`.

The fields of `D` constrain `pullbackIso` through `pullbackId`, `pullbackComp`, `stalkPullback`
and the cohomological squares. `stalkPullback` for `Fj` and a geometric point `x` of `X̄` expresses
the stalk at `x` of `(D.realization.pullbackIso Fj).hom.app S` through `D.stalkIso X̄ x`,
`D.stalkIso X̄ (x ≫ Fj)` and the Library's `etaleStalkComp`. Write
`δ_x = (D.stalkIso X̄ x) ∘ κ_x⁻¹` for the discrepancy from a canonical stalk comparison `κ_x`. Each
`δ_x` is natural in `S` only: an automorphism of the fibre functor at `x` on lisse systems, for
instance the action of an element of `π₁(X̄, x)`, which need not be central. Regard `δ_x` as an
automorphism of the stalk `R_x`, identify the stalk of `L Fj^* R` at `x` with `R_{x ≫ Fj}`, and
write `u_{j,x} : R_{x ≫ Fj} ⟶ R_x` for the stalk of `ψ⁰_j` at `x`. The stalk squares of `ψ_j`
(`stalkPullback`) and of `ψ⁰_j` give

`ψ_{j,x} = δ_x ∘ u_{j,x} ∘ δ_{x ≫ Fj}⁻¹`,

while (R) at the stalk at `x` reads `ψ_{j,x} = g_x⁻¹ ∘ u_{j,x} ∘ g_{x ≫ Fj}`. The stalk functors
at the geometric points are jointly faithful on lisse objects in degree zero, so (R) holds with
`g` as soon as the two agree at every `x` and every `j > 0`. Hence a **sufficient** condition for
(R) is that the `δ_x` be the stalks `h_x` of one automorphism `h` of `R`: then `g = h⁻¹`
satisfies (R). This condition is not necessary. Multiplying each `D.stalkIso X x` by a nonzero
scalar that depends only on the composite `x ≫ X.base.hom` gives comparison data with the same
`pullbackIso`, since every arrow of `stalkPullback` is over `Ω` and both sides are rescaled
alike. So `ψ_j`, and whether (R) holds, do not change, while each `δ_x` is multiplied by its
scalar. On the rank-one constant system on `Spec Ω` an automorphism of `R` is a scalar with the
same stalk at every geometric point; if the `δ_x` are the stalks of an automorphism, rescaling
two points with different composites by different scalars gives `δ_x` that are not, and (R) is
unchanged. In general a witness `g` of (R) makes the family `η_x = g_x ∘ δ_x` commute with the
canonical maps, `η_x ∘ u_{j,x} = u_{j,x} ∘ η_{x ≫ Fj}`; (R) does not determine the `δ_x`
themselves. This note finds no derivation of (R) from the fields of `D`, and no argument that it
holds for every `D`. What the fields do give is local: at every point fixed by `Fj` the stalk
of `ψ_j` is conjugate to that of `ψ⁰_j` (both are the local operator, by `stalkPullback`). Passing
from this agreement at all closed points to (R) is a global argument of the kind of Chebotarev's
density theorem, which by itself compares only semisimplifications. With `p^* H`,
`LambdaAdicWeilSheafStatement` for every `D` would rest on (R).

**The design.** The bridge takes the Weil structure of `F` from `D` itself: `F` is the Weil sheaf,
in the sense of Weil II, 1.1.14, of the realized Frobenius correspondence `(R, ψ₁)`, carried to the
package's form `Fr^* F ≅ F` by joint 1. Then the coherence (W) is the definition of the Weil
structure for `j = 1`, and for `j > 1` the compatibility of `ψ` with composition, which `D`
provides through `pullbackComp`; it holds for every `D`. The lisse model on `X₀` is not part of the
data. By Weil II, 1.1.11 and 1.1.14, a `ℚ̄_ℓ`-Weil sheaf need not come from a sheaf on `X₀` (the
example there: `ℚ̄_ℓ` with `F^*` the multiplication by a non-unit); whether `F` comes from one is
information of the kind (R), and the deduction of purity does not need it: the package theorem
applies to every lisse Weil sheaf, the transport of purity uses (S) and the return uses (C). So the
data hold the Weil sheaf itself, not a model `H` with `F = WeilSheaf.geometricFiberPullback hH`.

**Results of the package stated for pullbacks, and what a Weil sheaf on `X̄` needs instead.**
The package states some results only for the pullback of a sheaf on `X₀` with its canonical
structure. For the Weil sheaf of the bridge they are replaced as follows.

- Lisseness: `WeilSheaf.isLisse_geometricFiberPullback` (`WeilSheaf/GeometricFiberPullback.lean`)
  concerns `WeilSheaf.geometricFiberPullback`; the bridge proves the lisseness of `F` on `X̄`
  directly, by `ProEtale.IsAdicLisseSheaf.of_lattice` (step 1 of the existence below).
- Cohomology: the comparisons of compactly supported cohomology with the condensed model and with
  the geometric fibre (`WeilComplex.toCondensedHomologySheafDerivedLowerShriekIso`,
  `ProEtale.CondensedRing.boundedConstructibleLowerShriekGeometricFiberWeilIso`,
  `ProEtale.CondensedRing.weilCompactSupportCohomologyGeometricFiberWeilIso`) are stated for
  pullbacks; the bridge uses instead the comparison (C̃) of joint 5, the one new proof that a Weil
  sheaf given on `X̄` requires, whose quoted ingredients the package states for every sheaf or
  every Weil complex (the table there).
- Stalks and purity: `WeilSheaf.stalkAt`, `WeilSheaf.stalk`, `WeilSheaf.IsPunctuallyPureOfWeight`
  and the lemmas of joint 4, and the package theorem `isPureOfWeightOver_cohomology_of_isLisse`,
  are stated for every Weil sheaf, and nothing replaces them.

**(W) `WeilSheafData X₀ D L`** has the fields

- `weilSheaf : WeilSheaf k ℓ X₀` and `isLisse : weilSheaf.IsLisse`;
- `constructible`: the condensed carrier `E(F.carrier)` is a constructible `ℚ̲̄_ℓ`-module
  (`ProEtale.IsConstructibleModuleObject`), so that `derivedCarrier F` (the carrier in degree
  zero) is an object of `Realized ℓ X̄` (`boundedConstructible_singleFunctor_obj`);
- `iso : (D.realization.realize X̄).obj S ≅ derivedCarrier F constructible` in `Realized ℓ X̄`;
- `frobenius`: for every `j > 0` and every `Fj : X̄ ⟶ X̄` over `k̄` with
  `Fj ≫ p = p ≫ Φ₀ʲ` and `Fj = F^{(q^j)} ≫ Frʲ`,

  `D.realization.pullbackCoefficient Fj (fibreFrobeniusCoefficient …) =
   (ordinaryPullback ℓ Fj).map iso.hom ≫ (derivedFrobeniusIso F _ j Fj _).hom ≫ iso.inv`.

  Here `derivedFrobeniusIso` is `L Fj^*(E(F)[0]) ≅ (Fj^* E(F))[0]`
  (`ProEtale.CondensedRing.boundedConstructibleUpperStarSingleFunctorIso`,
  `TraceFormula/ConstructibleGeneration.lean`), then `Fj^* ≅ (Frʲ)^*` (joint 1), then
  `(Frʲ)^* ≅ (Fr⁻ʲ)_*` (`ProEtale.CondensedRing.upperStarIsoLowerStarInv`), the pushforward
  compatibility of the two models (`ProEtale.adicLowerStarCompCondensedModIso`) and
  `E(WeilSheaf.frobeniusPowIso F j)`. The two hypotheses on `Fj` hold for exactly one morphism
  (joint 1), so the field is not vacuous: it constrains the unique lift.

**Existence: the construction for a given `D`.** Everything happens on `X̄`, where `D` lives; the
projection `p` enters only through `S = L ⋙ p^*` and the Library's `frobeniusCoefficient`.

1. *The lattice and degree zero.* `R` is `L(− ⊗ ℚ̲̄_ℓ)` applied to the integral limit
   `M = integralLimit P X̄ S = lim_n ν^* S_n ⊗ 𝒪_E` in degree zero (`ambientRealization`), a module
   over `integralRing P X̄`, the condensed `𝒪_E` of `E = P.stage`. Bhatt–Scholze, Lemma 6.8.2 and
   Proposition 6.8.4(1) (printed pp. 58–59 of arXiv:1309.1198v2) give the context: the sheaf of
   `𝒪_E` on `X̄_proét` is `lim_n 𝒪_E/ϖⁿ` and the field `E` is obtained by inverting `ℓ`
   (6.8.2), and a lisse `𝒪_E`-sheaf is the same as a compatible system of lisse
   `𝒪_E/ϖⁿ`-sheaves, through `M ↦ (M/ϖⁿM)_n` (6.8.4(1)). In the package the local computation is
   `ProEtale.exists_isLimit_upperStar_comparisonUpperStar_powQuotientTower`
   (`SixFunctors/ProEtale/Adic/LocallyFreeTowerLimit.lean`). Its hypotheses are a tower of étale
   sheaves of `Λ`-modules over a local ring `Λ` of universe `u + 1` (here `ULift 𝒪_E`, the system
   transported along `P.integerEquiv`), epimorphic transitions, and étale-local triviality
   `Lₙ ≅ (Λ ⧸ I^{n+1})^r` with one rank `r` at all levels; `IsLisseReductionSystem` gives these
   after the coefficient change, on each piece where the rank is constant. Its conclusion is
   **additive**: on a w-contractible `W ≅ Spec A` in `X̄_proét`, the tower of *abelian* sheaves
   underlying `W^* ν^* Sₙ` has limit `C(−, lim_n Qₙ)` for additive identifications
   `(Λ ⧸ I^{n+1})^r ≃+ Qₙ`. The module structure is a separate step: the sections of the
   condensed `𝒪_E` must act on this limit through the identification, which is the semilinearity
   hypothesis `hψι` of `ProEtale.IsAdicLisseSheaf.of_lattice`
   (`SixFunctors/ProEtale/Adic/LisseLattice.lean`); that theorem, for a weakly étale surjective
   quasi-compact cover, a principal ideal domain `𝒪_E ⊆ E` with `E` finite over `ℚ_ℓ`, a finitely
   generated `𝒪_E`-module `𝒪_E^r` and maps `ψ_U : C(U, 𝒪_E^r) →+ (p'^* F)(U)` that are natural
   (`hψ`), semilinear (`hψι`), send bases to `ℚ̄_ℓ`-independent sections (`hinj`) and generate
   locally (`hgen`), concludes that `F` is lisse. The four hypotheses are new proofs for
   `F₀ = E⁻¹(ℚ̲̄_ℓ ⊗ M)`. Since `M` is locally free over the condensed `𝒪_E`, it is flat, the
   derived extension of scalars of `M[0]` is `(ℚ̲̄_ℓ ⊗ M)[0]`, and `R ≅ (E(F₀))[0]`. The
   constructibility of `E(F₀)` follows from `D.bounded` through this isomorphism (or from
   lisseness).
   Two further results of the package concern lattices and are **not** used here; they compute
   higher direct images along smooth proper morphisms, which the bridge takes from
   `D.cohomologyIso` instead. `ProEtale.homologyRightDerivedLowerStarLimitIso`
   (`SixFunctors/ProEtale/Adic/SmoothProperLatticeLimit.lean`) holds for a general commutative
   coefficient ring `Λ` of universe `u + 1` and ideals `I n` with finite quotients of exponent
   invertible on the base, for towers whose levels are finite locally constant
   `Λ ⧸ I n`-sheaves, and identifies `Rʲf_*^{proét}(lim ν^* Gₙ)` with `lim ν^* Rʲf_*^{ét} Gₙ`;
   its companion `exists_iso_limit_comparisonPadicIntModTower_isAdicLisseSheaf` specializes to
   `Λ = ULift ℤ_ℓ` with an `AdicTowerStructure` and gives the lattice `lim Mₙ` and the lisseness of
   its rationalization.
2. *The Weil structure.* `F.carrier = F₀` with the isomorphism `Fr^* F₀ ≅ F₀` of the package
   (`WeilSheaf.frobeniusPullback`, pushforward along `Fr⁻¹`) defined as the composite
   `(Fr⁻¹)_*ᵃ F₀ ≅ E⁻¹ (Fr⁻¹)_* E F₀` (`ProEtale.adicLowerStarCompCondensedModIso`)
   `≅ E⁻¹ Fr^* E F₀` (`ProEtale.CondensedRing.upperStarIsoLowerStarInv`)
   `≅ E⁻¹ Φ^* E F₀` (`fibreFrobeniusPullbackIso` for `j = 1`, inverted)
   `→ E⁻¹ E F₀ ≅ F₀`, the middle arrow being `ψ₁` read in degree zero through `iso` and
   `singlePullbackIso` (the single functor is fully faithful). `isLisse` is the lisseness of `F₀`
   from step 1. New definitions: 200–400 lines.
3. *The coherence.* For `j = 1` the field `frobenius` unfolds to the definition of step 2: this is
   the step at which the left side of (W) is identified with the Weil structure. For `j + 1`:
   the lift is `F_{j+1} = Φ ≫ Fj` (both satisfy the equations of the lift, which is unique);
   `D.realization.pullbackComp` writes `(pullbackIso (Φ ≫ Fj)).hom.app S` through
   `boundedConstructibleUpperStarComp`, `Φ^*` of `(pullbackIso Fj).hom.app S` and
   `(pullbackIso Φ).hom.app (Fj^* S)`; on the Library side the Frobenius correspondence for
   `j + 1` is the pasting of those for `1` and `j` (`inverseImageComp`, the pasting of
   `inverseImageSquare`, and `Scheme.iterateFrobenius_add` for the trivializations, a new lemma);
   on the package side `WeilSheaf.frobeniusPowIso F (j + 1)` is by definition the composite of
   `Fr^*` of `frobeniusPowIso F j` with the structure; and `fibreFrobeniusPullbackIso` for `j + 1`
   is the composite of those for `1` and `j` (a new coherence of `upperStarComp` with
   `upperStarIterateFrobeniusIso`). Induction on `j` gives (W). New: 600–1200 lines.

Sizes: step 1, 1000–2000 lines (the largest part); steps 2 and 3 as given. Quoted: the tower
limit, `of_lattice`, the package isomorphisms of step 2; new: the hypotheses of `of_lattice`, the
flatness argument, the definitions and the coherence.

## Joint 4: stalks, degree and power

`IsPointwisePure` quantifies over `j > 0`, the lift `Fj` and the points `y` with `y ≫ s = 𝟙` and
`y = y ≫ Fj` (`fixedPoints s (𝟙 X) (𝟙 X) Fj`), with weights for `qʲ`. The package's punctual
purity (`WeilSheaf.IsPunctuallyPureOfWeight`, `WeilSheaf/Stalk.lean`) uses, at a closed point
`x` of degree `d = [κ(x) : k]`, `F.stalk x = F.stalkAt s_x d _` at the chosen point
`s_x = Scheme.Hom.geometricFiberPointOfFinitePoint x`, with weights for the residue cardinality
`Scheme.Hom.residueCard x = q^d`.

Both stalk statements carry the same operator. For `j > 0`, the lift `Fj` and
`y : fixedPoints a (𝟙 X̄) (𝟙 X̄) Fj`, let `T_y` be the endomorphism of
`(proEtaleStalk ℓ y 0).obj (derivedCarrier F _)` given by

`T_y = c.inv ≫ (extendedLambdaModules P).map (localOperator φ 𝟙 y _) ≫ c.hom`,

where `c` is composed of `stalkDiagramIso` (the diagram of `localOperator` uses `S ⋙ 𝟙^*`, that
of `etaleStalk` uses `S`; they differ by `inverseImageId`), `D.stalkIso X̄ y` and
`(proEtaleStalk ℓ y 0).mapIso iso`: the scalar extension of the local operator, carried by
`D.stalkIso` and (W).

**(S′) `WeilSheafData.StalkFrobenius`**, at the geometric point `y` itself: for
`hy : y ≫ Frʲ = σʲ ≫ y` (true for every such `y`, joint 1) there is a linear isomorphism `e` from
the derived stalk to `(F.stalkAt y j hy).carrier` with `e ∘ T_y = Frob(F.stalkAt y j hy) ∘ e`.

**(S) `WeilSheafData.ClosedPointStalkFrobenius`**, at the package's stalk of a closed point and
the form that the transport of purity uses: for every closed point
`x : X₀.finitePoints` with `(y ≫ p)(closed point) = x`, of degree `d = f₀.degreeOver x`, there is a
linear isomorphism `e` from the derived stalk to `(F.stalk x).carrier` with
`e ∘ T_y = (F.stalk x).frobeniusEnd ^ (j / d) ∘ e`.

*Proof route of (S′).* The stalk at `y` of `ψ_j` is, by `D.stalkPullback` for `Fj` and `y`
(`y ≫ Fj = y`) and the naturality of `D.stalkIso X̄ y` in `S`, the local operator carried by
`D.stalkIso`; by (W) it is the stalk of `derivedFrobeniusIso`; the derived stalk of a module in
degree zero is the package's `WeilSheaf.stalkObj` (global sections of `y^* F`), and the stalk of
the iterated Weil structure, after the reparametrization of joint 1, is the Frobenius of
`F.stalkAt y j hy` (`WeilSheaf.stalkObjFrobeniusPowIso`, `WeilSheaf.stalkObjSpecFrobeniusPowIso`,
`WeilSheaf/Stalk.lean`). New; 500–1000 lines.

*Proof route of (S) from (S′), at the level of operators.* Let `s_x =
f₀.geometricFiberPointOfFinitePoint x`, so that `F.stalk x = F.stalkAt s_x d h_d` with `h_d` the
package's `geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow`
(`WeilSheaf/Stalk.lean`, `AlgebraicGeometry/GeometricFrobenius/Points.lean`).

1. `d ∣ j`: `y ≫ p` factors through `Spec k_j`, `k_j ⊆ k̄` the fixed field of `σʲ`, because `y` is
   fixed by `Fj = F^{(q^j)} ≫ Frʲ`; then `Scheme.Hom.degreeOver_dvd_of_fieldPoints` applies.
   New, about 100–200 lines. Write `j = (j / d) · d`.
2. `s_x ≫ Fr^{(j/d)·d} = σ^{(j/d)·d} ≫ s_x` by `WeilSheaf.comp_geometricGaloisFrobenius_pow_mul`
   (`WeilSheaf/StalkCharpoly.lean`) applied to `h_d` and `k = j / d`; rewriting the exponent along
   `j = (j / d) · d` gives `h'` at exponent `j`.
3. `WeilSheaf.nonempty_equiv_stalkAt y s_x hss' hx' j hy h'` (`WeilSheaf/StalkCharpoly.lean`)
   gives a `FrobeniusModule.Equiv` `u : F.stalkAt y j hy ≃ F.stalkAt s_x j h'`, a linear
   equivalence with `u ∘ Frob(F.stalkAt y j hy) = Frob(F.stalkAt s_x j h') ∘ u`. Here `hss'` says
   that `y` and `s_x` lie over the same point: the hypothesis on `x` and
   `geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base`; `hx'` is the membership of
   that point in `X₀.finitePoints`.
4. The carrier of `F.stalkAt s m hs` is `(WeilCoefficients.toModuleCat ℓ).obj (F.stalkObj s)` and
   does not depend on `m`, so along `j = (j / d) · d` the identity map carries
   `Frob(F.stalkAt s_x j h')` to `Frob(F.stalkAt s_x ((j / d) · d) _)`, and
   `WeilSheaf.frobeniusEnd_stalkAt_mul` (`WeilSheaf/StalkCharpoly.lean`, with `m = d`,
   `k = j / d`) gives `(F.stalkAt s_x ((j / d) · d) _).frobeniusEnd = (F.stalk x).frobeniusEnd ^ (j / d)`.
5. `e = u ∘ e′`, with `e′` from (S′), satisfies
   `e ∘ T_y = u ∘ Frob(F.stalkAt y j hy) ∘ e′ = (F.stalk x).frobeniusEnd ^ (j / d) ∘ e`.

The characteristic-polynomial form `WeilSheaf.charpoly_frobeniusEnd_stalkAt_of_dvd` of the same
file is not needed. Size of the passage: 200–300 lines; quoted: steps 2–4.

**`PointwisePurityTransportStatement`**: for data `W` satisfying (S), if `L` is
`IsPointwisePure (X₀ ↘ Spec k) p a L K w`, then `W.weilSheaf.IsPunctuallyPureOfWeight ι w` for every
`ι : ℚ̄_ℓ →+* ℂ`. Proof route: at `x` take `j = d`, the lift `Φᵈ` and `y = s_x`, which is a
section of `a` (`geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure`,
`WeilSheaf/BoundaryStrictHenselization.lean`) and is
fixed by `Φᵈ = F^{(q^d)} ≫ Frᵈ` because `s_x ≫ Frᵈ = σᵈ ≫ s_x` and the absolute Frobenius of
`Spec k̄` is `σ⁻ᵈ`. Then (S) with `j / d = 1` makes `(F.stalk x).frobeniusEnd` conjugate to
`T_{s_x}`. An eigenvalue `α` of it is a root of the characteristic polynomial over `K` of the local
operator (scalar extension along `P.embedding`), so `ι α` is an eigenvalue of that operator
extended along `ι' = ι ∘ P.embedding`, a Weil number of weight `w` for `q^d`, hence
`‖ι α‖ = (q^d)^{w/2}`. New: the eigenvalue algebra, 200–400 lines.

## Joint 5: hypotheses of the package theorem and the two cohomologies

`isPureOfWeightOver_cohomology_of_isLisse (d : ℕ) [IsProper (X ↘ Spec k₀)]
[SmoothOfRelativeDimension d (X ↘ Spec k₀)] (hF : F.IsLisse) (hw : F.IsPunctuallyPureOfWeight ι w)
(i : ℤ) : (F.cohomology i).IsPureOfWeightOver k₀ ι (w + i)` needs pure relative dimension; the
Library's statements assume `Smooth f₀` and `IsProper f₀` only. A smooth morphism has locally
constant relative dimension, so `X₀` is the disjoint union of finitely many open and closed
subschemes `X₀^{(d)}`, smooth of relative dimension `d`. A search of Mathlib and of the package at the pinned
commits for `SmoothOfRelativeDimension` finds no public statement of this decomposition (the
package has the private `exists_smoothOfRelativeDimension_of_connectedSpace` in
`AlgebraicGeometry/ProperSmoothCurvesPrimeAllChar.lean`). It is not a hypothesis of any statement
of the bridge: none of (W), (C), (S) uses smoothness. The proof of
`SmoothProperLisseSystemPurityStatement` needs it, with the additivity of `K ⊗ lim_n Hⁱ` and of
`frobeniusOperator` over the decomposition (`Fj` preserves each `X̄^{(d)}`). New; 300–600 lines.

**The two cohomologies.** `F.cohomology i` (`WeilSheaf/Cohomology.lean`) is
`Hⁱ(Spec k̄, Ra_* F)`: the derived direct image `WeilComplex.derivedLowerStar` of `F` in degree
zero along the structure morphism `a₀ : X₀ ⟶ Spec k`, in the adic model of `ProEtaleWeilSheaf`,
read at the geometric point, with the Frobenius of its Weil structure. The Library's
`proEtaleCohomology ℓ X̄ i` is the degree-`i` part (`pointGrade`) of
`boundedConstructibleLowerShriek ℓ (toPoint X̄)`, the compactly supported direct image of
condensed `ℚ̲̄_ℓ`-modules along `ā : X̄ ⟶ Spec k̄` for the compactification that Nagata's theorem
gives over `k̄`, without a Frobenius. The package compares its own two cohomologies of a Weil
complex on a proper `X₀`, compactly supported and ordinary, as Frobenius modules:
`WeilComplex.nonempty_equiv_compactlySupportedCohomology_cohomology` (`WeilSheaf/Finiteness.lean`)
is stated for every Weil complex, and `WeilSheaf.nonempty_equiv_compactlySupportedCohomology_cohomology`
(`WeilSheaf/TraceIsomorphism.lean`) for every Weil sheaf. It also compares `F.cohomology` with
the pro-étale cohomology of the underlying sheaf on `X̄`, for every Weil sheaf (see (C₀) below).
It has no comparison of `F.cohomology` with `boundedConstructibleLowerShriek ℓ (toPoint X̄)` for a
Weil sheaf given on `X̄`, nor of its Frobenius with the pullback map of the Library. That
comparison is the one new proof of (C):

**(C̃) The cohomology comparison for a Weil sheaf on `X̄`.** Let `X₀` be proper and `F` a Weil
sheaf on `X₀` whose condensed carrier `E(F.carrier)` is constructible. For every `i : ℤ` there is a
linear isomorphism `e` from degree `i` (`pointGrade`) of
`boundedConstructibleLowerShriek ℓ (toPoint X̄)` applied to `derivedCarrier F _` onto
`(F.cohomology i).carrier` under which, for every `j > 0` and lift `Fj`, degree `i` of the
pullback map `proEtalePullback ℓ Fj` followed by `Rā_!` of `derivedFrobeniusIso F _ j Fj _` (the
`j`-th iterate of the Weil structure, transported as in (W)) is `(F.cohomology i).frobeniusEnd ^ j`.
It is stated for every Weil sheaf with constructible carrier, a pullback from `X₀` or not. One new
proof, 750–1600 lines, in three steps and an assembly. Step (C₀) mostly quotes the package. The
new content is the `ℚ̄_ℓ`-linear comparison of `pointGrade` with the adic point sections (C₁), and
the identification of the adic Frobenius with the condensed pullback map and the chosen iterated
Weil structure (C₂).

- **(C₀) The carrier and its Frobenius, quoted for every Weil sheaf.** The Frobenius of
  `F.cohomology i` is defined in the same way for every Weil sheaf (`WeilSheaf.cohomology`,
  `WeilComplex.cohomologyFrobeniusModule`, `WeilSheaf.globalSections`): global sections over
  `Spec k̄` of `𝓗ⁱ(R(a₀)_* F)`, with the transport along `Fr⁻¹` followed by the Weil structure.
  For the constant sheaf, `WeilSheaf.cohomology_adicConstant_frobenius` records this form by
  `rfl`. The package describes it in two ways, both stated for every Weil sheaf or Weil complex.

  *In natural degrees.* `WeilSheaf.cohomologyIsoRightDerivedGlobalSections`
  (`WeilSheaf/CohomologyProEtale.lean`) identifies, for every Weil sheaf `F` and `r : ℕ`, the
  carrier of `F.cohomology r` with `Rʳ Γ(X̄_proét, −)` (the classical right derived functor of
  `Sheaf.Γ`) of the underlying sheaf `F.underlyingSheaf`. `WeilSheaf.exists_linearEquiv_cohomology_resolution`
  (`WeilSheaf/CohomologyResolution.lean`) gives, for every Weil sheaf `F`, every injective
  resolution `I` of `F.obj` by pro-étale Weil sheaves and every `r : ℕ`, a linear isomorphism of
  `F.cohomology r` with `Hʳ Γ(X̄, I)` carrying the Frobenius to the map induced by
  `ProEtaleWeilSheaf.globalSectionsFrobeniusNatTrans`: the transport `Γ(X̄, M) ≅ Γ(X̄, (Fr⁻¹)_* M)`
  followed by `Γ` of the structure. These require `X₀` quasi-compact, quasi-separated and locally
  of finite type over `k`, and the standing hypotheses on `ℓ`.

  *Total derived.* `Endofunctor.IsoAlgebra.rightDerivedFunctorMapOfNatIsoCompForgetCompIso`
  (`CategoryTheory/DerivedCategory/RightDerivedFunctor/IsoAlgebraFrobenius.lean`) gives
  `Γ(Spec k̄, −) ∘ forget ∘ R(a₀)_* ≅ RΓ(X̄, −) ∘ forget` on the whole derived category of Weil
  sheaves. Its inputs are three. The first is the compatibility `ε` of the direct image along
  `ā` with the two Frobenius pullbacks (`ProEtale.adicLowerStarGeometricFiberMapCompFrobeniusIso`).
  The second is the invariance of global sections under pushforward,
  `γ : ā_* ⋙ Γ(Spec k̄, −) ≅ Γ(X̄, −)` (`ProEtale.adicLowerStarCompGlobalSectionsIso`). The third is
  the exactness of global sections at the geometric point, the instances `PreservesFiniteLimits`
  and `PreservesFiniteColimits` of `ProEtale.adicGlobalSections l (Spec k ↘ Spec k).geometricFiber`
  (`WeilSheaf/CohomologyGeometricEquivalence.lean`). It also needs the hypotheses of its statement:
  abelian categories with derived categories, exact additive Frobenius pullbacks, K-injective
  resolutions of Weil sheaves and of sheaves on `X̄`, and the instance
  `PreservesKInjectiveComplexes` of the forgetful functor (same file). Under this isomorphism,
  `Endofunctor.IsoAlgebra.mapDerivedCategoryNatIso_forgetCompIsoOfIso_hom_app_rightDerivedFunctor_obj`
  (same file as the comparison) carries the Frobenius, for every object `N` of the derived
  category of Weil sheaves, to the transport of `RΓ(X̄, −)` along `Fr⁻¹`
  (`Functor.rightDerivedFunctorIsoMapDerivedCategoryComp` of `adicLowerStarCompGlobalSectionsIso`)
  followed by `RΓ` of the derived structure isomorphism. Its hypothesis, the compatibility of the
  three global-sections isomorphisms with `ε`, is `ProEtale.adicLowerStarCompGlobalSectionsIso_inv_app_comm`
  (`SixFunctors/ProEtale/Adic/DerivedGlobalSectionsTransport.lean`), which holds for every sheaf. The package applies the two to the constant sheaf in
  `WeilSheaf.cohomologyCarrierIso` and `WeilSheaf.cohomologyCarrierIso_hom_frobenius`. Together they
  take about 70 lines on top of the generic lemmas, and the constant sheaf enters only as the
  object `N`.

  The bridge uses the total-derived form, because the Library's side
  (`boundedConstructibleLowerShriek`, `pointGrade`, `proEtalePullback`) consists of objects and
  maps of derived categories, and because it covers every `i : ℤ` at once. The natural-degree
  form describes the same carrier and operator through a resolution. Using it instead would
  require identifying `Rʳ Γ` with degree `r` of the total derived functor and treating negative
  degrees separately. New in (C₀): the instantiation at `N = F` in degree zero, that is, the
  analogues of `cohomologyCarrierIso` and `cohomologyCarrierIso_hom_frobenius` for `F`, with
  `RΓ` of the Weil structure of `F` in place of `adicLowerStarUnitIso`. 50–150 lines.
- **(C₁) Model, support and degree.** Quoted, for arbitrary complexes. Global sections over `X̄`
  factor through the exact point sections: `γ : ā_* ⋙ Γ(Spec k̄, −) ≅ Γ(X̄, −)`
  (`ProEtale.adicLowerStarCompGlobalSectionsIso`) and, `Γ(Spec k̄, −)` being exact (the instances
  of (C₀)), `Functor.rightDerivedFunctorCompMapDerivedCategoryIso`
  (`CategoryTheory/DerivedCategory/RightDerivedFunctor/MapDerivedCategory.lean`) give
  `RΓ(X̄, −) ≅ D(Γ(Spec k̄, −)) ∘ Rā_*` in the adic model. The derived pushforward along `ā` in
  the two models is compared by `ProEtale.adicRightDerivedLowerStarCompIso`
  (`SixFunctors/ProEtale/Adic/CondensedModelDerived.lean`), stated for every complex, with the
  derived equivalence `D(E)` at both ends of `ā`. For `ā` proper,
  `ProEtale.CondensedRing.boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl` identifies
  `boundedConstructibleLowerShriek ℓ (toPoint X̄)` with `Rā_*` on bounded constructible complexes,
  by independence of the compactification; `derivedCarrier F _` is one by the field
  `constructible`. *New: the degree on the point.* `pointGrade ℓ Ω i` is
  `gradedHom ℓ Ω (−i)`, the `ℚ̄_ℓ`-module `Hom(𝟙[−i], −)` in the derived category of condensed
  `ℚ̲̄_ℓ`-modules on the point (`TraceFormula/PointTrace.lean`), while (C₀) ends with `Hⁱ` of
  the adic point sections `Γ(Spec k̄, −)` applied termwise. What is needed is a natural
  `ℚ̄_ℓ`-linear isomorphism between `pointGrade ℓ Ω i ∘ D(E)` and `Hⁱ ∘ D(Γ(Spec k̄, −))` on
  bounded constructible complexes on the point, together with the identification of the
  package's geometric point `(Spec k ↘ Spec k).geometricFiber` with `Spec Ω`. The package gives
  the ingredients but not the statement. The unit of condensed modules on a separably closed
  point is projective (`ProEtale.CondensedRing.projective_tensorUnit_pointMod`), and its sections
  `ProEtale.CondensedRing.pointSections = Hom(𝟙, −)` are exact with `ℚ̄_ℓ`-scalars
  (`TraceFormula/PointFiberFunctor.lean`). So `Hom(𝟙[−i], K) ≅ Hⁱ(pointSections K)`, on the
  model of `homBijective_pointSections_unit`. The two section functors agree after forgetting
  scalars (`ProEtale.condensedModGlobalSectionsIso`, and
  `ProEtale.adicRightDerivedGlobalSectionsCompForgetIso` for derived global sections, both in
  `CondensedModelDerived.lean`); the `ℚ̄_ℓ`-linearity, which (C̃) needs because `e` must be
  linear, is part of the new comparison. 250–500 lines.
- **(C₂) The pullback map and the Frobenius.** Quoted on the condensed side: the Library's
  `proEtalePullback ℓ Fj` is the package's `ProEtale.CondensedRing.compactPullback ℓ Fj`, whose
  value `compactPullback_app` (`TraceFormula/CompactPullback.lean`) is the same composite (the
  unit of `L Fj^* ⊣ R Fj_*`, the inverse of `Rā_! ≅ Rā_*` along `Fj`, the composition
  isomorphism to the point), natural in the complex (`compactPullback_naturality`), for every
  bounded constructible complex and proper map. Its compatibility with `Rā_! ≅ Rā_*` along
  composites is `ProEtale.CondensedRing.boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp`
  (`SixFunctors/ProEtale/ModuleObject/BaseChangeTheorems/LowerShriek/Coherence.lean`). Quoted on
  the adic side: the composition law of the transports,
  `Functor.rightDerivedFunctorIsoMapDerivedCategoryComp_hom_app_comp`
  (`CategoryTheory/DerivedCategory/RightDerivedFunctor/MapDerivedComp.lean`, for every derived
  object), with its underived input `ProEtale.adicLowerStarCompGlobalSectionsIso_hom_app_comp`
  (`DerivedGlobalSectionsTransport.lean`); `WeilSheaf.frobeniusPowIso F (j + 1)` is by
  definition the composite of `Fr^*` of `frobeniusPowIso F j` with the structure. Steps:

  1. *Adic power law.* By induction on `j`, from (C₀) and the two composition laws,
     `(F.cohomology i).frobeniusEnd ^ j` is the transport of `RΓ(X̄, −)` along `Fr⁻ʲ` followed by
     `RΓ` of `frobeniusPowIso F j`. New but short, 50–150 lines.
  2. *Absolute Frobenius.* `Fj = F^{(qʲ)} ≫ Frʲ` (joint 1). The unit along `Fj`, composed with the
     trivialization `F^{(qʲ)*} ≅ 𝟭` (`ProEtale.CondensedRing.upperStarIterateFrobeniusIso`), is the
     unit along `Frʲ`, so that the absolute Frobenius acts as the identity on cohomology. In SGA
     4½, Rapport, 1.2 (printed pp. 77–78) the isomorphism `𝓕 ≅ F^*𝓕` comes from the cartesian
     square of the étale space of `𝓕` over its Frobenius; here it is a new lemma, the
     compatibility of `upperStarIterateFrobeniusIso` with the adjunction unit. 150–300 lines.
  3. *Adic and condensed Frobenius.* For the automorphism `Frʲ`, `compactPullback` followed by
     `Rā_!` of the identification `(Frʲ)^* ≅ (Fr⁻ʲ)_*` (`ProEtale.CondensedRing.upperStarIsoLowerStarInv`)
     and of `ProEtale.adicLowerStarCompCondensedModIso` is, under (C₁), the adic transport of
     `RΓ(X̄, −)` along `Fr⁻ʲ`. These are exactly the identifications that `derivedFrobeniusIso`
     uses (joint 3), so with step 2, `proEtalePullback ℓ Fj` followed by
     `Rā_!(derivedFrobeniusIso F _ j Fj _)` corresponds to the transport along `Fr⁻ʲ` followed by
     `RΓ(frobeniusPowIso F j)`, that is, by step 1, to `(F.cohomology i).frobeniusEnd ^ j`. New,
     150–300 lines.

  *The condensed power law.* The package also has a power law on the condensed side: for a
  condensed Weil object `K : WeilBoundedConstructible ℓ Φ` whose iterates `frobeniusIterate Φ m`
  are finite universal homeomorphisms, `ProEtale.CondensedRing.WeilBoundedConstructible.globalOperator_eq`
  writes the global operator of degree `m` as `compactPullback` along `frobeniusIterate Φ m`
  followed by `Rā_!` of the iterated structure `iterateStr m`, and
  `WeilBoundedConstructible.globalOperator_eq_pow` (with
  `globalOperator_eq_frobeniusCompactOperator`) gives `F_{c,m} = F_{c,1}^m`
  (`TraceFormula/CompactCohomology.lean`). Take `Φ = F₁`, the `Ω`-linear lift for `j = 1`, which is
  a base change of the absolute Frobenius of `X₀` and hence finite and a universal homeomorphism,
  with `frobeniusIterate F₁ j = Fj` by the uniqueness of the lift. For `K = (R, ψ₁)`, the operator
  of degree one is the Library's operator for `j = 1`. The power law is the counterpart of step 1 on the
  condensed side, and it could replace it: it would reduce step 3 to `j = 1`, at the cost of
  identifying `ψ_j` with `iterateStr j` of `(R, ψ₁)`. That identification is the composition
  coherence of step 3 of the existence construction (joint 3), whereas the field `frobenius` of
  (W) gives `ψ_j` for each `j` directly. The route takes step 1 on the adic side, where it is
  short. Either way the remaining work is steps 2 and 3: identifying the adic operator with the
  condensed pullback and with the chosen iterated Weil structure. 350–750 lines.
- **Assembly.** `e` is the composite of (C₀) and (C₁) in degree `i`; (C₂) gives the operator.
  100–200 lines.

**Scope of the package's comparisons.** Each comparison quoted above, and where the package
states it:

| Declaration | File | Stated in the package for | Step |
|---|---|---|---|
| `Endofunctor.IsoAlgebra.rightDerivedFunctorMapOfNatIsoCompForgetCompIso` | `CategoryTheory/DerivedCategory/RightDerivedFunctor/IsoAlgebraFrobenius.lean` | every complex of iso-algebras, hence every Weil complex, under its hypotheses: abelian categories with derived categories, exact additive endofunctors, K-injective resolutions of the iso-algebras and of the underlying category, the forgetful functor preserving K-injective complexes, and an exact additive target functor `Γ_D` | (C₀) |
| instance `PreservesKInjectiveComplexes` of `IsoAlgebra.forget (frobeniusPullback k l X)` | `WeilSheaf/CohomologyGeometricEquivalence.lean` | every Weil complex on every `X` over `k` | (C₀) |
| instances `PreservesFiniteLimits`, `PreservesFiniteColimits` of `ProEtale.adicGlobalSections l (Spec k ↘ Spec k).geometricFiber` | `WeilSheaf/CohomologyGeometricEquivalence.lean` | the global sections functor at the geometric point (exactness; no sheaf is singled out) | (C₀) |
| `ProEtale.adicLowerStarGeometricFiberMapCompFrobeniusIso` | `SixFunctors/ProEtale/Adic/GeometricFrobenius.lean` | every `ℓ`-adic sheaf (an isomorphism of functors, no Weil structure), hence the carrier of every Weil sheaf | (C₀) |
| `ProEtale.adicLowerStarCompGlobalSectionsIso` | `SixFunctors/ProEtale/Adic/DerivedGlobalSectionsTransport.lean` | every `ℓ`-adic sheaf (invariance of global sections under pushforward, not exactness) | (C₀), (C₂) |
| `Functor.rightDerivedFunctorIsoMapDerivedCategoryComp` | `CategoryTheory/DerivedCategory/RightDerivedFunctor/MapDerivedComp.lean` | every exact additive functor preserving K-injective complexes (here `(Fr⁻¹)_*`) followed by an additive functor | (C₀), (C₂) |
| `Endofunctor.IsoAlgebra.mapDerivedCategoryNatIso_forgetCompIsoOfIso_hom_app_rightDerivedFunctor_obj` | `CategoryTheory/DerivedCategory/RightDerivedFunctor/IsoAlgebraFrobenius.lean` | every object of the derived category of iso-algebras, hence every Weil complex, under the hypotheses of the comparison and the K-injective preservation of the endofunctor | (C₀) |
| `ProEtale.adicLowerStarCompGlobalSectionsIso_inv_app_comm` | `SixFunctors/ProEtale/Adic/DerivedGlobalSectionsTransport.lean` | every `ℓ`-adic sheaf and every commutative square of schemes | (C₀) |
| `WeilSheaf.cohomologyIsoRightDerivedGlobalSections` | `WeilSheaf/CohomologyProEtale.lean` | every Weil sheaf, in degrees `r : ℕ`, on `X₀` quasi-compact, quasi-separated and locally of finite type over `k` | (C₀), natural-degree form (not used in the route) |
| `WeilSheaf.exists_linearEquiv_cohomology_resolution` | `WeilSheaf/CohomologyResolution.lean` | every Weil sheaf and every injective resolution of it by pro-étale Weil sheaves, in degrees `r : ℕ`, same hypotheses | (C₀), natural-degree form (not used in the route) |
| `ProEtale.derivedGlobalSectionsUnitIso`, `ProEtale.derivedGlobalSectionsUnitIso_trans` | `SixFunctors/ProEtale/Adic/DerivedGlobalSectionsTransport.lean` | the constant sheaf `ℚ̄_ℓ` only; the first factor, used for `F`, is natural in every sheaf | (C₀), (C₂) |
| `WeilSheaf.cohomologyCarrierIso`, `WeilSheaf.cohomologyCarrierIso_hom_frobenius`, `WeilSheaf.cohomology_adicConstant_frobenius` | `WeilSheaf/CohomologyGeometricEquivalence.lean` | the constant Weil sheaf `ProEtaleWeilSheaf.adicConstant` only; instances of the two generic lemmas above, instantiated for `F` in (C₀) | (C₀) |
| `ProEtale.adicLowerStarCompCondensedModIso` | `SixFunctors/ProEtale/Adic/CondensedModelEquivalenceFunctoriality.lean` | every `ℓ`-adic sheaf | (C₁) |
| `ProEtale.adicRightDerivedLowerStarCompIso` | `SixFunctors/ProEtale/Adic/CondensedModelDerived.lean` | every complex of `ℓ`-adic sheaves and every morphism of schemes (built from `ProEtale.adicLowerStarCompCondensedModIso` by `Functor.rightDerivedFunctorCompMapDerivedCategoryIsoOfEquivalence`) | (C₁) |
| `Functor.rightDerivedFunctorCompMapDerivedCategoryIso` | `CategoryTheory/DerivedCategory/RightDerivedFunctor/MapDerivedCategory.lean` | every additive functor followed by an exact functor (here `ā_*` followed by the point sections) | (C₁) |
| instance `ProEtale.CondensedRing.projective_tensorUnit_pointMod`, `ProEtale.CondensedRing.pointSections` with its exactness instances, `homBijective_pointSections_unit` | `TraceFormula/PointFiberFunctor.lean` | condensed `ℚ̲̄_ℓ`-modules on a separably closed point (ingredients of the new degree comparison, not the comparison itself) | (C₁) |
| `ProEtale.condensedModGlobalSectionsIso`, `ProEtale.adicRightDerivedGlobalSectionsCompForgetIso` | `SixFunctors/ProEtale/Adic/CondensedModelDerived.lean` | every `ℓ`-adic sheaf, respectively complex, after forgetting the `ℚ̄_ℓ`-scalars to abelian groups | (C₁) |
| `ProEtale.CondensedRing.boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl` | `SixFunctors/ProEtale/ModuleObject/BaseChangeTheorems/ProperLowerShriek.lean` | every bounded constructible complex, for a proper morphism (no Weil structure) | (C₁) |
| `ProEtale.CondensedRing.boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp` | `SixFunctors/ProEtale/ModuleObject/BaseChangeTheorems/LowerShriek/Coherence.lean` | every bounded constructible complex, for proper morphisms `f`, `g` (no Weil structure) | (C₂) |
| `ProEtale.CondensedRing.upperStarIterateFrobeniusIso` | `SixFunctors/ProEtale/ModuleObject/UpperLowerStar/AbsoluteFrobenius.lean` | every module over the condensed coefficient ring (no Weil structure) | (C₂) |
| `WeilSheaf.frobeniusPowIso` | `WeilSheaf/Category.lean` | every Weil sheaf | (C₂) |
| `ProEtale.CondensedRing.compactPullback`, `compactPullback_app`, `compactPullback_naturality` | `TraceFormula/CompactPullback.lean` | every bounded constructible complex and every proper morphism; `compactPullback_app` is the composite that defines the Library's `proEtalePullback` | (C₂) |
| `Functor.rightDerivedFunctorIsoMapDerivedCategoryComp_hom_app_comp` | `CategoryTheory/DerivedCategory/RightDerivedFunctor/MapDerivedComp.lean` | every derived object, for exact additive functors preserving K-injective complexes and compatible isomorphisms | (C₂) |
| `ProEtale.adicLowerStarCompGlobalSectionsIso_hom_app_comp` | `SixFunctors/ProEtale/Adic/DerivedGlobalSectionsTransport.lean` | every `ℓ`-adic sheaf and every composite of morphisms | (C₂) |
| `ProEtale.CondensedRing.WeilBoundedConstructible.globalOperator_eq`, `globalOperator_eq_frobeniusCompactOperator`, `globalOperator_eq_pow` | `TraceFormula/CompactCohomology.lean` | every condensed Weil object over an endomorphism `Φ` whose iterates are finite universal homeomorphisms (the condensed power law; not used in the route) | (C₂) |

None of the quoted comparisons is stated only for a pullback from `X₀`. Those stated only for the
constant sheaf are `derivedGlobalSectionsUnitIso` with its composition lemma, of which (C₀) and
(C₂) use the part natural in every sheaf, and `cohomologyCarrierIso` with its Frobenius lemmas,
which (C₀) instantiates for `F` from the generic lemmas.

The package's other comparisons are not used, and are listed with their scope.
`WeilComplex.derivedLowerShriekCompToCondensedIso` (`WeilSheaf/CondensedModelWeilDerived.lean`)
is stated for every Weil complex, but compares with the condensed Weil `Rf_!` for the
compactification over `k` that `WeilComplex.derivedLowerShriek` chooses, not with
`boundedConstructibleLowerShriek ℓ (toPoint X̄)`; passing between the two is a base change to the
geometric fibre. The base changes `ProEtale.CondensedRing.boundedConstructibleLowerShriekGeometricFiberWeilIso`
and `ProEtale.CondensedRing.weilCompactSupportCohomologyGeometricFiberWeilIso`
(`WeilSheaf/CondensedModelBoundedConstructible.lean`) and
`WeilComplex.toCondensedHomologySheafDerivedLowerShriekIso`
(`WeilSheaf/CondensedModelCompactSupport.lean`) are stated only for `geometricFiberWeilLowerStar`
of a complex or module on `X₀`, that is a pullback with its canonical structure (the last takes
a Weil sheaf `G` with an isomorphism `α` from `E(G)` to such a pullback). The route of (C̃) works on
`X̄` with ordinary cohomology, which is what `F.cohomology` and the package theorem use, and
needs neither these nor `nonempty_equiv_compactlySupportedCohomology_cohomology` nor a model on
`X₀`.

**(C) `WeilSheafData.CohomologyFrobenius`**, for `X̄` proper: for every `i : ℕ`, `j > 0` and lift
`Fj`, there is a linear isomorphism `e` from
`(proEtaleCohomology ℓ X̄ (i : ℤ)).obj (derivedCarrier F _)` to `(F.cohomology (i : ℤ)).carrier`
with

`e ∘ (c.inv ≫ (extendedLambdaModules P).map (frobeniusOperator i φ) ≫ c.hom) =
 (F.cohomology (i : ℤ)).frobeniusEnd ^ j ∘ e`,

where `c = (D.cohomologyIso X̄ i).app S ≪≫ (proEtaleCohomology ℓ X̄ i).mapIso iso`. The degree is
a natural number because `D.cohomologyIso`, `etaleCohomology` and `frobeniusOperator` are indexed
by `ℕ`; `proEtaleCohomology` and `F.cohomology` are indexed by `ℤ` and are taken at the cast, and
(C̃), stated for every `i : ℤ`, is applied there. The
statement asks for some `e`, not a named one: the content is the conjugacy, which is what the
eigenvalue arguments use. Proof route: `D.cohomologyEndomorphism` for the proper endomorphism `Fj`
and the coefficient map `fibreFrobeniusCoefficient` says that `frobeniusOperator i φ`, carried by
`D.cohomologyIso`, is degree `i` of `proEtalePullback ℓ Fj R` followed by `Rā_!(ψ_j)`; by the
field `frobenius` of (W), `ψ_j` is `derivedFrobeniusIso F _ j Fj _` under `iso`; the naturality of
`proEtalePullback` in its argument (`compactPullback_naturality`) moves `iso` through, and (C̃)
for `F` at `(i : ℤ)` gives `e` and the operator. New: (C̃), one proof of 750–1600 lines, and this assembly, 100–200 lines.

## Joint 6: scalars and weights

The Library tests eigenvalues of `K`-linear operators after `ι' : K →+* ℂ` with
`IsWeilNumber q w z` (`Langlands/Cohomology/Weights/Polynomial.lean`: `z` algebraic over `ℚ` and
every root of its minimal polynomial of absolute value `q^{w/2}`, `w : ℤ`). The package tests
eigenvalues in `ℚ̄_ℓ = PadicAlgCl ℓ` after one `ι : ℚ̄_ℓ →+* ℂ`,
`FrobeniusModule.IsPureOfWeight ι q M w` (`‖ι α‖ = q^{w/2}`, `w : ℝ`). Every `ι'` is
`ι ∘ P.embedding` for some `ι`, `ℚ̄_ℓ` being algebraic over the image of `K`
(`IsAlgClosed.lift`), and every `ι ∘ P.embedding` is some `ι'`.

`PureEigenvalueWeilNumberStatement`: for `q > 1`, `w : ℤ` and `α ∈ ℚ̄_ℓ` with
`‖ι α‖ = q^{w/2}` for every `ι`, `α` is algebraic over `ℚ`, and for every `j` and `ι`,
`IsWeilNumber (qʲ) w (ι (αʲ))`. Proof route (new): a transcendental `α` would be sent by some `ι`
to any prescribed transcendental number (extend `ℚ(α) ≅ ℚ(t) → ℂ` along the algebraic closure,
`ℂ` having transcendence degree `2^ℵ₀` over `ℚ`); the conjugates of `ι(αʲ)` over `ℚ` are the
`ι''(αʲ)` for other embeddings `ι''`. Size: 150–300 lines. It is placed in the bridge module
rather than in `Langlands/Cohomology/Weights/`, since only the bridge uses it.

In the cohomological direction an eigenvalue `z` of `frobeniusOperator ⊗_{ι'} ℂ` is `ι(αʲ)` for an
eigenvalue `α` of `(F.cohomology i).frobeniusEnd`, by (C); the package theorem gives
`‖ι α‖ = q^{(w+i)/2}` for every `ι` (applied to each `ι`, with the transport of joint 4 for each
`ι`), and the statement gives `IsWeilNumber (qʲ) (i + w) z`.

## Deduction of the two purity statements

`SmoothProperLisseSystemPurityStatement` follows from `LambdaAdicComparisonStatement`,
`LambdaAdicWeilSheafStatement`, `GeometricFibreIndependenceStatement`,
`PointwisePurityTransportStatement`, `PureEigenvalueWeilNumberStatement`, the decomposition of
joint 5 and `isPureOfWeightOver_cohomology_of_isLisse`: move to the package's square (joint 2),
take `D` and `W`, transport pointwise purity to punctual purity of `W.weilSheaf` (joint 4), apply
the package theorem on each `X₀^{(d)}` (joint 5), and come back through (C) and joint 6. Size of the
assembly: 300–500 lines.

**The coefficient presentation at the endpoint.** `LambdaAdicComparisonStatement` and the bridge
quantify over a supplied `P : CoefficientPresentation ℓ 𝒪 K`, and keep doing so. The purity
statements of `EtaleSmoothProperPurity` quantify over a complete discrete valuation ring `𝒪` of
characteristic zero with finite residue field of characteristic `ℓ` and its fraction field `K`, and
supply no presentation, so the endpoint constructs one. The fields are `stage`, a finite
subextension `E` of `ℚ̄_ℓ = PadicAlgCl ℓ` over `ℚ_ℓ`; `fieldEquiv : K ≃+* E`;
`integerEquiv : 𝒪 ≃+* PadicAlgCl.integers ℓ E`, the valuation subring of elements of norm at most
`1` (`WeilConjectures/NumberTheory/Padics/Extension.lean`); and `commutes`, the compatibility of the
two with `algebraMap 𝒪 K`. Construction (new, 300–600 lines):

1. `ℓ` lies in the maximal ideal of `𝒪` (the residue characteristic is `ℓ`), and `𝒪` is
   `𝔪`-adically complete, so the maps `ℤ → 𝒪 → 𝒪/𝔪ⁿ` factor through `ℤ/ℓ^{N(n)}` compatibly and
   give a ring map `ℤ_ℓ → 𝒪`. The quotient `𝒪/ℓ𝒪 = 𝒪/𝔪^e` (`e` finite because `ℓ ≠ 0` in the
   domain `𝒪` of characteristic zero) is finite, so `𝒪` is a finite `ℤ_ℓ`-module (complete
   Nakayama), torsion free, hence free, and `K = 𝒪[1/ℓ]` is a finite extension of `ℚ_ℓ`.
2. `PadicAlgCl ℓ` is algebraically closed and `K` is algebraic over `ℚ_ℓ`, so there is a
   `ℚ_ℓ`-embedding `σ : K → PadicAlgCl ℓ` (`IsAlgClosed.lift`). Its image `E` is a finite
   intermediate field; `fieldEquiv` is `σ` onto `E`.
3. `σ(𝒪) = PadicAlgCl.integers ℓ E`: `𝒪` is the integral closure of `ℤ_ℓ` in `K` (a discrete
   valuation ring is integrally closed, and `𝒪` is integral over `ℤ_ℓ` by step 1), and the
   elements of `E` of norm at most `1` are the elements integral over `ℤ_ℓ`, the norm of
   `PadicAlgCl ℓ` restricting to the unique extension of the `ℓ`-adic absolute value. This defines
   `integerEquiv`, and `commutes` holds by construction.

`ConstantSystemPurityStatement` is the case of a system with `L_n ≅ 𝒪/𝔪^{n+1}` constant, once such
a system is shown pointwise pure of weight `0`: through the constant isomorphisms the stalk
operators become the identity, because the canonical isomorphism `(Φ₀ʲ)^* ≅ 𝟭` is the identity
on constant sheaves; eigenvalue `1` is a Weil number of weight `0`. About 200 lines beyond the
general case. The package's punctual purity of its constant Weil sheaf
(`WeilSheaf.isPunctuallyPureOfWeight_adicConstant`) is not used: the Weil sheaf of the bridge
carries the structure that `D` gives, and its comparison with the package's constant Weil sheaf
would be an instance of (R).

## Implementation notes

- The package declares several global instances `MonObj (condensedRingObj Λ X)` with high
  priority (`ProEtale.ModuleObjectRingedComparison.coefficientMonoid`,
  `WeilConjectures.SixFunctors.integralModel_coefficientMonObj`), while the bounded constructible
  categories and `RealizationData` are elaborated with `Functor.monObjObj` (scoped in
  `CategoryTheory.Obj`). The bridge erases the two instances locally and opens
  `CategoryTheory.Obj`; otherwise terms built in the module do not match those of the package's
  lemmas without a kernel unfolding that does not terminate in practice.
- All morphisms of the geometric fibre are typed on the one object `(geometricFibre k X₀).base.left`
  (`fibreGaloisFrobenius`, `fibreAbsoluteFrobenius`, and `E` taken at that object). Mixing it with
  the defeq form `f₀.geometricFiber` inside the objects of a composite isomorphism makes the kernel
  check of the composite time out.
- The derived category of `condensedRingObj Λ X`-modules uses the same local instance as
  `LambdaAdicRealization` (`HasDerivedCategory.ofIsGrothendieckAbelian` with morphisms in
  `u + 1`).
- The module imports `Langlands.MathlibBase`, never `Mathlib` whole, and edits no package file.

## Sources

- P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), 137–252
  (`deligne-1980-weil-ii`): §1.1.1(b)–(d), printed pp. 146–147 (λ-adic coefficient systems);
  §§1.1.7–1.1.8, pp. 150–151 (Frobenius at points over finite fields, geometric Frobenius);
  Définition 1.1.10 and §1.1.11, pp. 151–152 (Weil sheaves; sheaves on `X₀` as the Weil sheaves
  whose action extends to the Galois group); §1.1.14, p. 153 (the canonical isomorphism
  `(id × F)^* ≅ F^*`, Weil sheaves as sheaves on `X̄` with a Frobenius correspondence, and the
  example of a `ℚ̄_ℓ`-Weil sheaf that does not come from `X₀`); §§1.2.1–1.2.2, p. 153 (weights,
  pointwise purity); Corollaire 3.3.6, p. 206.
- P. Deligne, *Rapport sur la formule des traces*, in SGA 4½, Lecture Notes in Math. 569 (1977)
  (`deligne-1977-sga4-half-cohomologie-etale`): §1.1–1.2, printed pp. 77–78 (Frobenius morphism and
  correspondence); §1.5, p. 79 (change of finite field, `F_{(qⁿ)} = F_{(q)}ⁿ`, the Frobenius at a
  closed point of degree `n`); §1.8, p. 80 (`F^* = φ⁻¹`, geometric Frobenius).
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  arXiv:1309.1198v2 (`bhatt-scholze-2015-proetale-topology`): §6.8, Lemma 6.8.2 (the sheaves of
  `𝒪_E` and `E` on the pro-étale site) and Proposition 6.8.4(1) (lisse `𝒪_E`-sheaves as compatible
  systems of lisse `𝒪_E/ϖⁿ`-sheaves), printed pp. 58–59.
- The package weil-conjectures, commit `a25955cde4f85f67bef3149a6efc3efe20c22132`
  (`formal-arithmetic-geometry-weil-conjectures-a25955c`), Apache License 2.0.
