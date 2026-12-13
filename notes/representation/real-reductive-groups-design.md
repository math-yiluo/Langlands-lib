# Representation theory of real reductive groups: design

This page plans the Library's representation theory of real reductive groups, in the
general form that the Library already has for reductive groups over nonarchimedean local
fields. It states no Lean declaration of the Library and proves nothing: every proposed
name below is a proposal, and every statement is to be stated in the Library before it
is proved. `GL_n(ℝ)`, `GL_n(ℂ)`, `U(p,q)` and the real points of the unitary
similitude groups of Harris and Kottwitz are instances of the general notions, and the
real-place statements of the unitary Shimura route listed in §5 are their first
consumers; §5.10 adds a consumer for `GL_N(ℝ)` and `GL_N(ℂ)` outside that route.

All claims about the Library refer to Library commit
`de9267f4ea3b265f87d0a695f42d9d233a2dcd04`, with fourteen exceptions. First, §5.2 uses two
modules that this commit does not contain: `Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement`
(the premise `HarrisAnalyticTraceExpansionStatement`) and
`Langlands.Shimura.PEL.HarrisTemperedTraceDeterminationReduction` (the theorem
`harrisTemperedTraceDeterminationReduction`). Both were checked at Library commit
`704645c8e3e4a561c64cabf441c2142606fe7e9c`, and §5.2 names them as such where they are
used. Second, S2.5 names two later modules,
`Langlands.Representation.Unitary.IsotypicPolynomialIdentityAdmissibility` and
`Langlands.Shimura.Unitary.HarrisUnitaryIsotypicIdentity`, checked at Library commit
`48659691d77541bffd6b12b7c904cb1db7306611`. Third, §3.1, §5.1 and S10.4 name three further
modules checked at that commit, `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionReduction`,
`Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs` and
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction`. Fourth, S6.6
names the Library's
`HarrisPacketSummandCohomologyStatement`, `IsPacketMember`,
`Langlands.Archimedean.Kostant.IsProductHighestWeightVectorFor`,
`harrisPacketUnitaryPairInclusion` and `harrisUnitaryCompactLie` as checked at Library
commit `40c613df847a417cc7e01b86fd5bcbbc81e806f1`. The one-place statement and the
lowest compact type reductions in S6.6 are in Library commit
`636b575982b5369176291c8dfe0dcf316237c4da`. Fifth, §5.7 and
B12.7 name the modules `Langlands.Shimura.PEL.HarrisCommonBasicTraceExpansion`,
`Langlands.Shimura.PEL.HarrisBasicTraceTestRestriction`,
`Langlands.Shimura.PEL.HarrisBasicTraceExpansionReduction`,
`Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs` and
`Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction`, checked at Library
commit `add3df439886fbb095971fcab7846770edf09252`. Sixth, S6.7, WP13 and §5.8 name
`Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction` (its six input
statements, `harrisNormOneDiscreteSeriesCoefficientReduction` and
`harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs`) and the modules
`Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientOrdinaryOrbitalReduction`,
`Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction`,
`Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesOrthogonality`,
`Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCharacterPairing`,
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`,
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`, `Langlands.TraceFormula.TwistedOrbital`,
`Langlands.Analysis.Local.QuotientMeasure`, `Langlands.Representation.RealReductive.Basic`
and `Langlands.Representation.RealReductive.LieAlgebra`, all checked at Library commit
`add3df439886fbb095971fcab7846770edf09252`. Seventh, the items D13.4–S13.8 and B13.2 of
WP13 and §5.9 refer to Library commit `3b4c0218943e9e3d7aafc4a481826438b3ce2388`. Eighth,
the Library declarations named in S2.10, S2.11, B12.8 and §5.10 were checked at Library
commit `3b4c0218943e9e3d7aafc4a481826438b3ce2388`, except
`Langlands.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`),
which that commit does not contain; the names `AnalyticMatrixCoefficientStatement`,
`UnitaryGlobalizationStatement`, `blockMatrixCoefficient_of_general` and
`unnormalizedAdjoint_of_blockMatrixCoefficient` there are proposals, like every other
proposed name below. Ninth, WP14
(including B14.1) and §5.11 refer to Library commit
`088c6aceebc293c074b681af061ff013f3bc0adb`. Tenth, S5.7 and the sentence of S2.11 that names it
refer to Library commit
`40c613df847a417cc7e01b86fd5bcbbc81e806f1`. Eleventh, S13.1′, S13.1″, B13.3 and §5.12 name
`Langlands.Shimura.PEL.HarrisEllipticCharacterWeylReduction`
(`HarrisMultiplierOneWeylCharacterStatement`, `harrisEllipticCharacterWeylReduction`,
`harrisInverseWeylQuotient`, `harrisShiftedCoefficientMonomial`) and the modules
`Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction`
(`IsMultiplierOneRegularCharacter`),
`Langlands.Shimura.PEL.HarrisPacketSummandRestriction` (`harrisSummandAction`),
`Langlands.Shimura.PEL.HarrisUnitaryBlockInfinitesimalCharacter`
(`harrisUnitaryBlockInfinitesimalCharacter`),
`Langlands.Shimura.PEL.HarrisUnitaryShiftedParameter`
(`harrisUnitaryBlockEnvelopingInclusion`),
`Langlands.Shimura.PEL.HarrisEllipticWeylDenominator` (`harrisWeylDenominator`),
`Langlands.Representation.Archimedean.LowerVermaCentral`
(`Langlands.Archimedean.VermaCentral.gel`),
`Langlands.Representation.Archimedean.LowerVermaShiftedCharacter`
(`Langlands.Archimedean.VermaShifted.character`) and
`Langlands.Representation.RealReductive.UnitaryCartan`, all checked at Library commit
`7bd9b3b46c2efa8d004ab4a07e7b2e99ea4065fa`. Twelfth, D4.3′, D7.1′–D7.1‴ and
D7.2 name the Library's `traceForm` (module
`Langlands.Representation.RealReductive.Parabolic`), `complexAdjoint` (module
`…RealReductive.InnerType`), `RealReductiveGroup.cartan` (module `…RealReductive.Basic`),
`RealReductiveGroup.exp`, `kAlgebra` and `envelopingCenter` (module
`…RealReductive.LieAlgebra`), and `Langlands.Archimedean.HarishChandraPair` with
`IsGKModule` (module `Langlands.Representation.Archimedean.HarishChandraPair`), and the
D14.1 definitions `IsCartanSubalgebra`, `cartanSubgroup`, `IsThetaStableCartan`,
`splitRank` and `cartanWeylGroup` (module `…RealReductive.Cartan`), all checked at
Library commit `b573498f57b624e398698c9198e79b91f877d84c`. Thirteenth, S13.9 names
`Langlands.Shimura.exists_signatureUnitary_classCode` (module
`Langlands.Shimura.Unitary.SignatureUnitaryClassCode`),
`Langlands.Shimura.KottwitzReal.exists_stableClass_representatives_of_placewise_finite`,
`Langlands.Shimura.KottwitzReal.nonempty_stableClassMeasures_of_representatives` and
`Langlands.Shimura.KottwitzReal.harrisKottwitzStableClassMeasures` (module
`Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration`), and
`Langlands.Shimura.KottwitzReal.exists_normalized_sliceCentralizerHaar` and
`Langlands.Shimura.KottwitzReal.nonempty_normalized_orbitalMeasures` (module
`Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar`), all checked at Library commit
`94f7871dd180588b55bc5219d47e74891c42570d`. The other new names in S13.9 and S13.10 are proposals.
Fourteenth, B12.9 and §5.13 name Library declarations checked at Library commit
`eb821256727b58fcad0091482495ee6331796d4f`; the name `harrisOnePlaceDiscreteSeries_of_general`
there is a proposal.

Summary of the decisions:

1. A real reductive group is a topological group `G` with a closed linear realization in
   the units of a finite-dimensional real algebra `𝔸` with a positive involution `†`,
   whose image is an open subgroup of the real points of a `†`-stable real algebraic
   subgroup (§1.1). This is Wallach's definition (Wallach 1988, 2.1.1) without the
   finite covering, with `(𝔸, †)` in place of `(M_N(ℝ), transpose)`; the regular
   representation of `𝔸` makes the two the same (§1.2). The class is kept this general
   (it contains groups not of inner type, among them the twisted groups
   `GL_n(ℂ) ⋊ ⟨θ⟩` of the consumers), and
   each statement carries one of three scopes: general, inner type (Borel–Wallach's
   connected type) or connected real points (the setting of Clozel–Delorme 1990); all
   instances have connected real points (§1.7).
2. The Cartan involution is `θ(g) = (g†)⁻¹`, the maximal compact subgroup is
   `K = {g : θ g = g}`, the Lie algebra is that of the closed subgroup of `𝔸ˣ`
   (Library `Langlands.LinearLieGroup.lieSubmodule`), and the pair
   `(𝔤_ℂ, K)` is an instance of the Library's `Langlands.Archimedean.HarishChandraPair`
   (§1.3).
3. The group `⁰G = {g : χ(g)² = 1 for every continuous χ : G → ℝˣ}` (Wallach 1988,
   2.2.2) is the slice on which the split component is factored off: for groups of
   inner type `G = ⁰G × A_G`, and the split component acts by a central character.
   Ordinary characters `f ↦ tr π(f)`, `f ∈ C_c^∞(G)`, integrate over `G` (§2.4, D5.2).
   Test functions on `G` that transform under `A_G` by a fixed split character `χ`
   integrate over `⁰G` and give the slice characters; under inner type S1.5′ relates
   the two (`Θ_π(f) = tr π(f^χ)`). The Library's
   `Langlands.Shimura.KottwitzReal.normOne σ` is `⁰G` for the similitude group, and its
   trace predicate is the general one restricted to `⁰G` by definition (§1.6, §7).
4. The general objects (§2) live in `Langlands/Representation/RealReductive/` with
   namespace `Langlands.RealReductive`; the existing carriers are bridged in
   `Langlands/Representation/RealReductive/Bridge/` (§1.5).
5. General statements retain their scopes. WP14 and S13.4 have rank-one forms
   proved first (D14.3). The other rank-one cases follow by specialization (§6).

## 1. Setting

### 1.1 The structure

`Langlands.RealReductive.RealReductiveGroup 𝔸 G`, module
`Langlands.Representation.RealReductive.Basic`. Parameters: a ring `𝔸` that is a
finite-dimensional real algebra with its module topology (`[Ring 𝔸] [Algebra ℝ 𝔸]
[FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]`), and a topological
group `G`. Fields:

- `dagger : Langlands.Shimura.AlgebraInvolution ℝ 𝔸` with
  `dagger_isPositive : dagger.IsPositive`. Both are existing Library notions
  (`Langlands.Shimura.AlgebraInvolution` in `Langlands.Shimura.Unitary.Involution`,
  `Langlands.Shimura.AlgebraInvolution.IsPositive` in
  `Langlands.Shimura.Unitary.Positivity`: `0 < Tr_{𝔸/ℝ}(L_{x† x})` for `x ≠ 0`). Their
  current location under `Shimura/Unitary` is a historical accident; the definition
  package that introduces the structure moves them, or re-exports them, into
  `Langlands/Algebra/` without changing their statements.
- `toUnits : G →* 𝔸ˣ` with `isEmbedding : Topology.IsEmbedding toUnits`.
- `equations : Set (𝔸 → ℝ)` with `equations_le : equations ⊆ polynomialFunctions 𝔸`,
  where `polynomialFunctions 𝔸` is the subalgebra of `𝔸 → ℝ` generated by the linear
  functionals (`Algebra.adjoin ℝ (Set.range fun ℓ : Module.Dual ℝ 𝔸 => ⇑ℓ)`).
- `hull : Subgroup 𝔸ˣ` with `mem_hull : u ∈ hull ↔ ∀ p ∈ equations, p u = 0` and
  `dagger_mem_hull : u ∈ hull → dagger.units u ∈ hull`
  (`Langlands.Shimura.AlgebraInvolution.units`).
- `range_le : toUnits.range ≤ hull` and `isOpen_range`: the image is open in `hull`.
- `dagger_mem_range`: for every `g` there is `g'` with
  `toUnits g' = dagger.units (toUnits g)`, so that the image is stable under `†`.

The fields are the data of Wallach's definition (Wallach 1988, §2.1.1, printed p. 42)
for the trivial covering `p = id`: `hull` is `G_ℝ`, the real points of an affine
algebraic group defined over `ℝ` and stable under the adjoint, and the image of `G` is
the open subgroup `G₀`. The last field is Knapp's stability under conjugate transpose
(Knapp 1986, §I.1, printed p. 3); for Wallach it is a consequence of the others
(Corollary 1 of Lemma 2.1.5, printed p. 44, through the polar decomposition), and it is
kept as a field so that `θ` is defined on `G` without that proof. The probe of §7
elaborates these fields.

### 1.2 Why this choice

The possible choices were the following.

- *Real points of a connected reductive group scheme over `ℝ`.* The Library has the
  group schemes (`Langlands.GroupScheme.IsConnectedReductive`, module
  `Langlands.GroupScheme.Reductive.Basic`), the real Lie group structure on their points
  (`Langlands.GroupScheme.realSmoothAffineLieGroup`, module
  `Langlands.GroupScheme.SmoothAffinePointLieGroup`) and structural statements over `ℝ`
  (`Langlands.GroupScheme.RealPointComponentsStatement`,
  `Langlands.GroupScheme.HasCompactRealPoints`,
  `Langlands.GroupScheme.RealAnisotropicCompactnessStatement`, modules in
  `Langlands/GroupScheme/Rational/`). At commit `de9267f4…` it also has Mostow's
  self-adjoint realization and what follows from it on the actual real points.
  `Langlands.GroupScheme.SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement`
  proves that every connected reductive group over a field `k` with `[RCLike k]`, `ℝ`
  included, has a closed matrix representation whose image on `k`-points is stable under
  conjugate transpose. Its chosen realization is `SelfAdjointRealization.realization`,
  with properties `realization_spec` (modules
  `Langlands.GroupScheme.Reductive.SelfAdjointRealizationStatement`,
  `…Reductive.SelfAdjointRealizationProof`). Such a representation is a closed embedding
  on actual points (`Langlands.GroupScheme.MatrixRepresentation.isClosedEmbedding_affineMatrix`,
  module `Langlands.Global.InfinitePlaceMatrixRealization`). The unitary inverse image is
  a maximal compact subgroup of the actual point group
  (`MatrixRepresentation.affineMaximalCompact`, module
  `Langlands.GroupScheme.AffinePolarCompact`), and `θ(g) = (gᴴ)⁻¹` is the Cartan
  involution `Langlands.Group.MatrixCartanInvolution.cartan` with `a = 1`. So this class
  has a Cartan involution and a maximal compact subgroup, and S1.8 turns its real points
  into instances of §1.1. It is not chosen as the setting for three other reasons. It
  excludes covering groups and open subgroups such as `GL_n(ℝ)⁺`. It does not contain
  the Library's carriers `σ.Points ℝ` and `GL (Fin n) ℝ`, which are not of the form
  `G.affinePoints (CommAlgCat.of ℝ ℝ)`. And it is not closed under the passages to `⁰G`
  and to `M` that the recursions need: `⁰GL_n(ℝ) = {g : det(g)² = 1}` is the group of real
  points of a disconnected group scheme.
- *Harish-Chandra's class.* Most general (Clozel–Delorme 1990, §1.2, printed p. 197, use
  it for their §§1.2–1.4), but defined by conditions on `Ad(G)` and on `G⁰`; it gives no
  Cartan involution as data, and its closure under Levi subgroups is a theorem about
  abstract Lie groups.
- *Knapp's linear connected reductive groups* (Knapp 1986, §I.1, printed p. 3: a closed
  connected group of real or complex matrices stable under conjugate transpose, with
  `Θ g = (g*)⁻¹`). Concrete, but connected: it excludes `GL_n(ℝ)` and disconnected
  similitude groups. (Knapp's §VII.2, printed pp. 169–171, concerns elementary
  properties of induced representations; his class of groups is defined in §I.1.)
- *Wallach's real reductive groups* (Wallach 1988, §2.1.1): a finite covering of an open
  subgroup of `G_ℝ = G_ℂ ∩ GL(n,ℝ)`, where `G_ℂ ⊆ GL(n,ℂ)` is the zero set of complex
  polynomials real on `M_n(ℝ)`, is a subgroup and is stable under `g ↦ g*`. The Cartan
  involution `θ(g) = (g*)⁻¹` and `K₀ = G₀ ∩ O(n)` are given with the data
  (2.1.4–2.1.5, printed pp. 43–44). Wallach's Examples 2.1.2 (printed pp. 42–43) list
  `GL(n,ℝ)`, `GL(n,ℂ)` and `U(p,q)`, and Lemma 2.1.3 shows that connected semisimple
  groups with finite centre are included. Borel–Wallach 2000, 0.3.1 (printed p. 5) use
  an equivalent definition (a morphism with finite kernel onto an open subgroup of
  finite index of the real points of a linear algebraic group whose identity component is
  reductive), and assume "connected type" by default. Wallach notes (Introduction to
  his Chapter 2, printed p. 41) that adding the condition of inner type to his class
  recovers the default scope of Borel–Wallach.

The structure of §1.1 is Wallach's, linear case, for three reasons. It carries the
Cartan involution and `K` as data, so that the analytic theory (Cartan and Iwasawa
decompositions, `K`-finite vectors, induced representations in the compact picture)
starts at once. Its class is stable under passage to Levi subgroups `MA` of parabolic
subgroups and to `⁰G` (Wallach 1988, 2.2.1–2.2.4, printed pp. 48–49: the centralizer
`M` of `𝔞` is again a real reductive group, and `⁰G` is defined there; in the present
structure `⁰G` and `M` receive their own hulls, cut out by polynomial equations, S1.4
and S5.1), which the
recursions of the Langlands
classification and of the expansion in standard characters require. And every instance
needed by the route is linear, so the covering in Wallach's definition costs generality
nobody uses; a covering field can be added later without changing any statement about
linear groups.

*Equivalence with Wallach's matrices.* Let `N = dim_ℝ 𝔸` and let `L : 𝔸 → End_ℝ(𝔸)` be
the left regular representation. The form `⟨x, y⟩ = Tr(L_{x† y})` is a positive inner
product by `IsPositive`, and `L_{a†}` is the adjoint of `L_a` (trace cyclicity). In an
orthonormal basis `L` is an injective algebra map `𝔸 → M_N(ℝ)` taking `†` to the
transpose. A real algebraic subgroup `S ⊆ 𝔸ˣ` stable under `†` becomes the real zero set
`S'` of real polynomials, stable under transpose; its Zariski closure `G_ℂ` in
`GL(N,ℂ)` is a subgroup defined over `ℝ`, stable under transpose and complex conjugation
(both are polynomial automorphisms preserving `S'`), hence under `g ↦ g*`, and
`G_ℂ ∩ GL(N,ℝ) = S'` because `S'` is a real algebraic set. Thus the data of §1.1 give
Wallach's data with `G_ℝ = L(S)`, and conversely Wallach's linear data are those of §1.1
with `𝔸 = M_n(ℝ)`. The working algebra `𝔸` instead of `M_N(ℝ)` lets every instance
keep its own carrier (`σ.Points ℝ` stays a subgroup of `(ℝ ⊗[ℚ] A)ˣ × ℝˣ`).

### 1.3 Derived data

Module `Langlands.Representation.RealReductive.Basic` unless stated otherwise; `R` is a
`RealReductiveGroup 𝔸 G`.

- `R.cartanUnits : 𝔸ˣ →* 𝔸ˣ`, `u ↦ (u†)⁻¹`, and the Cartan involution
  `R.cartan : G ≃* G`, defined through `dagger_mem_range` and injectivity of `toUnits`
  (Wallach 1988, 2.1.1, printed p. 42).
- `R.maximalCompact : Subgroup G := (R.cartanUnits.eqLocus (MonoidHom.id _)).comap
  R.toUnits`, the group `K` (Wallach 1988, 2.1.5, printed p. 44: `K₀ = G₀ ∩ O(n)`;
  Knapp 1986, §I.1, printed p. 3).
- `R.lieAlgebra : Submodule ℝ 𝔸`, the Lie algebra of the closed subgroup `R.toUnits.range`
  of `𝔸ˣ`. After a choice of normed-algebra structure inducing the module topology
  (a definition `Langlands.RealReductive.moduleNormedAlgebra` in
  `Langlands.Representation.RealReductive.LieAlgebra`, by the operator norm of the
  regular representation), this is the Library's
  `Langlands.LinearLieGroup.lieSubmodule` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.ClosedSubgroup`), and
  `Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed` gives the exponential charts
  `Langlands.LinearLieGroup.IsExpLieAlgebra.chartedSpace` and the Lie group structure
  `IsExpLieAlgebra.lieGroup` (module `Langlands.Geometry.Manifold.LinearLieGroup.Basic`).
  These are installed as definitions, not instances, as in the Library.
- `R.complexLieAlgebra := ℂ ⊗[ℝ] R.lieAlgebra` with Mathlib's
  `LieAlgebra.ExtendScalars` structure (the Library uses the same construction in
  `Langlands.Shimura.CentralSimpleUnitaryData.complexLieAlgebra`), the decomposition
  `𝔤 = 𝔨 ⊕ 𝔭` into `±1`-eigenspaces of `dθ(X) = -X†` (Wallach 1988, 2.1.4, printed
  p. 43), and the centre `Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤_ℂ)` of the
  enveloping algebra, the algebra used by the Library's
  `Langlands.Shimura.KottwitzReal.HasDualInfinitesimalCharacter`.
- `R.harishChandraPair : Langlands.Archimedean.HarishChandraPair R.maximalCompact
  R.complexLieAlgebra`, module `Langlands.Representation.RealReductive.Pair`: `kAlgebra`
  the complex span of `𝔨`, `realForm` the image of `𝔤`, `ad` the adjoint action, and
  `IsTangent γ X` the genuine tangent relation of curves in `K`. Its compatibility
  `Langlands.Archimedean.HarishChandraPair.IsCompatible` is a statement (S1.6).
- `R.splitComponent : Subgroup G`, the standard split component `S = exp(𝔭 ∩ 𝔷(𝔤))`,
  and `R.zeroGroup : Subgroup G := {g | ∀ χ : G →* ℝˣ continuous, χ(g)² = 1}`, module
  `Langlands.Representation.RealReductive.SplitComponent` (Wallach 1988, 2.2.1–2.2.2,
  printed pp. 48–49, with the examples `⁰GL(n,ℝ) = {det² = 1}` and
  `⁰GL(n,ℂ) = {|det| = 1}` in 2.2.3; Clozel–Delorme 1990, §1.2, printed p. 197, write
  `M = ⁰M A` for Levi subgroups). The definitions make sense for every `R`. The product
  decomposition `G = ⁰G × S` with `S` central is a theorem only under the inner-type
  hypothesis of §1.7 (Wallach 1988, 2.2.1–2.2.2, proves it for the subgroup `G⁺` of
  elements acting trivially on the centre of `𝔤`; Borel–Wallach 2000, 0.3.1–0.3.2,
  printed p. 5, assume connected type). Under the same hypothesis `⁰G` is itself a
  real reductive group, `R.zeroReductive hR` (D1.8). Its hull is not the hull of `R`,
  in which `⁰G` need not be open (`{±1}` in `ℝˣ` for `GL₁(ℝ)`), but the subgroup `H₀` of
  it cut out by the commutation equations with a basis `X_i` of `𝔞_G` and the equations
  `χ_i(h)² = 1` for characters `χ_i` built from the eigenspaces of the `X_i` on `𝔸`
  (S1.4 (o)–(ii)). For `GL_n(ℝ)`, `X_1 = 1` gives `χ_1 = det^n` and `H₀ = {det² = 1}`.

### 1.4 Instances

Module `Langlands.Representation.RealReductive.Instances` (one file per instance).

- `GL_n(ℝ)`: `𝔸 = M_n(ℝ)`, `† = transpose`
  (`Langlands.Shimura.AlgebraInvolution.ofStar`), `G = Langlands.GeneralLinear n ℝ`
  (module `Langlands.Group.GL.Basic`, the carrier of the Library's archimedean `GL_n`
  modules), `toUnits = id`, no equations, `hull = ⊤`. `K = O(n)`; `⁰G = {|det| = 1}`;
  `A_G = ℝ_{>0}` scalars. The probe of §7 builds this instance on Mathlib's
  `GL (Fin n) ℝ`, the same type.
- `GL_n(ℂ)`: `𝔸 = M_n(ℂ)` as a real algebra, `† = conjugate transpose`
  (positivity: `Langlands.Shimura.trace_mulLeft_conjTranspose_mul_self_pos`, module
  `Langlands.Shimura.Unitary.Positivity`), `G = Langlands.GeneralLinear n ℂ`, no
  equations. `K = U(n)`, `⁰G = {|det| = 1}`.
- `U(p,q)`, `p + q = n`: `𝔸 = Unit → M_n(ℂ)` with the placewise conjugate transpose
  (`Langlands.Shimura.piConjTranspose`, `Langlands.Shimura.piConjTranspose_isPositive`).
  `G` is the unitary group of `J_{p,q} = diag(1_p, -1_q)`, the Library's
  `Langlands.Shimura.signatureMatrix n p` (module `Langlands.Shimura.Unitary.Signature`):
  `G = (AlgebraInvolution.pi fun _ : Unit => Langlands.Shimura.signatureAdjoint n p).unitary`,
  where `signatureAdjoint n p` is `X ↦ J_{p,q} X* J_{p,q}`. The equations are
  `ℓ(X J_{p,q} X* J_{p,q} - 1) = 0`. `K = G ∩ U(n)`, the elements commuting with
  `J_{p,q}`, is `U(p) × U(q)` (Wallach 1988, Example 2.1.2 (7), printed p. 43). The
  centre is `U(1)`, compact, so `⁰G = G`. *Specializations.* For `(p, q) = (n-1, 1)`
  the group is the Library's
  `(Langlands.Shimura.ClozelRealPlace.noncompactInvolution n).unitary` (module
  `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`): `noncompactInvolution n = harrisArchimedeanInvolution n Unit ()` is
  `signatureAdjoint n (n - 1)` on the single factor, once the `if` in
  `harrisArchimedeanInvolution` is evaluated at that factor. Its `K = U(n-1) × U(1)` is
  `Langlands.Shimura.harrisUnitaryK n Unit ()` (module
  `Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair`), the elements whose component
  commutes with `signatureMatrix n (n - 1)`. For `(p, q) = (n, 0)` the involution is
  `ClozelRealPlace.compactInvolution n` (`signatureAdjoint n n`), and `G = K = U(n)`.
- *Real points of the Harris similitude group.* For `σ : AlgebraInvolution ℚ A` with
  `A` finite over `ℚ` and a positive complex homomorphism
  `h : Langlands.Shimura.AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ)`:
  `𝔸 = (ℝ ⊗[ℚ] A) × ℝ` with the module topology, `† = h.twist × id`
  (`Langlands.Shimura.AlgebraInvolution.ComplexHom.twist`, `x ↦ h(i)⁻¹ σ(x) h(i)`),
  `G = σ.Points ℝ` (`Langlands.Shimura.AlgebraInvolution.Points`, module
  `Langlands.Shimura.Unitary.Adelic`), `toUnits` the inclusion
  `(σ.baseChange ℝ).similitudes ⊆ (ℝ ⊗[ℚ] A)ˣ × ℝˣ ≅ ((ℝ ⊗[ℚ] A) × ℝ)ˣ`, equations
  `ℓ(x σ(x)) - r ℓ(1) = 0`. For the Harris data `D`, `C` one takes
  `σ = D.rationalInvolution` and `h = D.realPositiveKottwitzHom C`
  (`Langlands.Shimura.CentralSimpleUnitaryData.realPositiveKottwitzHom`, module
  `Langlands.Shimura.Unitary.RealPositivity`), whose positivity is proved in the Library.
  The probe of §7 constructs this instance completely. The generic constructor
  `similitudeReal σ h` is a `RealReductiveGroup` for every such `σ`, `h`, but only the
  Harris data (`σ` of the second kind) are asserted to be of inner type with connected
  real points (S3.2); §1.7 gives a first-kind `σ` for which they fail.

  The Cartan involution is `θ(g) = (h(i)⁻¹ σ(g) h(i))⁻¹`. On the Library's
  `K_∞ = D.archimedeanCentralizer C` (the centralizer of `h₀`, module
  `Langlands.Shimura.Unitary.SimilitudeArchimedean`) it is `g ↦ ν(g)⁻¹ g`, and
  positivity of the twist forces `ν > 0` on `K_∞` (in the Harris matrix model this is the
  Library's `Langlands.Shimura.harrisKInfinity_multiplier_pos`). Hence
  `K_∞ = A_G(ℝ)⁰ · (K_∞ ∩ G₁)` with `G₁ = normOne σ` (`ν² = 1`, below) and
  `K_∞ ∩ G₁ = K_∞ ∩ ker ν = K_∞ ∩ K`, and
  `K_∞ ∩ K` has index at most two in `K`, the other coset consisting of similitudes of
  multiplier `-1` conjugating `h₀` to its complex conjugate. The Library proves the
  decomposition of `K_∞`, the maximality of `K_∞ ∩ ker ν` in the multiplier-one group
  `ker ν`, and, under Harris's rank
  alternative, where all multipliers are positive and the second coset is empty, its
  maximality in the whole group. S1.9 compares these results with `K`. `⁰G` is the Library's
  `Langlands.Shimura.KottwitzReal.normOne σ` (the kernel of `ν ↦ ν²`), and
  `A_G(ℝ)⁰` is the image of `Langlands.Shimura.KottwitzReal.positiveRealScalars` under
  `Langlands.Shimura.KottwitzReal.scalarPoint` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealTests`). These identifications are bridge
  statements (S1.9).

### 1.5 The existing carriers

| Library carrier (module) | Relation to the general notions |
|---|---|
| `Langlands.Shimura.KottwitzReal.RealRepresentation D C` (`Langlands.Shimura.PEL.HarrisKottwitzRealTests`) | A Hilbert representation of the similitude instance, irreducible and admissible, with a Lie action on its `K_∞`-finite vectors. Bridged by `Langlands.RealReductive.Bridge.harrisRealRepresentation` (module `…RealReductive.Bridge.HarrisSimilitude`), which forgets to a `Langlands.RealReductive.HilbertRepresentation`. The bridge statements identify `K_∞`-finite with `K`-finite vectors for representations with a character of `A_G(ℝ)⁰` (in particular for those with `HasCentralCharacter`), `Langlands.Archimedean.IsAdmissible P.action K∞` with admissibility for `K`, `D.archimedeanPair C` with the general pair on `K_∞ ∩ K` (via `𝔤_ℂ ≅ D.complexLieAlgebra`), and `IsTempered`, `IsDiscreteSeries` and `HasTrace` with the general notions on `⁰G` (for `HasTrace` this is definitional, §7). |
| `Langlands.Shimura.ClozelRealPlace.NoncompactRepresentation n` (`Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`) | A unitary irreducible Hilbert representation of the `U(n-1,1)` instance whose `K` is `harrisUnitaryK n Unit ()`, with its `(𝔤, K)`-module for `harrisUnitaryPair n Unit ()`. Bridged to the general unitary irreducible representations by `Bridge.clozelNoncompactRepresentation`, with `HarrisUnitaryLieAlgebra n Unit ≅ ℂ ⊗[ℝ] 𝔲(n-1,1)`. |
| `Langlands.Shimura.ClozelRealPlace.ComplexGroupRepresentation n` (same module) | A unitary irreducible Hilbert representation of the `GL_n(ℂ)` instance on `(Unit → M_n(ℂ))ˣ`, with the action of `𝔤𝔩_n × 𝔤𝔩_n` on `U(n)`-finite vectors. Bridged by `Bridge.clozelComplexGroupRepresentation`, through `𝔤𝔩_n(ℂ) ⊗_ℝ ℂ ≅ 𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (the Library's `Langlands.Shimura.ClozelRealPlace.complexification`). |
| `GL_n(ℝ)` and `GL_n(ℂ)` representations of `Langlands/Representation/Archimedean/`: `Langlands.Archimedean.kFiniteVectors`, `kFiniteSmoothVectors`, `principalSeries`, `realStandardModule` (`…Archimedean.StandardModule`), `principalSeriesLie` (`…Archimedean.PrincipalSeriesGKModule`), `HasInfinitesimalCharacter` (`…Archimedean.RealGenericLargeReduction`) | Instances: the general `K`-finite vectors specialize to `kFiniteVectors ρ (unitaryCompact F n)`; normalized induction from the minimal parabolic specializes to `principalSeries`, from block-upper-triangular parabolics to `realStandardModule`; `HasInfinitesimalCharacter` is the general infinitesimal character with `𝔤_ℂ = ℂ ⊗_ℝ 𝔤𝔩_n(F)`. The bridges are `(𝔤, K)`-isomorphisms between the general induced module and these function spaces, module `…RealReductive.Bridge.GeneralLinear`. The GL-specific statements (`RealStandardLanglandsQuotientStatement`, `ComplexStandardLanglandsQuotientStatement`, `RealTemperedStandardIrreducibleStatement`, `RealPrincipalSeriesSubquotientStatement`) stay where they are and become specializations of the general statements of §4 through these bridges. |

### 1.6 Non-compact centre

The similitude group has split centre `A_G(ℝ)⁰ ≅ ℝ_{>0}` (positive scalars), and
`GL_n` has the same. The general notions treat it as follows.

- *Central characters.* `HasCentralCharacter R π χ`: `π(z) = χ(z)` for `z` in the
  closed centre `Subgroup.center G` (Borel–Wallach 2000, 0.2.7, printed p. 4). The
  Library's `Langlands.Shimura.KottwitzReal.HasCentralCharacter σ τ χ` is this predicate
  for the similitude instance (S1.9).
- *Integration over `⁰G`.* For a representation with a character of `A_G`, the
  integrand `f(g) π(g)` of an `A_G`-covariant function is `A_G`-invariant, and the
  integrated operator is the integral over `⁰G ≅ G/A_G` (Kottwitz 1992, §4, (4.1),
  printed p. 660, for the similitude group). The general integrated operator therefore
  takes a subgroup `H` (in practice `⁰G`) and a measure on it (§2.4).
- *Test functions.* `C_c^∞(G, χ)`: smooth functions, compactly supported on `⁰G`, with
  `f(zg) = χ(z) f(g)` for `z ∈ A_G`. The Library's
  `Langlands.Shimura.KottwitzReal.TestFunction σ χ` is this space for the similitude
  group, and `Langlands.Shimura.KottwitzReal.IsCentrallyCovariant` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`) adds covariance under the whole real
  centre; `Langlands.Shimura.KottwitzReal.exists_centrallyCovariant_average` (module
  `Langlands.Shimura.PEL.HarrisCentralAverage`) passes from one to the other.
- *Passage from compact centre.* Clozel–Delorme 1990, §5.2 (printed p. 212) assume the
  centre compact; Clozel–Delorme 1985 (remark on printed p. 387) state the analogue of
  their Theorem 1.2(ii) for a non-compact centre `C`, with functions compactly supported
  modulo `C` transforming by `χ⁻¹`. Both transports below need `G = ⁰G × A_G`, hence
  the inner-type hypothesis of §1.7, which the instances `GL_n(ℝ)`, `GL_n(ℂ)`, `U(p,q)`
  and `harrisSimilitude D C` satisfy (S3.2). For the similitude group the product is
  already in the Library as `Langlands.Shimura.KottwitzReal.splitCentreContinuousEquiv`
  (module `Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`; S1.4, S1.9).
  - *Restriction to `⁰G`* (S1.5, scope `IsInnerType`). `⁰G` is a real reductive group of
    inner type with compact centre, with its own hull cut out by polynomial equations
    (S1.4 (o)–(ii)); its centre is `Z(G) ∩ ⁰G`, compact because `A_G` is
    the whole split part; for the similitude group, `Z(ℝ) ∩ G₁` consists of scalars of
    absolute value one at every place. Fix a character `χ` of `A_G`. Representations of
    `G` with `A_G`-character `χ⁻¹` restrict to `⁰G` bijectively onto the representations
    of `⁰G`; the inverse extends by `χ⁻¹` on `A_G` through `G = ⁰G × A_G`. Without fixing
    `χ` the restriction is not injective: on `GL₁(ℝ)` the trivial representation and
    `x ↦ |x|` both restrict to the trivial representation of `⁰G = {±1}`. For this fixed
    `χ`, the trace of `f ∈ C_c^∞(G, χ)` on `π` equals the trace of `f|_{⁰G}` on
    `π|_{⁰G}`, with `f|_{⁰G} ∈ C_c^∞(⁰G)`. Unitarity of `π` corresponds to unitarity of `π|_{⁰G}`
    together with unitarity of the split character; the Harris predicates ask only for
    the former (`IsUnitaryOnNormOne`). A theorem whose source covers every group of inner type
    (Borel–Wallach's connected type, Harish-Chandra's class) is thereby transported
    from `⁰G` to `C_c^∞(G, χ)`.
  - *Averaging over `A_G`* (S1.5′, scope `IsInnerType`). For `f ∈ C_c^∞(G)` the function
    `f^χ(g) = ∫_{A_G} f(ag) χ(a)⁻¹ da` lies in `C_c^∞(G, χ)`, every element of
    `C_c^∞(G, χ)` is of this form, and for `π` with `A_G`-character `χ⁻¹` the trace of
    `f^χ` over `⁰G` is the trace of `f` over `G`, for the product of the Haar measures of
    `⁰G` and `A_G` on `G = ⁰G × A_G`. This transport stays on `G` itself. It
    is the one used for the theorems whose sources are proved only for the real points
    of a connected reductive group (Clozel–Delorme 1990, Introduction, printed p. 193):
    `⁰G` is in general not of that form (for the similitude group it is the real points
    of the disconnected kernel of `ν ↦ ν²`), so restriction to `⁰G` would leave the
    setting of the source.

  In both cases the similitude group is a specialization and not a separate case.

### 1.7 Inner type and the scope of each statement

The structure of §1.1 admits every open subgroup of the real points of a
transpose-stable algebraic group, as Wallach's definition does, and it is kept that
general because the twisted theory needs the disconnected groups `G ⋊ ⟨θ⟩` for the
involutions `θ` of WP11.
Some members of this class are not of inner type, and for them the split decomposition
and the infinitesimal character fail.

*Example.* Let `J = [[0,1],[1,0]]` and let `G ⊆ GL₂(ℝ)` be the real points of the
orthogonal group of the form `J`, with `† = transpose`. Then `G` consists of
`d(t) = diag(t, t⁻¹)` and `J d(t)`, `t ∈ ℝˣ`, and is stable under transpose. Its Lie
algebra is spanned by `X = diag(1, -1) ∈ 𝔭` and is abelian, so the standard split
component `exp(𝔭 ∩ 𝔷(𝔤))` is the positive diagonal subgroup. Conjugation by `J` inverts
`d(t)`, so every continuous homomorphism `G → ℝˣ` squares to `1` and `⁰G = G`. The split
component is not central, and multiplication from its product with `⁰G` is not
injective. The representation of `G` on `ℂ²` is irreducible and admissible (`J`
interchanges the two eigenlines of `d(t)`, `t ≠ ±1`), and `X ∈ Z(𝔤_ℂ)` acts with
eigenvalues `+1` and `-1`, so it has no infinitesimal character.

*Definitions* (module `Langlands.Representation.RealReductive.InnerType`).

- `R.adjoint : G →* (R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra)`, `g ↦ Ad(toUnits g)`, from the
  Library's `Langlands.LinearLieGroup.IsExpLieAlgebra.adjoint` (module
  `Langlands.Geometry.Manifold.LinearLieGroup.AdjointHaar`), and its complex-linear
  extensions `R.complexAdjoint g` to `𝔤_ℂ` and to `U(𝔤_ℂ)`.
- `R.IsInnerType : Prop`: for every `g : G`, `R.complexAdjoint g` lies in the subgroup of
  `(Module.End ℂ 𝔤_ℂ)ˣ` generated by the exponentials `exp(ad X)`, `X ∈ 𝔤_ℂ` (Mathlib's
  exponential series `NormedSpace.exp` on the finite-dimensional algebra
  `Module.End ℂ 𝔤_ℂ`). This is Borel–Wallach's "connected type", `Ad G ⊆ Ad(𝔤_ℂ)`
  (Borel–Wallach 2000, 0.3.1, printed p. 5), and the condition on `Ad(G)` in
  Harish-Chandra's class (Clozel–Delorme 1990, §1.2, printed p. 197; Vogan 1981,
  Definition 0.1.2, printed pp. 2–3, conditions (a)–(d)). Wallach notes that his class
  with this condition added is that of Borel–Wallach (Wallach 1988, introduction to
  Chapter 2, printed p. 41).
- `R.IsConnectedRealPoints : Prop`: `R.toUnits.range = R.hull`, and every
  `p ∈ polynomialFunctions 𝔸` vanishing on the identity component of `R.hull` vanishes on
  `R.hull`. Then `R.hull` is the group of real points of the Zariski closure of its
  identity component, a connected algebraic group, reductive because it is stable under
  `†`; conversely the real points of a connected reductive group `𝐆` satisfy the
  condition because `𝐆(ℝ)⁰` has finite index in `𝐆(ℝ)`, which is Zariski dense in `𝐆`
  (Borel 1991, Corollary 18.3, printed p. 220). This is the setting of
  Clozel–Delorme 1990 (Introduction, printed p. 193: `G = 𝐆(ℝ)` with `𝐆` connected
  reductive over `ℝ`), and the real points of a reductive algebraic group are among
  Vogan's groups (Vogan 1981, Example 0.1.4 (c), printed p. 3).

*Statements* (S1.4, S1.7, S3.2 and S5.1′ of §4). If `R.IsInnerType`, then: (i) `Ad(g)` fixes `𝔷(𝔤)`
pointwise, so `G = G⁺` in the notation of Wallach 1988, 2.2.1; (ii) `Ad(g)` fixes
`Z(𝔤_ℂ)` pointwise, since `exp(ad X)` acts on `U(𝔤_ℂ)` as the exponential of the
derivation `ad X`, which vanishes on the centre; (iii) `⁰G` and the Levi subgroups `MA`
of S5.1′ are of inner type. For `⁰G`, `𝔤_ℂ = ⁰𝔤_ℂ ⊕ 𝔰_ℂ` with `𝔰` central. For `MA`,
`Ad(m)` is an element of the adjoint group of `𝔤_ℂ` centralizing the torus generated by
`exp(ad 𝔞_ℂ)`. The centralizer of that torus in the adjoint group is connected (Borel 1991,
Corollary 11.12, printed p. 152), and its Lie algebra is `ad(𝔪_ℂ ⊕ 𝔞_ℂ)`, since
`𝔪_ℂ ⊕ 𝔞_ℂ` is the centralizer of `𝔞_ℂ` in `𝔤_ℂ`. For the minimal parabolic of
`SL₂(ℝ)`, `𝔪 = 0`, and the centralizer is the diagonal torus of `PGL₂(ℂ)`, whose Lie
algebra is `ad(𝔞_ℂ) ≠ 0`. So `Ad(m)` is a product of elements `exp(ad X)`,
`X ∈ 𝔪_ℂ ⊕ 𝔞_ℂ`, and its restriction to the invariant subspace `𝔪_ℂ ⊕ 𝔞_ℂ` is the
product of the `exp(ad_{𝔪_ℂ ⊕ 𝔞_ℂ} X)`, an element of the adjoint group of
`𝔪_ℂ ⊕ 𝔞_ℂ`. On that subspace `ad 𝔞_ℂ` vanishes, so the `𝔞_ℂ`-components contribute
nothing, and the adjoint group of `𝔪_ℂ ⊕ 𝔞_ℂ` is generated by `exp(ad 𝔪_ℂ)`. (iv) `R.IsConnectedRealPoints` implies
`R.IsInnerType`, since `Ad(g)` is then induced by an element of a connected complex
algebraic group with Lie algebra `𝔤_ℂ`, and the Levi subgroups `MA = Z_𝐆(𝐀)(ℝ)` of such
an `R` again have connected real points (Borel 1991, Corollary 11.12). The instances
`GL_n(ℝ)`, `GL_n(ℂ)`, `U(p,q)` and `harrisSimilitude D C` of §1.4 satisfy
`IsConnectedRealPoints` (S3.2): `GL_n(ℝ)` because `GL_n(ℝ)⁺` is a non-empty open subset
of `M_n(ℝ)`, `GL_n(ℂ)` and `U(p,q)` because they are connected, and the Harris
similitude group because it is all of `σ.Points ℝ` for `σ = D.rationalInvolution`, an
involution of the second kind of a central simple algebra over a CM field, so that
`σ.Points ℝ` is the group of real points of the connected unitary similitude group
(over `ℂ` a product of general linear groups and `GL₁`; Kottwitz 1992, §1,
pp. 654–655).

*Second example: the generic similitude constructor.* For `similitudeReal σ h` with an
arbitrary finite `ℚ`-algebra and involution, connected real points are not automatic.
Take the rational Hamilton quaternions `A`, `σ(x) = i x̄ i⁻¹` (`x̄` the quaternion
conjugation) and `h` the inclusion of `ℂ = ℝ(i)` into `ℝ ⊗ A`; the twist is the quaternion
conjugation, positive for the trace. The real similitudes `x i x̄ = r i` are
`ℂˣ ∪ ℂˣ j` (`j` has multiplier `r = -1`), the Lie algebra `ℂ` is abelian, and `Ad(j)`
reverses its `i`-direction. So `IsInnerType` fails, and with it `IsConnectedRealPoints`.
This is an orthogonal involution of the first kind; the Harris data are of the second
kind.

*Scope.* Every definition of §4 is made for all `R`. The statements carry one of three
scopes, written in each item of §4:

- *general* (no hypothesis): S1.1–S1.3, S1.4 (o), S1.6–S1.8, S2.1–S2.3, S2.6, S2.10,
  S2.11, S5.1, S8.6;
- *inner type* (`hR : R.IsInnerType`): S1.4 (i)–(ii) and the definition D1.8, S1.5, S1.5′, S2.4 (the infinitesimal
  character; the central character needs no hypothesis), S2.4′, S2.5, S2.8, S5.1′,
  S5.2, S5.3,
  S5.3′, S5.5, S5.7, S6.1, S6.3–S6.5, S6.7, S7.1, S8.4, S8.5, S9.1, S10.1–S10.3, S10.6,
  S13.1–S13.3; S2.7 in addition for connected `G`, S6.1′, S6.6 and S13.1′ in addition
  for connected `⁰G`;
- *connected real points* (`hR : R.IsConnectedRealPoints`): S5.4, S6.2, S8.0–S8.3,
  S10.3′, S10.4, S10.5, S13.4, S14.1–S14.7, S14.9, whose sources are Clozel–Delorme
  1990 (with the Knapp–Zuckerman classification as used there), Vogan 1981, Proposition
  6.6.7, or (for S13.4 and WP14) Shelstad 1979, Arthur 1978 and Bouaziz 1994. S14.8 is a statement about
  abelian Lie groups, not about `R`. The multiplier item S11.0 and the general
  statement of S11.1 are in the general scope (with an involution `θ` as in WP11), and
  S10.5′, S10.5″ and S10.5‴ have a narrower scope given by three separate hypotheses: connected
  real points (`R.IsConnectedRealPoints`, so `G` is the whole group of real points of a
  connected reductive group, not an open subgroup of it), `G` connected as a topological
  space (`ConnectedSpace G`, which `IsConnectedRealPoints` does not imply: `GL_n(ℝ)`
  satisfies the first and not the second), and `⁰G = G`; `U(p,q)` satisfies all three.
  S10.5″ also assumes a compact Cartan subgroup; S10.5‴ assumes a Hermitian grading
  (its reduction to S10.5″ takes an elliptic regular element as a hypothesis, and its
  trace identity `IndexMeasureTraceStatement` holds for every `R`). The other statements of
  WP11 concern `GL_n(ℂ)` and the groups `U(p,q)`, `p + q = n`, only, and the bridges (S1.9, S1.9′,
  S2.9, S5.6, S10.2′, WP12, B13.1–B13.3) concern the instances `GL_n(ℝ)`, `GL_n(ℂ)`,
  `U(p,q)` and `harrisSimilitude D C`, which have connected real points (S3.2). The
  focused statement S13.1″ and B13.3 concern the multiplier-one subgroup of
  `harrisSimilitude D C`, which is connected with compact centre (S13.1″). The
  statements S13.5–S13.8 concern the products `∏_i U(p_i, n − p_i)` of D13.4 only (WP13
  gives the reason). The generic
  similitude instance `similitudeReal σ h` is in the general scope only; a statement of
  narrower scope applies to it under an explicit `IsConnectedRealPoints` hypothesis
  (second example above).

Where a cited source treats only connected groups (Knapp 1986), the item names a source
covering finitely many components (Borel–Wallach 2000, Langlands 1973, Clozel–Delorme
1990) or states the passage from `G⁰` explicitly. The twisted groups
`GL_n(ℂ) ⋊ ⟨θ⟩` used in WP11 are not of inner type (WP11 gives the reason), and no
statement of scope *inner type* is applied to them. For other involutions the twisted
group can be of inner type (the `U(2)` example in WP11).

## 2. Objects

Each entry gives the definition or statement in words, its source, the proposed Lean
name and module (all in `Langlands/Representation/RealReductive/`, namespace
`Langlands.RealReductive`; `R : RealReductiveGroup 𝔸 G` throughout), its overlap with
existing declarations, and its specializations. Unless an entry says otherwise, the
objects are stated for every `R`: none of them costs more in general than for the
similitude group, because the similitude group already has a non-compact centre, a
disconnected `⁰G` in general and a non-compact `K_∞`.

### 2.1 Continuous representations, Hilbert and Fréchet; smooth vectors

- *Definition.* A continuous representation of `G` on a complete locally convex space
  `V` is a homomorphism `π : G →* (V →L[ℂ] V)` whose action map `G × V → V` is
  continuous. A vector is smooth if its orbit map is `C^∞`; the smooth vectors `V^∞`
  form a `G`-stable subspace with the action of `U(𝔤_ℂ)` by derivatives, Fréchet in the
  `C^∞`-topology when `V` is Fréchet, and for Hilbert `V` the `C^∞`-topology is given by
  the seminorms `v ↦ ‖π(X)v‖`, `X ∈ U(𝔤)`.
- *Source.* Borel–Wallach 2000, 0.2.1–0.2.3, printed p. 3 (differentiable vectors,
  `C^∞`-topology, Fréchet and Hilbert cases); Knapp 1986, §III.3–III.4, printed
  pp. 51–56 (`C^∞` vectors, Gårding subspace).
- *Lean.* `HilbertRepresentation G` (carrier `Space` with
  `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace`, an `action` and
  `continuous_action : Langlands.Archimedean.IsContinuousRepresentation action`) and
  `FrechetRepresentation G` (carrier with `AddCommGroup`, `Module ℂ`, a `UniformSpace`
  with `IsUniformAddGroup` (so the topology is the one of a compatible translation-invariant
  uniformity), `CompleteSpace` for that uniformity, `T2Space`, `ContinuousSMul ℂ`,
  `LocallyConvexSpace ℝ` and `FirstCountableTopology`: a Hausdorff, metrizable, complete
  locally convex space, as in the Fréchet case of Borel–Wallach 2000, 0.2.1–0.2.3,
  p. 3), module `…RealReductive.Representation`. The Hausdorff condition is needed:
  Mathlib's `LocallyConvexSpace` asks only for a basis of convex neighbourhoods, and the
  line `ℂ` with the indiscrete topology and uniformity satisfies every other condition
  above while every net converges to every point. The Library's predicates of
  module `Langlands.Representation.Archimedean.SmoothVectors` are stated for a complex
  *normed* carrier `E`, and a Fréchet space such as `ℂ^ℕ` with the product topology has
  no compatible norm. So `…RealReductive.Representation` gives the locally convex
  formulations, for a
  carrier `V` with only `[AddCommGroup V] [Module ℂ V] [TopologicalSpace V]` and
  `π : G →* (V →L[ℂ] V)`:
  - `IsJointlyContinuous π`: `Continuous fun p : G × V => π p.1 p.2`;
  - `IsTopologicallyIrreducibleLC π`: `V` is nontrivial and every closed `π`-stable
    `Submodule ℂ V` is `⊥` or `⊤`;
  - `IsAdmissibleLC π K`: for every continuous `τ : K →* Matrix (Fin d) (Fin d) ℂ` the
    `K`-intertwiners `Fin d → ℂ` to `V` form a finite-dimensional space.

  `FrechetRepresentation.continuous_action` is `IsJointlyContinuous action`. The three
  formulas use only the topology and the module structure. For a normed carrier they
  are, word for word, the bodies of `Langlands.Archimedean.IsContinuousRepresentation`,
  `IsTopologicallyIrreducible` and `IsAdmissible`, so the Library's predicates are their
  specializations, by `Iff.rfl` (statement S2.0, D4.1). Smooth vectors: for Hilbert and
  Banach carriers the Library's `Langlands.Archimedean.smoothVectors I π` for the
  exponential charted space of §1.3. For Fréchet carriers `smoothVectorsFrechet R π` is
  new, because Mathlib's `ContMDiff` and `mfderiv` need a normed target. The derivative
  is defined in two steps.
  - `HasLieDerivativeFrechet π X v w` is the predicate
    `Tendsto (fun t : ℝ => t⁻¹ • (π (exp (t • X)) v - v)) (𝓝[≠] 0) (𝓝 w)`. The limit
    is punctured, since `t = 0` is excluded from the difference quotient. Because `V`
    is Hausdorff, `w` is unique when it exists.
  - `lieDerivativeFrechet π X v` is `limUnder (𝓝[≠] 0)` of the same quotients. It is
    used only on its domain of existence, the `v` with `∃ w, HasLieDerivativeFrechet
    π X v w`, where it is that `w`.

  The smooth-vector domain `smoothVectorsFrechet R π` consists of the `v` such that,
  for every word `X₁ ⋯ X_k` in `𝔤`, each iterated derivative exists. That is, `v` lies
  in the domain for `X_k`, `dπ(X_k) v` lies in the domain for `X_{k-1}`, and so on;
  moreover the orbit map of every iterated derivative `dπ(X₁ ⋯ X_k) v` is continuous.
  On this domain all the iterated derivatives `dπ(X₁ ⋯ X_k) v` are defined (Borel–Wallach
  2000, 0.2.3: `V^∞` is the intersection of the spaces `V^k` defined by these limits).
  The smooth-vector topology is given by the seminorms `v ↦ p(dπ(X₁ ⋯ X_k) v)`, for `p`
  a continuous seminorm of `V` (Mathlib's `Seminorm ℂ V` with `Continuous p`).
  `IsContinuousOnSmoothVectorsFrechet π ℓ` holds when
  `‖ℓ v‖ ≤ C ∑_{Xs ∈ S} p(dπ(Xs) v)` for one such `p`, a finite set `S` of words and a
  constant `C` (a finite sum of continuous seminorms is again one). Module
  `…RealReductive.SmoothVectors`. Statement S2.1: on Banach carriers (which satisfy the
  `FrechetRepresentation` conditions) `smoothVectorsFrechet` and `smoothVectors` agree
  as sets, on this common domain the two derivatives agree
  (`lieDerivativeFrechet π X v = lieDerivative I π X v` for smooth `v`), and
  `IsContinuousOnSmoothVectorsFrechet` is the Library's
  `Langlands.Archimedean.IsContinuousOnSmoothVectors` (the norm is a continuous
  seminorm, and every continuous seminorm on a normed space is at most a constant times
  the norm).
  The operations that stay specific to normed carriers, and are used only for Hilbert
  and Banach representations, are `smoothVectors`, `lieDerivative`,
  `iteratedLieDerivative`, `IsContinuousOnSmoothVectors` and `smoothRepresentation`
  (they use `ContMDiff`, `mfderiv` or the norm), the Dixmier–Malliavin material below,
  unitarity and the integrated operators of §2.4 (inner products and trace-class
  operators on Hilbert spaces).
- *Overlap.* For Hilbert and Banach carriers,
  `Langlands.Archimedean.IsContinuousRepresentation`, `smoothVectors`,
  `smoothRepresentation`, `lieDerivative`, `iteratedLieDerivative`,
  `IsTopologicallyIrreducible` are reused unchanged. For Fréchet carriers the
  locally convex predicates above replace them, and S2.0 and S2.1 identify the two on
  normed carriers. The Library's
  `Langlands.Analysis.DixmierMalliavin` material
  (`Langlands.Archimedean.exists_eq_sum_gardingKernelConvolution`, module
  `Langlands.Representation.Archimedean.DixmierMalliavin`) applies through the closed
  linear realization `Langlands.LinearLieGroup.IsClosedLinearRealization` that every `R`
  carries.
- *Specializations.* `RealRepresentation D C`, `NoncompactRepresentation n` and
  `ComplexGroupRepresentation n` are Hilbert representations of the similitude,
  `U(n-1,1)` and `GL_n(ℂ)` instances (§1.5); the Library's `GL_n(F)` Banach
  representations of `Langlands.Representation.Archimedean.StandardModule` are Banach
  representations of the `GL_n` instances.

### 2.2 `(𝔤, K)`-modules

- *Definition.* A `(𝔤_ℂ, K)`-module: a `U(𝔤_ℂ)`-module with a locally finite,
  semisimple `K`-action whose differential on `K`-stable finite-dimensional subspaces
  is the action of `𝔨`, with `π(k) π(X) = π(Ad(k)X) π(k)`.
- *Source.* Borel–Wallach 2000, 0.2.5, printed p. 4; Knapp–Vogan 1995, (1.86), printed
  p. 75 (the source of the Library's definition).
- *Lean.* `R.IsGKModule ρ dπ := R.harishChandraPair.IsGKModule ρ dπ`, in
  `…RealReductive.HarishChandraModule` (D4.3). The design reuses
  `Langlands.Archimedean.HarishChandraPair.IsGKModule`,
  `IsUnitarizable`, `cohomology` and `tensorCohomology` (module
  `Langlands.Representation.Archimedean.HarishChandraPair`) and
  `Langlands.Archimedean.IsIrreducibleGKModule`, `IsAdmissibleGKModule` (module
  `Langlands.Representation.Archimedean.GKModule`) are reused unchanged. Statement S2.2:
  for the genuine pair of `R` (S1.6) these are the classical notions.
- *Specializations.* `D.archimedeanPair C` (module
  `Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`) is a pair on the non-compact
  `K_∞`; the bridge S1.9 compares its `IsGKModule` with that of `R.harishChandraPair` on
  `K_∞ ∩ K` for modules with a character of `A_G(ℝ)⁰`. `harrisUnitaryPair n Unit ()` is
  the pair of the `U(n-1,1)` instance; the Library's `IsGKSubmodule` and
  `realStandardRep`, `realStandardLie` for `GL_n(ℝ)` are the `GL_n(ℝ)` instance.

### 2.3 Admissibility, `K`-finite vectors, Harish-Chandra modules, infinitesimal characters

- *Definitions.* `π` is admissible if every irreducible representation of `K` occurs with
  finite multiplicity. The `K`-finite vectors `V_K` are the vectors whose `K`-orbit spans
  a finite-dimensional space. The space of the Harish-Chandra module of `π` is
  `V_K ∩ V^∞`, and for admissible `π` it is all of `V_K` (S2.3).
  `π` has infinitesimal character
  `χ : Z(𝔤_ℂ) → ℂ` if `z` acts by `χ(z)` on the Harish-Chandra module.
- *Source.* Borel–Wallach 2000, 0.2.4–0.2.6, printed pp. 3–4 (admissibility, `V_K`,
  the equality `V_K ∩ V^∞ = V_K` for admissible `V`, the associated `(𝔤, K)`-module
  and infinitesimal character); Knapp 1986, §VIII.2, printed p. 205
  (multiplicities `n_τ`, Theorem 8.1: `n_τ ≤ dim τ` for irreducible unitary `π`) and
  §VIII.6, printed p. 223 (infinitesimal character).
- *Lean.* For Hilbert and Banach carriers, `Langlands.Archimedean.IsAdmissible π K`
  (module `…Archimedean.SmoothVectors`) specializes the locally convex formulation
  `IsAdmissibleLC π K` of §2.1 (S2.0). The normed-carrier construction
  `kFiniteSmoothVectors` is in `…Archimedean.StandardModule`, and
  `Langlands.Archimedean.HasInfinitesimalCharacter` is in
  `…Archimedean.RealGenericLargeReduction`.
- *D4.3.* In `…RealReductive.HarishChandraModule`, let `ρ_π` be the linear representation
  underlying `π.action` for `π : FrechetRepresentation G`. Then `harishChandraSpace R π`
  is the submodule `Langlands.Archimedean.kFiniteVectors ρ_π R.maximalCompact ⊓
  smoothVectorsFrechet R π`. `IsHarishChandraModuleOf R π ρ dπ` says that on this space
  `ρ(k)` agrees with `π(k)` for every `k : K`, `dπ(1 ⊗ X)` agrees with
  `lieDerivativeFrechet R π X` for every `X : R.lieAlgebra`, and
  `R.IsGKModule ρ dπ` holds. The first two conditions determine the actions on the
  subspace, since the `1 ⊗ X` span `𝔤_ℂ` over `ℂ`. A Hilbert representation enters
  through `HilbertRepresentation.toFrechet`.
- *Statements.* `HarishChandraModuleExistsStatement` (S2.12) asserts existence of
  `(ρ, dπ)` for every Fréchet `π`. Existence requires proving that the group action
  and differentiation preserve `V_K ∩ V^∞`, that differentiation gives a Lie algebra
  action, and that the pair satisfies the module axioms. Statements about the
  Harish-Chandra module of `π` quantify over the `(ρ, dπ)` satisfying
  `IsHarishChandraModuleOf R π ρ dπ`. S2.3 asserts `V_K ⊆ V^∞` for admissible `π`
  (Borel–Wallach 0.2.4) and compares irreducibility. In S2.4 an irreducible admissible
  `π` has a central character, and under `IsInnerType` an infinitesimal character
  (Borel–Wallach 0.2.5 and 0.2.7). In general, the scalar action applies to the
  `Ad(G)`-invariants of `Z(𝔤_ℂ)` (§1.7).
- *Overlap.* For actual `GL_(r+1)(ℝ)` the Library already has the Harish-Chandra module
  of an irreducible admissible Hilbert representation:
  `Langlands.Archimedean.RealSmoothHilbertHarishChandraModuleStatement` (module
  `Langlands.Representation.Archimedean.SmoothHarishChandraModuleStatement`) asks, for a
  jointly continuous, topologically irreducible, `O(r+1)`-admissible representation
  (`IsIrreducibleAdmissibleHilbertRepresentation`), for an algebraically irreducible
  admissible `(𝔤𝔩_(r+1)(ℝ), O(r+1))`-module structure on the compact-finite smooth
  vectors `smoothHilbertKFinite`, with the actual orthogonal action and the genuine
  derivatives (`IsRealGKModule`, `IsIrreducibleGKModule`, `IsAdmissibleGKModule`,
  `IsSmoothGKIntertwiner`), and
  `Langlands.Archimedean.realSmoothHilbertHarishChandraModule` (module
  `…Archimedean.SmoothHarishChandraModuleProof`) proves it. This gives the corresponding
  existence result for the general linear construction of `V_K ∩ V^∞`, together with
  algebraic irreducibility and admissibility. The bridge S2.9 identifies the two modules
  and transfers the irreducibility conclusion to the `GL_n(ℝ)` instance of S2.3.
- *Specializations.* `RealRepresentation.admissible`, `.lie`, `.isGKModule` give the
  Harish-Chandra module of the similitude instance through S1.9;
  `HasDualInfinitesimalCharacter` (module `Langlands.Shimura.PEL.HarrisKottwitzRealTests`)
  is "infinitesimal character equal to that of `ξ^∨`";
  `HasInfinitesimalCharacterOfWeight` (module
  `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`) is the same for `GL_n(ℂ)`.

### 2.4 Integrated operators, trace class and characters

- *Definitions.* For a Hilbert representation `π`, a subgroup `H` (in practice `⁰G`)
  with a Haar measure `μ` and `f : G → ℂ`, `T = π(f)` is the operator with
  `T x = ∫_H f(h) π(h) x dμ(h)`, the integrand Bochner integrable for every `x`; `π`
  has trace `c` at `f` if `T` is trace class with trace `c`. The (global) character of
  `π` is the ordinary distribution `Θ_π : f ↦ tr π(f)` on `C_c^∞(G)`, with `H = G` and a
  Haar measure of `G`, as in Knapp. For `π` with `A_G`-character `χ⁻¹` the *slice
  character* `f ↦ tr π(f)` on `C_c^∞(G, χ)`, with `H = ⁰G`, is its covariant form: under
  inner type each determines the other, through `Θ_π(f) = tr π(f^χ)` (S1.5′). Statements
  that compare representations with different split characters use `Θ_π`. The slice
  characters for different `χ` live on different spaces, and the restriction of S1.5
  identifies those spaces only for one fixed `χ`. For `GL₁(ℂ)`, the trivial
  representation and `z ↦ exp(i log |z|)` restrict to the same representation of
  `⁰G = U(1)`, while their ordinary characters differ.
- *Source.* Knapp 1986, §X.1, printed pp. 333–334 (trace class, Lemma 10.1, global
  character, Theorem 10.2: every admissible `π` with `n_τ ≤ C dim τ`, in particular every
  irreducible unitary `π`, has a global character) and printed p. 336 (Theorem 10.6,
  linear independence of characters); Kottwitz 1992, §4, (4.1), printed p. 660, for the
  integral over `G/A_G`.
- *Lean.* `HasIntegratedOperator π H μ f T`, `HasTraceOn π H μ f c`, and the bounded
  operator `integratedOperator π μ f` for `f ∈ C_c^∞(G, χ)`, module
  `…RealReductive.IntegratedOperator`; `HasGlobalCharacter`, `character` (on
  `C_c^∞(G)`) and `sliceCharacter` (on `C_c^∞(G, χ)`), module
  `…RealReductive.Character`. Trace class and trace reuse
  `Langlands.Analysis.OperatorIdeals.IsTraceClass` (module
  `Langlands.Analysis.OperatorIdeals`) and `operatorTrace` (module
  `Langlands.Analysis.OperatorTrace`) unchanged. Statements: S2.5 (Knapp Theorem 10.2),
  S2.6 (uniqueness of the trace, generalizing
  `Langlands.Shimura.KottwitzReal.RealRepresentation.hasTrace_unique`, module
  `Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace`), S2.7 (Knapp Theorem 10.6).
- *Overlap.* `Langlands.Shimura.KottwitzReal.RealRepresentation.HasTrace` is
  `HasTraceOn` with `H = normOne σ` by definition (§7);
  `RealRepresentation.integratedTestFunction` (module
  `Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction`) is `integratedOperator` for
  the similitude instance; `Langlands.Shimura.ClozelRealPlace.HasTrace action μ f B t`
  is the twisted version `tr(π(f) B)` (an optional argument `B` of `HasTraceOn`);
  `Langlands.Shimura.KottwitzReal.isTraceClass_integratedTestFunction_of_isFiniteVector`
  (module `Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace`) is the `K`-finite case of
  S2.5 for the similitude group.
- *Specializations.* `GL_n(ℝ)`, `GL_n(ℂ)`: `H = {|det| = 1}`; similitude: `H = G₁`.

### 2.5 Parabolic subgroups, Langlands decomposition, normalized induction

- *Definitions*, for every `R`. A parabolic pair `(P, A)`: `P` a parabolic subgroup (the
  normalizer of a parabolic subalgebra `𝔭 = 𝔩 ⊕ 𝔫` with `θ`-stable Levi factor `𝔩`),
  `A = exp 𝔞` with `𝔞` the split part `𝔷(𝔩) ∩ 𝔭` of the centre of `𝔩`, `N = exp 𝔫`, and
  `M = ⁰(Z_G(A))`. `P` is cuspidal if `M` has a compact Cartan subgroup (a Cartan
  subalgebra of `𝔪` contained in `𝔨`), a condition on the structure alone; that this is
  equivalent to `M` having discrete series is a theorem (S6.1, applied to `MA`).
  The *induction subgroup* is `P_A = Z_G(A) N`. This is Wallach's parabolic subgroup
  `P_F = M_F N_F`, where his `M_F` is the centralizer of `𝔞_F` (Wallach 1988,
  2.2.6–2.2.7, printed pp. 50–51). `Z_G(A)` normalizes `N`, and `M × A × N → P_A`,
  `(m, a, n) ↦ man`, is a homeomorphism for every `R` (S5.1). So `P_A = MAN` is a
  closed subgroup of `P`. Normalized induction `Ind_{P_A}^G(σ ⊗ e^ν ⊗ 1)` is defined
  for a Hilbert representation `σ` of `M` and `ν ∈ 𝔞_ℂ^*`. It is written `Ind_P^G` and
  `normalizedInduction P σ ν`, since the pair `(P, A)` determines `P_A`. Its space
  consists of the functions with `F(g man) = a^{-(ν+ρ_P)} σ(m)⁻¹ F(g)` for `m ∈ M`,
  `a ∈ A`, `n ∈ N` that are square integrable on `K`. In its compact picture on `K`
  the space does not depend on `ν`. These definitions make sense for every `R`. The
  inducing subgroup is `P_A`, as in Knapp 1986, §VII.1, printed p. 168, (7.2), which
  induces from `MAN`. It is not the normalizer `P`: the two agree under inner type
  (S5.1′) and differ without it. For the group of §1.7, `P = G`, `N = 1` and
  `ρ_P = 0`, while `P_A` is the diagonal subgroup, of index two. So at `ν = 0` the
  induction of the trivial representation from `P_A` is the two-dimensional space of
  functions on `G/P_A`. Induction from `P = G` would give the one-dimensional trivial
  representation.
- *Scope of the Langlands decomposition.* `P_A = P`, that is `P = MAN` with
  `MA = Z_G(A) = P ∩ θ(P)`, holds under `IsInnerType` (S5.1′). This is the setting of
  Harish-Chandra's class in Clozel–Delorme 1990, §1.2, printed p. 197. It fails without
  that hypothesis. For the group of §1.7, `𝔤` is abelian and is itself parabolic, so
  `P = G` and `N = 1`, while `A` is the positive diagonal subgroup and `Z_G(A)` is the
  diagonal subgroup, which does not contain `J`; so `P_A = MAN ≠ P`. Induction from
  `P_A` is defined for every `R`. The induction statements that use `P_A = P` or the
  structure theory of inner type (S5.2–S5.5, WP7–WP9) carry scope *inner type* or
  narrower.
- *Source.* Knapp 1986, §V.5, printed pp. 132–133 (parabolic subgroups, Langlands
  decomposition (5.7), Proposition 5.23), §VII.1, printed pp. 167–169 (induced, compact
  and noncompact pictures), §VII.2, printed pp. 169–171 (unitarity for imaginary `ν`,
  continuity, double induction (7.5)); Wallach 1988, §2.2 (parabolic pairs, from 2.2.1, p. 48) and 2.1.6–
  2.1.8, printed pp. 44–46 (minimal parabolic, Iwasawa decomposition);
  Clozel–Delorme 1990, §1.2–1.3, printed pp. 197–198 (Levi components `M = ⁰M A`, the
  smooth induced space `I_P^∞(δ, ν)`, its `K`-finite subspace `I_P(δ, ν)` and Hilbert
  completion `I_P^2(δ, ν)`, and their compact models `I_M^G(δ)^∞`, `I_M^G(δ)`,
  `I_M^G(δ)^2`).
- *Lean.* `ParabolicPair R` with the subgroups `Z_G(A)` (`ParabolicPair.leviSubgroup`)
  and `M` (`ParabolicPair.zeroLeviSubgroup`), module `…RealReductive.Parabolic`; the
  subgroups `A = exp 𝔞` (`ParabolicPair.splitSubgroup`) and `N`
  (`ParabolicPair.nilradicalSubgroup`, generated by `exp Y`, `Y ∈ 𝔤 ∩ 𝔫`), the parabolic
  subalgebra `𝔭 = 𝔤₀ ⊕ 𝔫` (`ParabolicPair.parabolicSubalgebra`, with `𝔤₀ =
  P.rootSpace 0 = 𝔷_𝔤(𝔞)`) and the parabolic subgroup `P`, the normalizer of `𝔭` under
  `R.ad` (`ParabolicPair.parabolicSubgroup`), module `…RealReductive.ParabolicSubgroups`;
  `P_A` is the subgroup `P.leviSubgroup ⊔ P.nilradicalSubgroup`; the hulls of `Z_G(A)` and
  `M` and the statement S5.1, module `…RealReductive.CentralizerRealReductiveStatement`
  (names in WP6, S5.1); the induction subgroup `ParabolicPair.inductionSubgroup`
  (`P_A = Z_G(A) N`), the Lie algebra `ParabolicPair.zeroLeviLieAlgebra` (`𝔪`) and
  `ParabolicPair.IsCuspidal`, module `…RealReductive.Levi`; the constructors
  `ParabolicPair.leviGroup` and `ParabolicPair.zeroLevi` (the real reductive groups
  `Z_G(A)` and `M`), module `…RealReductive.LeviGroup`, because their fields come from the
  proof of S5.1; the equality `ParabolicPair.langlandsDecomposition hR`
  of `P_A` and `P` under `hR : R.IsInnerType` (S5.1′); the smooth vectors
  `normalizedInductionSmooth`, the space `normalizedInductionSpace`, the left translation
  action `normalizedInductionTranslation`, the compact picture
  `normalizedInductionCompact` and the statement `NormalizedInductionStatement`, module
  `…RealReductive.Induction`; the jointly continuous extension `normalizedInductionRep` of
  the translation action, module `…RealReductive.InductionRepresentation`;
  `normalizedInduction P σ ν : HilbertRepresentation G`, with space
  `normalizedInductionSpace` and action `normalizedInductionRep`, module
  `…RealReductive.InducedRepresentation` (D6.2); the isometric equivalence
  `normalizedInductionCompactEquiv` with the compact picture, built from the proof of
  `NormalizedInductionStatement`, module `…RealReductive.InductionCompactPicture`.
- *Overlap.* The p-adic shape is
  `Langlands.Aubert.General.leviNormalizedInductionFunctor` and
  `Langlands.Aubert.General.normalizedJacquetFunctor` (module
  `Langlands.Representation.Aubert.General.Parabolic`), on smooth representations
  (`Langlands.SmoothRep`, module `Langlands.Representation.Category.Basic`); the real
  theory follows its statements (transitivity, unitarity, induction in stages) but not
  its carrier, since real induced representations are Hilbert or Fréchet spaces.
  Group-scheme parabolics (`Langlands.GroupScheme.IsParabolicSubgroup`, module
  `Langlands.GroupScheme.Absolute.Borel`) and the
  archimedean Iwasawa statement
  `Langlands.Global.InfinitePlaceGroupPoints.LeviCompatibleIwasawaStatement` (module
  `Langlands.Global.InfinitePlaceLeviIwasawaStatement`) are bridged, not reused: they
  concern `G(F_v)` for a number field `F`.
- *Specializations.* `GL_n(F)`: block upper-triangular parabolics, `M` the block
  diagonal matrices with `|det| = 1` blocks; induction from the minimal parabolic is
  `Langlands.Archimedean.principalSeries`, from block parabolics with blocks of size
  `≤ 2` (real) or `1` (complex) the Library's `realStandardModule` and its complex
  analogue (bridge S5.6). Similitude group with `n ≥ 2` and signature `(n-1,1)` at one
  place: the proper cuspidal parabolics are the minimal ones, `M A` with `M` compact
  modulo centre (§6).

### 2.6 Tempered representations and discrete series

- *Definitions.* An irreducible unitary `π` is tempered if its `K`-finite matrix
  coefficients satisfy `|⟨π(g)φ, ψ⟩| ≤ c Ξ(g) (1 + σ(g))^r` on `⁰G`; equivalently (S2.8)
  its `K`-finite coefficients lie in `L^{2+ε}(⁰G)` for every `ε > 0`. It is in the
  discrete series (square integrable modulo the centre) if its coefficients lie in
  `L²(⁰G)`. For `π` unitary on all of `G` this is the classical condition, square
  integrability of the absolute values of the coefficients on `G/Z`; S6.5 gives the
  comparison, through the compact centre of `⁰G`.
- *Source.* Knapp 1986, §VII.11, printed p. 198 (definition through `Ξ` and property (1):
  tempered coefficients are in `L^{2+ε}`), §VIII.14, printed pp. 258–266 (Theorem 8.51:
  `L²` criterion; Theorem 8.53, the converse announced on p. 198); Borel–Wallach 2000,
  0.2.8, printed p. 4 (the classical discrete series: irreducible unitary
  representations of `G` with coefficients square integrable on `G/C(G)`, `C(G)` the
  centre; compared with the slice form in S6.5); Wallach 1988, 1.8.2, printed
  p. 39 (square integrable modulo the centre with central character).
- *Lean.* `IsTempered R π μ`, `IsDiscreteSeries R π μ`, `HasLpCoefficients R π μ p`,
  module `…RealReductive.Tempered`, on `⁰G` with a Haar measure `μ`, in the form of the
  Library's similitude definitions (unitarity on `⁰G`, `L^p` coefficients of `K`-finite
  vectors for all `p > 2`, resp. `p = 2`). The `Ξ`-form is a separate definition
  `IsTemperedXi` with `Ξ` Harish-Chandra's spherical function, and S2.8 is the
  equivalence for irreducible admissible `π`. Since unitarity is asked only on `⁰G`, the
  class contains twists by positive characters of `G` trivial on `⁰G` (for `GL₁(ℝ)`,
  `x ↦ |x|`); the embedding S6.2 is stated for the globally unitary members and
  reaches the others by factoring off that character.
- *Compact Cartan subgroups, parameters and limits.* D7.1′–D7.1‴ define the identity
  component as a real reductive group, the compact Cartan subgroup (the centralizer, in
  the identity component, of a Cartan subalgebra contained in `𝔨`), the roots and
  Harish-Chandra parameters, the infinitesimal character of a parameter and the discrete
  series of a parameter. The last is defined by Harish-Chandra's character on the
  regular elements of the compact Cartan subgroup. D4.3′ is Zuckerman's tensoring functor on
  `(𝔤, K)`-modules, and D7.2 defines the limits of discrete series with it, up to
  infinitesimal equivalence.
- *Overlap.* Generalizes `Langlands.Shimura.KottwitzReal.RealRepresentation.IsTempered`,
  `IsDiscreteSeries`, `HasLpCoefficients`, `IsUnitaryOnNormOne` and
  `Langlands.Shimura.KottwitzReal.RealRepresentation.isTempered_of_isDiscreteSeries`
  (module `Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace`). The p-adic counterparts
  are `Langlands.IsSquareIntegrableModCenter` (module
  `Langlands.Representation.MatrixCoefficient.ModuloCenter`),
  `Langlands.IsEssentiallySquareIntegrableModCenter` (module
  `Langlands.Representation.Classification.Essential`),
  `Langlands.Aubert.General.RepresentedParabolic.IsNormalizedExponentTempered` (module
  `Langlands.Representation.Exponents.ArbitraryParabolicTempered`); the real theory
  reuses their shape (coefficients modulo the centre) and the weights of
  `Langlands.HarishChandraSchwartz.weight`, `nu` (module
  `Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic`, stated for arbitrary weights)
  for the `Ξ`-form. The comparison with the similitude instance goes through S1.9.
  There `⁰G = normOne σ`, so `IsUnitaryOnNormOne` is the slice unitarity of D7.1. The
  Library's `HasLpCoefficients` quantifies over `P.finitePart`, the `K_∞`-finite
  vectors, while D7.1 uses `K`-finite vectors, and `K_∞ ≠ K ∩ K_∞` in general (a
  positive scalar `r ≠ 1` lies in `K_∞`, but `θ(r) = r⁻¹`). For a representation with a
  character of `A_G(ℝ)⁰`, S1.9 makes the two submodules equal. With it,
  `HasLpCoefficients`, `IsTempered` and `IsDiscreteSeries` agree with D7.1 on `⁰G`
  with the same Haar measure. The comparison of `HasTrace` is the separate definitional
  one of §7.
- *Specializations.* Discrete series exist iff `rank G = rank K` modulo the centre
  (Borel–Wallach 2000, II.5.1, printed p. 40, citing Harish-Chandra; Harish-Chandra
  1966, Theorem 16, printed p. 96, for the parametrization of a connected group): none
  for `GL_n(ℝ)` with `n ≥ 3` and `GL_n(ℂ)` with `n ≥ 2`; for the connected group
  `U(n-1,1)` they exist and are parametrized by Harish-Chandra parameters modulo `W_K`
  (S6.1′). For the similitude group they exist (S6.1); its slice `normOne σ` need not be
  connected, so the parametrization needs component data, and the Harris consumers use
  Kottwitz's count (S10.2′) instead.

### 2.7 The Langlands classification

- *Statement.* For a parabolic pair `(P, A)`, an irreducible tempered `σ` of `M` and
  `ν ∈ 𝔞_ℂ^*` with `Re ν` in the open positive chamber, the Harish-Chandra module of
  `Ind_P^G(σ ⊗ e^ν ⊗ 1)` has a largest proper submodule, the kernel of the Langlands
  intertwining operator. The quotient `J(P, σ, ν)` by it is the unique irreducible
  quotient. `J(P, σ, ν) ≅ J(P', σ', ν')` iff the data are `K`-conjugate, and every
  irreducible admissible representation is infinitesimally equivalent to some
  `J(P, σ, ν)`.
- *Source.* Knapp 1986, Theorem 8.54, printed p. 267 (§VIII.15, printed pp. 266–267);
  Langlands 1973 (UBC version), printed p. 52 (the construction of the quotient
  `J(V) = I₀(V)/I₁(V)` and Lemma 3.13, irreducibility of `J_ρ`), Lemma 3.14, printed
  pp. 52–53 (disjointness), Lemma 4.2, printed p. 58 (exhaustion); Borel–Wallach 2000,
  IV.4.5–4.6, printed p. 85 (every proper invariant subspace lies in `Ker j(ν)`), and
  IV.3–IV.4, printed pp. 81–86.
- *Lean.* `IsLanglandsData R P σ ν`, the predicate `IsLanglandsQuotient R P σ ν π`, the
  chosen `langlandsQuotient` (defined after the existence statement, D8.2), and the statements
  `LanglandsQuotientUniqueStatement`, `LanglandsQuotientInjectiveStatement`,
  `LanglandsQuotientExhaustiveStatement` and their conjunction
  `LanglandsClassificationStatement`, module `…RealReductive.LanglandsClassification`,
  stated for Harish-Chandra modules and, through S2.3, for Hilbert representations up to
  infinitesimal equivalence.
- *Overlap.* The p-adic shape is
  `Langlands.Aubert.General.RepresentedParabolic.IsLanglandsTriplet` (module
  `Langlands.Representation.LanglandsClassification.LanglandsTriplet`) and the three
  statements of the same names in module
  `Langlands.Representation.LanglandsClassification.LanglandsClassificationStatement`
  (Renard VII.4.2). The real names are distinct declarations in the real namespace,
  stated in parallel.
- *Specializations, through a comparison.* `GL_n(ℝ)`:
  `RealStandardLanglandsQuotientStatement` (module
  `Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction`); `GL_n(ℂ)`:
  `ComplexStandardLanglandsQuotientStatement` (module
  `…Archimedean.ComplexLargeStandardIrreducibleReduction`). These are not literal
  instances of the open-chamber statement. Their hypotheses are the *weak* orders
  `IsRealLanglandsOrdered` (module `…Archimedean.RealGenericParameterReduction`) and
  `IsComplexLanglandsOrdered` (module `…Archimedean.ComplexGenericParameterReduction`):
  the real parts of the block exponents do not increase, and ties are allowed. They are
  stated for the standard module of the finer block parabolic, and the real statement
  allows induction blocks of weight zero, which S5.6 (b) does not cover. The comparison
  S7.2 first replaces each such block by its two character blocks (S5.6 (c),
  `realBlockExpand`), which changes neither the module nor its actions. It then passes
  to the coarser Levi of the tie classes. There the exponent on each split factor is
  the full complex central exponent of its class, the rank-weighted mean of the block
  exponents, whose real part puts it in the open chamber. The inducing representation
  is the restriction of the class standard modules to the zero Levi, irreducible and
  tempered by the GL theorems `realTemperedStandardIrreducible` and
  `complexTemperedStandardIrreducible`. Only then does S7.1 apply, and its largest
  proper submodule is the submodule that the GL statements assert. The Library's own
  proofs already pass through these tie classes (S7.2). Similitude group: `P` is `G` or
  a minimal parabolic (§6).

### 2.8 Standard modules and the expansion of irreducible characters

- *Definitions and statement.* A standard module is `Ind_P^G(σ ⊗ e^ν ⊗ 1)` with `σ`
  irreducible tempered and `Re ν` in the closed positive chamber. A Langlands quotient
  is attached to it only when `Re ν` lies in the *open* positive chamber of `P`
  (D8.1, S7.1; Knapp 1986, §VIII.15, printed p. 267). On a wall the quotient need not
  be unique: at `ν = 0` the odd principal series of `SL₂(ℝ)`, induced from the sign
  character of `M = {±1}`, is the direct sum of the two inequivalent limits of discrete
  series `D₁⁺` and `D₁⁻`, and both are irreducible quotients (Knapp 1986, §II.5,
  printed p. 36, and Proposition 2.7). In general, induction in stages rewrites a
  closed-chamber standard module as one induced from the larger parabolic `P' ⊇ P` on
  whose split component `Re ν` is in the open chamber, with inducing representation the
  unitary induction of `σ` across the walls. That inducing representation is a finite
  sum of irreducible tempered representations (S5.4, scope *connected real points*), and
  S7.1 gives one Langlands quotient for each summand. For `GL_n(ℝ)` and `GL_n(ℂ)` the
  sum has one term (`realTemperedStandardIrreducible`,
  `complexTemperedStandardIrreducible`), so the weakly ordered GL standard modules keep
  a largest proper submodule; S7.2 makes this comparison with the tie classes as the
  walls. A basic representation
  `π_{δ,ν}` is induced from a cuspidal parabolic, `δ` an *irreducible* discrete series
  (D7.1 with irreducibility and admissibility, D7.2) or a nondegenerate limit of
  discrete series of `M` and `ν ∈ 𝔞_ℂ^*` an *arbitrary complex*
  exponent. Its specializations at imaginary `ν` are unitary and are finite sums of
  tempered representations (S5.4, S6.2); at other `ν` a basic representation is in
  general neither unitary nor tempered, and the expansion below needs these. The statement is
  *integral generation*: the classes of basic representations generate over `ℤ` the
  Grothendieck group `R(G)` of Harish-Chandra modules of finite length, and every
  irreducible `π` is an integral combination `∑ n(δ,ν) π_{δ,ν}` of basic representations
  all having the infinitesimal character of `π` (scope *connected real points*, §1.7).
  No triangularity and no independence is asserted for the family of basic
  representations: it can have nontrivial relations, though it need not (for `U(1)`
  only `P = G` occurs, and the basic classes are the irreducible characters, a basis of
  the Grothendieck group). Clozel–Delorme 1990 (printed p. 194,
  relation (*), and Theorem 1 (b)(iv), printed p. 195) give the relations
  `ind(δ ⊗ e^ν ⊗ 1) = ⊕_l ind(δ_l ⊗ e^ν ⊗ 1)` between inductions of limits of discrete
  series from nested Levi subgroups and the corresponding trace relations, and the
  traces of basic representations are equal for `G`-conjugate data.
- *Source.* Clozel–Delorme 1990, introduction, printed p. 194 (basic representations
  and relation (*)), Theorem 1, printed p. 195, and §5.2, printed p. 212 (the theorem of
  Harish-Chandra and Zuckerman: `R(G)` is generated over `ℤ` by basic representations,
  for compact centre, and the basic representations in the expansion of an irreducible
  `π` have its infinitesimal character). Clozel–Delorme cite for it unpublished notes of
  Vogan, which are not in the shared literature, under the reference
  "[25], proposition 6.6.7". The published Vogan 1981, Proposition 6.6.7, printed
  pp. 415–416, with Definition 6.6.4, printed p. 413, gives the unitriangular
  formulas in a different family: the refined standard characters `Θ(γ)(π)` of the
  summands `X(γ)(π)` of the standard representations, indexed by character data `γ`
  and lowest `K`-types `π ∈ A(γ)` and ordered by the lambda-norm; part (c) writes each
  irreducible character `Θ̄(γ)(π)` as `Θ(γ)(π) + ∑ m_j Θ(γ_j)(π_j)` with integers `m_j`
  and `‖γ_j‖ > ‖γ‖`, all with one infinitesimal character (Lemma 6.6.6 (a)). Integral
  generation by basic representations follows from part (c) because every
  `X(γ)(π)` is a basic representation at an arbitrary complex exponent (S8.0). Vogan's
  induced representations have the right covariance of §2.5 (Vogan 1981, Definition
  4.1.3, printed p. 138). `X(γ)(π)` is induced from the parabolic `P^ℓ = M^ℓA^ℓN^ℓ`
  *defined by `−Re ν`*, on whose roots `Re ν^ℓ` is strictly negative. The inducing
  representation is an irreducible tempered summand `δ^ℓ_i` of a unitary induced
  representation of the zero slice `M^ℓ`, and `X(γ)(π)` has a unique irreducible
  *subrepresentation*, the Langlands subrepresentation (Vogan 1981,
  Definition 6.6.13 and Theorems 6.6.14–6.6.15, printed pp. 419–421). So these are not
  the standard modules defined above, which have `Re ν` in the closed positive chamber
  and, in the open chamber, a Langlands *quotient*. Extended trivially across `A^ℓ`,
  `δ^ℓ_i` is a globally
  unitary tempered representation of the Levi group `M^ℓA^ℓ`, hence a basic
  representation of it at an imaginary exponent `iy'` (Clozel–Delorme 1990, §2.1,
  printed p. 198, after Knapp–Zuckerman; S6.2 (a), applied to the Levi group, which has
  connected real points, not to its slice `M^ℓ`), induced from a cuspidal parabolic
  subgroup of the Levi group with split component `A' ⊇ A^ℓ`. Twisting by `e^{ν^ℓ}`
  and induction in stages give `X(γ)(π) = π_{δ', λ}` from a cuspidal parabolic subgroup
  of `G` with split component `A'`, at the complex exponent `λ` that is imaginary on
  `𝔞' ∩ 𝔪^ℓ` and equal to `ν^ℓ` on `𝔞^ℓ`. For a non-compact centre the statement for `G`
  follows from Vogan's, which does not assume a compact centre; Vogan's groups include
  the real points of reductive groups (Example 0.1.4 (c), printed p. 3).
- *Lean.* The predicates `IsLimitOfDiscreteSeries`, `IsNondegenerateLimit` and
  `IsFineLimit`, module `…RealReductive.LimitOfDiscreteSeries`; the predicates
  `IsBasicData`, and `IsFineBasicData` for Knapp–Zuckerman's finer data, which index
  Clozel–Delorme's Theorem 1, module `…RealReductive.BasicRepresentation`, and
  `basicRepresentation`, module `…RealReductive.InducedBasicRepresentation` (D7.2,
  defined before the tempered embedding S6.2, which uses it; S6.2′ passes from basic to
  fine data);
  `standardModule`, `grothendieckGroup R` (free abelian group on irreducible
  Harish-Chandra modules modulo composition series), `CharacterExpansionStatement`,
  module `…RealReductive.StandardModules`; `CharacterExpansionTraceStatement` (S8.2),
  the expansion in the block of a central character with one choice of terms for the
  identity in `grothendieckGroup R` and the trace identity, for `C_c^∞(G, χ)` and
  Hilbert realizations; `KTypeMultiplicityStatement` (S8.6, module
  `…RealReductive.KTypeMultiplicityStatement`), the `K`-type multiplicities as
  homomorphisms on `grothendieckGroup R`.
- *Overlap.* p-adic standard modules of `GL_n` appear in
  `Langlands.PadicField.TopologicalData.TemperedLanglandsDatum.standardModuleEquivRankOne`
  (module `Langlands.Representation.Classification.RankOneLanglandsStandardModule`); the
  Library has no general p-adic expansion statement to follow.
- *Specializations.* For the similitude group (real rank one modulo the centre, §6) the
  cuspidal parabolic pairs are `(G, A_G)` and the minimal ones, and the basic data
  `(P, δ, ν)` of D7.2 fall into two branches. In the definition `ν ∈ 𝔞_ℂ^*` is
  arbitrary; at a prescribed split character, as in §5.2, its `𝔞_G`-part is fixed.
  *Branch `P = G`:* `A = A_G`, `M = ⁰G` and `N = 1`; `δ` is a discrete series *or a
  nondegenerate limit of discrete series* of the compact-centre slice `⁰G` (D7.2), and
  `ν ∈ 𝔞_{G,ℂ}^*` is the exponent of the prescribed split character. Since
  `𝔞^* ∩ 𝔞_G^⊥ = 0`, this branch has no free parameter, and `π_{δ,ν}` is `δ` extended
  to `G = ⁰G × A_G` (S1.4) by that character. The limits are not excluded: the basic
  family of Clozel–Delorme 1990 (introduction, p. 194) contains them, and by Knapp
  1986, Theorem 12.26, p. 460, a limit parameter of `⁰G` that is singular only along
  noncompact simple roots gives a nonzero irreducible tempered limit (D7.2). *Minimal branch:* `M` is compact, `δ` is any irreducible
  representation of `M` (every one is a discrete series of the compact group `M`), and
  `ν ∈ 𝔞_{min,ℂ}^*` has its `𝔞_G`-part fixed by the split character, leaving one free
  coordinate (§6). For `GL_n(ℝ)` the
  basic representations with discrete-series blocks are, through S5.6 (b), the
  representations `realStandardModule n ds` whose induction blocks have nonzero weight,
  with arbitrary complex exponents `t_j`. By S5.6 (c) an induction block of weight zero
  gives the same module as its two character blocks, so every `realStandardModule n ds`
  is among them. For `GL_n(ℂ)` they are the principal series of arbitrary characters
  (S5.6 (a)). The tempered ones that are unitary on all of `G` are the specializations
  with imaginary exponents. D7.1, used by the Harris bridge, asks for unitarity only on
  `⁰G`. In that slice convention a common real determinant twist `|det|^x` is also
  allowed: the exponents are imaginary up to one common real part `x`, as in S6.2 (b)
  (for `GL₁(ℝ)`, `x ↦ |x|` is tempered in the sense of D7.1). Among the `realStandardModule
  n ds`, the standard modules defined above are those with
  `IsRealLanglandsOrdered ds` (non-increasing real parts, the closed chamber of the
  block parabolic); their unique Langlands quotient comes from the tie classes, S7.2.
  Vogan's refined standard
  modules (Langlands subrepresentation, S8.0) are, for blocks of size one and two,
  `realStandardModule n ds` with non-decreasing real parts, the reverse order; here each
  `δ^ℓ` of S8.0 has a single summand. S5.4 gives only a finite sum; the single summand
  is the GL-specific theorem `realTemperedStandardIrreducible :
  RealTemperedStandardIrreducibleStatement` of the Library, as in S7.2.

### 2.9 Holomorphy of the traces of induced representations

- *Statement.* For a parabolic pair `(P, A)`, an irreducible unitary representation `σ`
  of `M` (the inducing data of the basic representations, which D7.2 requires to be
  unitary on all of `M` in their given norms; S9.1 makes no statement for other `σ`), and *every* smooth `f` in `C_c^∞(G)` (resp. in `C_c^∞(G, χ)`, with `ν`
  restricted to an affine translate of `𝔞_G^⊥` fixed by `χ`; no `K`-finiteness),
  `ν ↦ tr Ind_P^G(σ ⊗ e^ν ⊗ 1)(f)` is entire. The proof works in the compact picture,
  where all these representations act on one space `Ind_{K∩M}^K σ` with the same
  `K`-action, and `π_ν(g)` is the unitary operator `π_0(g)`, which contains
  `σ(μ(g⁻¹k))⁻¹` on the `M`-component, followed by multiplication by
  `k ↦ e^{-ν(H_P(g⁻¹k))}`. Their matrix coefficients are entire in `ν` and locally
  bounded. A fixed `z ∈ Z(𝔨_ℂ)` (Harish-Chandra's choice) acts on the `K⁰`-types by
  scalars whose inverses define a trace-class operator `T_z`, the same for all `ν`.
  Then `π_ν(f) = T_z π_ν(zf)`, so `π_ν(f)` is trace class with locally bounded trace
  norm (trace class at each `ν` is also S5.2 with S2.5), and the trace is a locally
  uniformly convergent series, over the `K⁰`-types, of entire functions. No character of
  `σ` enters, so the argument needs no local integrability of characters on `M`.
- *Source.* Knapp 1986, proof of Theorem 10.2, (10.1)–(10.2) and Lemmas 10.3–10.4,
  printed pp. 334–335 (the element of `Z(𝔨_ℂ)` and the summability), and §VII.1,
  printed pp. 167–169 (the compact picture, with the action displayed after (7.3a),
  printed p. 169). The induced character formula `Θ_{σ,ν}(f) = (e^ν ⊗ χ_σ)(f^{(S)})` of §X.3,
  (10.20)–(10.23), printed pp. 347–349, gives the same conclusion where it applies, but
  it assumes a locally integrable character of the inducing representation and a
  connected linear semisimple `G` (printed p. 347), and is not used. Clozel–Delorme
  1990, Theorem 1 (a), (b)(ii), printed p. 195, and §5.1, printed pp. 211–212
  (Theorem 1′), give the stronger Paley–Wiener conclusion, but only
  on the bi-`K`-finite space `C_c^∞(G, K)`; they are not used for the entire dependence
  on a general smooth test function, which the consumer of §5.2 requires.
- *Lean.* `InducedTraceHolomorphyStatement`, module `…RealReductive.InducedTraceHolomorphyStatement`,
  with `ν` in `Fin k → ℂ` through a real basis of `𝔞^*` (as in the premise of §5.2).
- *Overlap.* The analytic tools exist:
  `Langlands.Analysis.SeveralComplex.eqOn_zero_of_realSlice` (module
  `Langlands.Analysis.SeveralComplex.RealSliceIdentity`) and the identity theorem
  `Langlands.Analysis.Meromorphic.ImaginaryHyperplane.eqOn_zero_of_eqOn_imaginary`
  (module `Langlands.Analysis.Meromorphic.ImaginaryHyperplaneDivision`) serve the
  consumers; the
  Library has no holomorphy statement for real induced traces.
- *Specializations.* `GL_n(F)`: induction from block parabolics, `ν ∈ ℂ^{#blocks}`;
  similitude group: one complex variable on `𝔞_min^* / 𝔞_G^*` (§6).

## 3. Inventory

What the Library has at commit `de9267f4ea3b265f87d0a695f42d9d233a2dcd04`, and what the
real theory does with it: **reuse** (used unchanged as a general notion), **generalize**
(the general notion of §2 replaces it, and the existing declaration becomes its instance
by a definitional or bridge statement), **bridge** (kept, and connected to the general
notion by a statement), **shape** (followed in form, not reused, because the carrier
differs).

### 3.1 The similitude carriers and their traces

| Declarations | Module | Use |
|---|---|---|
| `Langlands.Shimura.KottwitzReal.RealRepresentation` and its fields `action`, `continuous_action`, `irreducible`, `admissible`, `lie`, `isGKModule`, `differentiates`; `RealRepresentation.linearAction`, `finitePart`, `compactAction`, `IsEquivalent` | `Langlands.Shimura.PEL.HarrisKottwitzRealTests` | bridge (§1.5, S1.9) |
| `RealRepresentation.IsUnitaryOnNormOne`, `HasLpCoefficients`, `IsDiscreteSeries`, `IsTempered` | same | generalize (§2.6, through S1.9: `⁰G = normOne σ` makes `IsUnitaryOnNormOne` slice unitarity, and for a representation with a character of `A_G(ℝ)⁰` the `K_∞`-finite vectors of `finitePart`, over which `HasLpCoefficients` quantifies, are the `K`-finite vectors of D7.1) |
| `RealRepresentation.HasTrace` | same | generalize (§2.4; definitional, §7) |
| `HasCentralCharacter`, `TestFunction`, `normOne`, `scalarPoint`, `positiveRealScalars`, `scale`, `normalized`, `adjointQuotient`, `componentCount` | same | generalize (§1.6: central characters, `C_c^∞(G, χ)`, `⁰G`, `A_G(ℝ)⁰`, `π₀(G/Z)`) |
| `HasDualInfinitesimalCharacter`, `relativeCohomology`, `eulerPoincare`, `IsPacketMember`, `IsIrreducibleCoefficient` | same | generalize (infinitesimal character §2.3; `(𝔤, K)`-cohomology with coefficients WP9) |
| `IsCentrallyCovariant` | `Langlands.Shimura.PEL.HarrisKottwitzRealInputs` | generalize (covariance under `Z(G)`, §1.6) |
| `splitCentreEquiv`, `splitCentreContinuousEquiv`, `scale_mul`, `scale_scalarPoint`, `scale_normOne`, `continuous_scale`, `continuous_scalarPoint`, `continuous_normalized`, `extendFromNormOne`, `extendFromNormOne_apply`, `extendFromNormOne_scalar_mul`, `TestFunction.eq_extendFromNormOne` | `Langlands.Shimura.PEL.HarrisKottwitzSplitCentre` | generalize (`splitCentreContinuousEquiv` is the similitude instance of `G = ⁰G × A_G` in S1.4, through S1.9; `TestFunction.eq_extendFromNormOne` with the two `extendFromNormOne` lemmas is the test-function side of S1.5 for that instance) |
| `RealRepresentation.hasTrace_unique`, `RealRepresentation.isTempered_of_isDiscreteSeries` | `Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace` | generalize (S2.6; discrete series are tempered) |
| `RealRepresentation.integratedTestFunction`, `integrable_testFunction_action`, `hasTrace_iff_integratedTestFunction` | `Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction` | generalize (`integratedOperator`, §2.4) |
| `IsEquivalent.refl`, `.symm`, `.trans`, `isEquivalent_iff_on_normOne`, `IsEquivalent.hasCentralCharacter_iff`, `IsEquivalent.hasDualInfinitesimalCharacter_iff`, `IsEquivalent.hasTrace_iff` | `Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence` | generalize (equivalence of Hilbert representations) |
| `isTraceClass_integratedTestFunction_of_isFiniteVector` | `Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace` | generalize (`K`-finite case of S2.5) |
| `IsLeftCompactFinite`, `HarrisDiscreteSeriesPseudoCoefficientStatement` | `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs` | bridge (the Harris instance of S10.4, through S1.9 and S6.2 (b); S10.4, §5.1) |
| `HarrisDiscreteSeriesTraceIsolationStatement`, `HarrisCharacterNonvanishingStatement`, `HarrisDiscreteSeriesPseudoCoefficientReductionStatement`, `harrisDiscreteSeriesPseudoCoefficientReduction` (checked at `48659691…`) | `Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction` | bridge (an existing reduction of `HarrisDiscreteSeriesPseudoCoefficientStatement` to trace isolation and nonvanishing of characters; S10.4 reaches that statement directly; S10.4) |
| `HarrisDiscreteSeriesPacketStatement` | `Langlands.Shimura.PEL.HarrisKottwitzRealInputs` | bridge (an input of the Euler–Poincaré reduction below; §5.1) |
| `HarrisDiscreteSeriesExistenceStatement`, `HarrisDiscreteSeriesFinitenessStatement`, `HarrisDiscreteSeriesPacketReductionStatement`, `harrisDiscreteSeriesPacketReduction` | `Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction` | bridge (the packet from existence, the Harris instance of S10.6, and finiteness, from S2.4′ or from the reduction in the next row; §5.1) |
| `Langlands.Shimura.KottwitzReal.HarrisGKFinitenessStatement`, `HarrisGKSubmoduleStatement`, `HarrisGKDeterminationStatement`, `multiplierSign`, `isEquivalent_of_twist_of_twist`, `HarrisDiscreteSeriesFinitenessReductionStatement`, `harrisDiscreteSeriesFinitenessReduction` | `Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction` | overlap (an existing proof of `HarrisDiscreteSeriesFinitenessStatement` from three inputs on `(𝔤, K_∞)`-modules: Harish-Chandra finiteness, an irreducible admissible submodule of the `K_∞`-finite vectors, and determination by that submodule up to the twist by the sign of the multiplier. §5.1 reaches the same statement through S2.4′ with `(𝔤, K)`-modules for the full maximal compact subgroup `K` of `normOne σ`, and compares the two compact actions; S2.4′, §5.1) |
| `HarrisEulerPoincareFunctionReductionStatement`, `harrisEulerPoincareFunctionReduction`, `harrisEulerPoincareTemperedExtension_of_function` (checked at `48659691…`) | `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionReduction` | bridge (a second, existing route to `HarrisEulerPoincareFunctionStatement`, beside B12.1; §5.1) |
| `HarrisEulerPoincareTemperedExtensionStatement` (checked at `48659691…`) | `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs` | bridge (the fourth input of that reduction; §5.1) |
| `centralAverage`, `exists_centrallyCovariant_average` | `Langlands.Shimura.PEL.HarrisCentralAverage` | generalize (averaging over the compact centre `Z(G) ∩ ⁰G`, S1.5) |
| `CentralSimpleUnitaryData.realLieAlgebra`, `complexLieAlgebra`, `archimedeanCentralizer`, `archimedeanCentralizerLie`, `pointsExp`, `realAdjoint` | `Langlands.Shimura.Unitary.SimilitudeArchimedean` | bridge (`R.lieAlgebra`, `R.complexLieAlgebra`, `exp`; `K_∞ = A_G(ℝ)⁰ · (K_∞ ∩ K)`, S1.9) |
| `CentralSimpleUnitaryData.archimedeanPair` | `Langlands.Shimura.Unitary.SimilitudeHarishChandraPair` | bridge (to `R.harishChandraPair`, S1.9) |
| `Langlands.Shimura.harrisKInfinity`, `harrisKInfinity_multiplier_pos`, `harrisSplitCentralScalar_mem`, `harrisKInfinityUnitaryProjection`, `harrisKInfinityUnitaryProjection_inclusion`, `harrisKInfinityUnitaryProjection_compactInclusion` | `Langlands.Shimura.Unitary.HarrisArchimedeanPair`, `Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting` | overlap (S1.9): in the Harris matrix model, every element of `K_∞` has positive multiplier. Dividing by the positive central scalar `√ν` maps `K_∞` onto `K_c` and is the identity on `K_c`, that is, `K_∞ = A_G(ℝ)⁰ · K_c` |
| `Langlands.Shimura.HarrisUnitaryGroup`, `harrisUnitaryCompact`, `harrisUnitaryCompactInclusion`, `isCompact_harrisUnitaryCompact`, `harrisUnitaryCompact_isMaximalCompact`; `harrisCompactPart`, `harrisCompactPart_isMaximalCompact`; `harrisRealGroup_multiplier_positive` | `Langlands.Shimura.Unitary.HarrisUnitaryPair`, `…Unitary.HarrisUnitaryDomainGeometry`, `…Unitary.HarrisUnitaryMaximalCompact`, `…Unitary.HarrisRealMultiplierPositive` | overlap (S1.9, §5.1): `K_c = K_∞ ∩ ker ν` is a maximal compact subgroup of the multiplier-one group `ker ν` (`HarrisUnitaryGroup`; the Library's docstrings call it the norm-one group `G¹`, whereas this note's norm-one group is `normOne σ = {ν² = 1}`). When all multipliers are positive, `K_∞ ∩ ker ν` is a maximal compact subgroup of the similitude group, and under Harris's rank alternative (`3 ≤ n` or a second real place) all multipliers are positive |
| `Langlands.Shimura.CentralSimpleUnitaryData.realChartHomeomorph`, `archimedeanCompact`, `mem_archimedeanCompact_iff`, `archimedeanCompact_eq_comap`, `archimedeanCompact_isMaximalCompact`, `infiniteArchimedeanCompact` | `Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact` | overlap (S1.9, §5.1): the same for `D.rationalInvolution.Points ℝ` through the real matrix chart. `archimedeanCompact = K_∞ ∩ ker ν` is a maximal compact subgroup of `GG(ℝ)` under the rank alternative |
| `Langlands.Shimura.AlgebraInvolution.IsSmoothReal` | `Langlands.Shimura.Unitary.SimilitudeSmoothFunctions` | bridge (smoothness for the exponential charts, S1.9) |
| `Langlands.Shimura.AlgebraInvolution.Points`, `IsPositive`, `ComplexHom.twist`, `PositiveComplexHom`, `CentralSimpleUnitaryData.realPositiveKottwitzHom`, `piConjTranspose_isPositive`, `trace_mulLeft_conjTranspose_mul_self_pos` | `Langlands.Shimura.Unitary.Adelic`, `…Positivity`, `…RealPositivity` | reuse (instances §1.4; `IsPositive` relocated, §1.1) |
| `Langlands.Shimura.ClozelRealPlace.ComplexGroupRepresentation`, `NoncompactRepresentation`, `HasTrace`, `IsTestFunction`, `IsBiFinite`, `HasInfinitesimalCharacterOfWeight`, `NoncompactRepresentation.eulerPoincare` | `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs` | bridge (§1.5) and generalize (`HasTrace` with an intertwiner is twisted `HasTraceOn`) |

### 3.2 Operators, pairs and relative Lie algebra cohomology

| Declarations | Module | Use |
|---|---|---|
| `Langlands.Analysis.OperatorIdeals.IsTraceClass`, `IsHilbertSchmidt`, `traceIn`, `leftModulus` | `Langlands.Analysis.OperatorIdeals` | reuse |
| `Langlands.Analysis.OperatorIdeals.operatorTrace` | `Langlands.Analysis.OperatorTrace` | reuse |
| `Langlands.Archimedean.chevalleyEilenbergDifferential`, `relativeCochains`, `relativeCocycles`, `relativeCoboundaries`, `relativeLieAlgebraCohomology`, `lieTensorRepresentation` | `Langlands.Representation.Archimedean.RelativeLieCohomology` | reuse |
| `Langlands.Archimedean.HarishChandraPair`, `HarishChandraPair.IsCompatible`, `IsGKModule`, `IsUnitarizable`, `equivariantCochains`, `cohomology`, `tensorCohomology` | `Langlands.Representation.Archimedean.HarishChandraPair` | reuse (`R.harishChandraPair` is an instance; S1.6 proves `IsCompatible` and genuineness) |
| `Langlands.Archimedean.IsIrreducibleGKModule`, `IsAdmissibleGKModule` | `Langlands.Representation.Archimedean.GKModule` | reuse |

### 3.3 The analytic theory of `GL_n(ℝ)` and `GL_n(ℂ)`

At commit `de9267f4…`, the directory `Langlands/Representation/Archimedean/` holds 1165
Lean modules counted recursively, of which 581 have a file name beginning with `Real` and
208 with `Complex`; its top level alone holds 1140, 580 and 208. The ones the real theory
touches:

| Declarations | Module | Use |
|---|---|---|
| `Langlands.Archimedean.IsContinuousRepresentation`, `orbitMap`, `IsSmoothVector`, `smoothVectors`, `IsTopologicallyIrreducible`, `intertwiners`, `IsAdmissible`, `lieDerivative`, `iteratedLieDerivative`, `IsContinuousOnSmoothVectors`, `smoothRepresentation`, `IsWhittakerFunctional`, `IsGeneric` | `Langlands.Representation.Archimedean.SmoothVectors` | reuse (generic in the group and its charts) |
| `Langlands.Archimedean.matrixModel`, `unitaryCompact` | `Langlands.Representation.Archimedean.GeneralLinear` | bridge (charts and `K` of the `GL_n` instances) |
| `Langlands.Archimedean.kFiniteVectors`, `kFiniteSmoothVectors`, `principalSeriesCharacter`, `principalSeries`, `realStandardModule` | `Langlands.Representation.Archimedean.StandardModule` | reuse (`kFiniteVectors`) and bridge (induction, S5.6) |
| `Langlands.Archimedean.principalSeriesLie` | `Langlands.Representation.Archimedean.PrincipalSeriesGKModule` | bridge |
| `Langlands.Archimedean.RealPrincipalSeriesHilbert.PrincipalSeries`, `closureSubmodule`, `Hilbert`, `embed`, `representation`, `representation_embed`, `isContinuousRepresentation`; `Langlands.Archimedean.RealJacquetFrobenius.posChar` | `…Archimedean.RealPrincipalSeriesHilbertNorm`, `…Archimedean.RealPrincipalSeriesHilbertAction`; `…Archimedean.RealJacquetFrobeniusProof` | overlap (D6.2, S5.2): the principal series of `GL_n(ℝ)` for the real minimal parabolic, with exponents `a : Fin n → ℂ` and signs `e : Fin n → Fin 2`, completed in the `L²(O(n))` norm of its compact restriction, with the jointly continuous extension of right translation. It is the minimal-parabolic `GL_n(ℝ)` instance of D6.2, identified with Knapp's compact picture by S5.6 (d) |
| `Langlands.Archimedean.RealPrincipalSeriesHilbert.isTraceClass_integrated` | `…Archimedean.RealPrincipalSeriesTraceClass` | overlap (D5.1, S5.2, S2.5): on `Hilbert a e`, a bounded operator `T` with `T x = ∫ f(g) representation a e g x dμ(g)` for all `x` is trace class. The test `f : GL_n(ℝ) → ℂ` has compact support and a smooth zero extension to `M_n(ℝ)` (that is, `f ∈ C_c^∞(GL_n(ℝ))`), and `μ` is any s-finite left and right invariant measure. This is the trace-class part of S5.2 and S2.5 for these representations, on tests over all of `G` (not the slice tests of D5.1), with the operator and its vectorwise integral formula as a hypothesis |
| `Langlands.Archimedean.realHilbertCharacter`, `realHilbertCharacter_apply`, `isConjugationInvariant_realHilbertCharacter`, `integrable_realTestOrbit`; `Langlands.Archimedean.RealPrincipalSeriesHilbert.complexRestriction`, `isTraceClass_integrated_frobeniusClosure`; `Langlands.HarmonicAnalysis.RealGeneralLinearDistribution.Test`, `Distribution` | `…Archimedean.RealHilbertCharacter`; `…Archimedean.RealFrobeniusTraceClass`; `Langlands.HarmonicAnalysis.Distribution.RealGeneralLinear` | overlap (D5.2, S2.5): for a continuous representation `R` of `GL_n(ℝ)` on a complex Hilbert space, a measure `μ` finite on compact sets, and an `ℝ`-linear family `T φ` of trace-class operators with `T φ x = ∫ φ(g) R(g) x dμ(g)`, the trace `φ ↦ tr T φ` is a distribution in `𝓓'(matrixOpen n, ℂ)`, conjugation invariant when `μ` is left and right invariant. The tests are the real-valued `Test n = 𝓓(matrixOpen n, ℝ)` on the open set of invertible matrices. It is the `GL_n(ℝ)` instance of `character` in D5.2, which takes complex tests, through the bridge stated in D5.2 |
| `Langlands.Archimedean.RealPrincipalSeriesHilbert.frobeniusClosure`, `frobeniusClosureRepresentation`, `isContinuousRepresentation_frobeniusClosureRepresentation`, `isTopologicallyIrreducible_frobeniusClosureRepresentation`, `exists_frobeniusEquiv_globalization`, `frobeniusRealTestOperator`, `isTraceClass_frobeniusRealTestOperator`, `frobeniusCharacter`, `isConjugationInvariant_frobeniusCharacter`; `Langlands.Archimedean.IsRealJacquetFunctional` | `…Archimedean.RealPrincipalSeriesFrobeniusClosure`, `…Archimedean.RealFrobeniusHilbertAdmissibility`, `…Archimedean.RealFrobeniusCharacter`; `…Archimedean.RealJacquetReduction` | overlap (S5.3′, S2.9): an irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-module `V` with a non-zero functional that vanishes on `𝔫V` and has eigenvalues `a_j` under `E_jj` and `(-1)^{e_j}` under the sign reflections is realized, through Frobenius reciprocity, as the `O(n)`-finite smooth vectors of the closure of its image in `Hilbert a e`. This closure is a topologically irreducible continuous representation whose integrated real tests are trace class, with a conjugation-invariant character. It is the `GL_n(ℝ)` instance of S5.3′ for representations of this form, by an embedding into the principal series as in the route of S5.3 |
| `Langlands.Archimedean.HasInfinitesimalCharacter` | `Langlands.Representation.Archimedean.RealGenericLargeReduction` | reuse |
| `Langlands.Archimedean.RealSmoothHilbertHarishChandraModuleStatement` (with `IsIrreducibleAdmissibleHilbertRepresentation`, `smoothHilbertKFinite`, `IsRealGKModule`, `IsSmoothGKIntertwiner`) and its proof `Langlands.Archimedean.realSmoothHilbertHarishChandraModule` | `…Archimedean.SmoothHarishChandraModuleStatement`, `…Archimedean.SmoothHarishChandraModuleProof` (with `…Archimedean.SmoothHilbert`) | bridge (S2.9: the Harish-Chandra module of D4.3 and the irreducibility of S2.3 for the `GL_n(ℝ)` instance, §2.3) |
| `Langlands.Archimedean.RealStandardLanglandsQuotientStatement`, `ComplexStandardLanglandsQuotientStatement`, `RealTemperedStandardIrreducibleStatement`, `RealPrincipalSeriesSubquotientStatement`, `ComplexPrincipalSeriesInfinitesimalCharacterStatement` | `…Archimedean.RealLargeLanglandsQuotientReduction`, `…ComplexLargeStandardIrreducibleReduction`, `…RealTemperedIrreducibleStatement`, `…RealJacquetSubquotientReduction`, `…ComplexPrincipalSeriesInfinitesimalCharacter` | bridge: GL specializations of S5.3 and S5.5; the two Langlands-quotient statements and the tempered irreducibility are compared with S7.1 and S5.4 through S7.2 (weak order, tie classes) |
| `Langlands.Archimedean.realTemperedStandardIrreducible`, `complexTemperedStandardIrreducible`, `RealTieClasses.exists_tieData`, `ComplexBlockLanglandsQuotient.exists_blockOrdered`, `realLeviLanglandsQuotient`, `realLargeLanglandsQuotientInjective`, `complexStandardLanglandsQuotient`, `IsRealLanglandsOrdered`, `IsComplexLanglandsOrdered` | `Langlands.Representation.Archimedean.RealTemperedIrreducibleProof`, `Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof`, `…RealTieClasses`, `…ComplexBlockLanglandsQuotient`, `…RealLeviLanglandsQuotient`, `…RealLargeLanglandsQuotientInjectiveProof`, `…ComplexStandardLanglandsQuotientProof`, `…RealGenericParameterReduction`, `…ComplexGenericParameterReduction` | reuse in the comparison S7.2: the GL proofs of the quotient statements, the GL irreducibility input for one-term tempered inductions, and the tie classes that move from the finer block parabolic to the coarser Levi |
| `Langlands.Archimedean.realBlockExpand`, `realStandardModule_append_expand`, `realRank_realBlockExpand`, `realBlockExponent_of_mem_expand`, `RealInjectiveIntertwinerExists.of_eq`; `realStandardRep`, `realStandardLie` | `…Archimedean.RealUnlinkedSwapReduction`; `…Archimedean.RealStandardModuleGKModule` | reuse in S5.6 (c) and S7.2 (a₀): an induction block of weight zero and exponent `t` is replaced by its two character blocks (the sign character and the trivial character, each times the `t`-th power of the absolute value) without changing the standard module, its right-translation and right-derivative actions, the rank or the real exponents |
| `Langlands.Archimedean.RealJacquetFiniteGenerationStatement`, `RealJacquetFiniteDimensionalStatement`, `RealJacquetNonvanishingStatement`, `realJacquetFiniteDimensional_of_finiteGeneration`, `realJacquetModuleFinite_of_finiteDimensional_of_nonvanishing`; `realJacquetFiniteGeneration`; `realJacquetNonvanishing`; `RealJacquetModuleFiniteStatement` | `Langlands.Representation.Archimedean.RealJacquetFiniteDimensional`; `…Archimedean.RealJacquetFiniteGenerationProof`; `…Archimedean.RealJacquetNonvanishingTheorem`; `…Archimedean.RealJacquetReduction` | bridge (instance `ℝ` of the first finite parabolic quotient in the route of S5.3): for an irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-module `V` and the strictly upper triangular `𝔫`, `V` is finitely generated over `U(𝔫)`, `V/𝔫V` is finite-dimensional (`realJacquetFiniteDimensional_of_finiteGeneration` derives this from finite generation) and non-zero. This is the case `k = 1` of the finite-dimensionality of `V/𝔫^k V` (Wallach 1988, 3.7.2, used in Proposition 4.2.3, p. 113) and of its non-vanishing (Theorem 4.1.5 (1), p. 111) for the minimal parabolic of `GL_n(ℝ)` |
| `Langlands.Archimedean.GKStableSubspaces`, `GKCompositionSeriesStatement`, `gkCompositionSeries`; `IsGKSubmodule`; `RealStandardFiniteLength.RealStandardFiniteLengthStatement`, `RealStandardFiniteLength.realStandardFiniteLength`; `RealSmoothComparisonFiniteLengthStatement` | `…Archimedean.GKCompositionSeries`, `…Archimedean.RealLargeLanglandsQuotientReduction`, `…Archimedean.RealStandardFiniteLength`, `…Archimedean.RealSmoothComparisonFiniteLength` | reuse (`GKStableSubspaces` is the lattice in the Lean form of S2.4′, and `gkCompositionSeries` gives composition series from its two chain conditions); overlap (finite length of the real standard modules, GL-specific and without infinitesimal character, beside the general S2.4′) |
| `Langlands.Archimedean.exists_eq_sum_gardingKernelConvolution` | `Langlands.Representation.Archimedean.DixmierMalliavin` | reuse (every `R` has a closed linear realization) |

### 3.4 Groups, Lie structure, compact subgroups

| Declarations | Module | Use |
|---|---|---|
| `Langlands.LinearLieGroup.IsExpLieAlgebra`, `.chartedSpace`, `.lieGroup`, `.contMDiff_iff_expG` | `Langlands.Geometry.Manifold.LinearLieGroup.Basic` | reuse |
| `Langlands.LinearLieGroup.lieAlgebra`, `lieSubmodule`, `isExpLieAlgebra_of_isClosed` | `…LinearLieGroup.ClosedSubgroup` | reuse |
| `Langlands.LinearLieGroup.IsExpLieAlgebra.adjoint` | `…LinearLieGroup.AdjointHaar` | reuse (`R.adjoint` and `IsInnerType`, §1.7) |
| `Langlands.LinearLieGroup.IsClosedLinearRealization`, `IsClosedLinearRealization.rangeEquiv` | `…LinearLieGroup.Realization` | reuse |
| `Langlands.GroupScheme.realSmoothAffineLieGroup`, `Langlands.GroupScheme.IsConnectedReductive`, `RealPointComponentsStatement`, `HasCompactRealPoints`; `Langlands.Global.InfinitePlaceGroupPoints.exists_starPolar_realization` | `Langlands.GroupScheme.SmoothAffinePointLieGroup`, `…Reductive.Basic`, `…Rational.RealPointComponentsStatement`, `…Rational.RealCompactPoints`, `Langlands.Global.InfiniteAdelicStarPolarRealization` | bridge (S1.8; the star-closed polar realization of `G(F_v)` is the number-field counterpart of S1.2 (0)–(2)) |
| `Langlands.Global.InfiniteAdelicGroupPoints.exists_isClosedLinearRealization`, `Langlands.Global.InfinitePlaceGroupPoints.LeviCompatibleIwasawaStatement`, `Langlands.CompactIwasawa.IsMaximalCompact` | `Langlands.Global.InfiniteAdelicLinearRealization`, `…InfinitePlaceLeviIwasawaStatement`, `…InfinitePlaceLeviIwasawaBaseChange` | reuse (`IsMaximalCompact`) and bridge (number-field points) |
| `Langlands.GroupScheme.ConnectedReductiveSelfAdjointRealizationStatement`; `Langlands.GroupScheme.SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement`, `realizationDim`, `realization`, `realization_spec` | `Langlands.GroupScheme.Reductive.SelfAdjointRealizationStatement`; `…Reductive.SelfAdjointRealizationProof` | overlap and reuse (S1.8): Mostow's theorem for connected reductive group schemes over any `RCLike` field, `ℝ` included. It gives a closed matrix representation whose image on actual `k`-points is stable under conjugate transpose |
| `Langlands.GroupScheme.MatrixRepresentation.continuous_affineMatrix`, `isClosedEmbedding_affineMatrix`; `affineUnitarySubgroup`, `isCompact_affineUnitarySubgroup`, `exists_affineUnitary_right_quotient_posDef`, `affineMaximalCompact`, `affineMaximalCompact_val`; `mem_affineMatrix_range_iff_equations`, `affineMatrix_range_isPolynomiallyDefined` | `Langlands.Global.InfinitePlaceMatrixRealization`; `Langlands.GroupScheme.AffinePolarCompact`; `Langlands.GroupScheme.MatrixRepresentationPolynomialImage` | reuse (S1.8): for a closed matrix representation, a closed embedding of the actual points with their regular-function evaluation topology, polynomial equations for the image in matrix and inverse-matrix entries, polar factors, and, when the image is stable under adjoints, the unitary inverse image as a maximal compact subgroup. Nothing here is restricted to number-field completions |
| `Langlands.GroupScheme.affinePointsRingPointHomeomorph`; `realSmoothAffine_contMDiff_iff_coordinateSmooth`; `CoordinateSmooth` | `Langlands.GroupScheme.AffinePointRingPointComparison`; `…GroupScheme.SmoothAffinePointLieGroup`; `…GroupScheme.AffinePointCoordinateSmooth` | bridge (S1.8: comparison of the topology of actual points with that of `realSmoothAffineLieGroup`, and smoothness for its charts as smoothness of all regular functions) |
| `Langlands.Group.MatrixCartanInvolution.cartan`, `cartanCenter`, `map_cartan`, `cartan_cartan`, `cartanUnitary`, `isCompact_cartanUnitary` | `Langlands.Group.MatrixCartanInvolution` | reuse (compactness of `K` for matrix realizations, S1.1; with `a = 1`, `cartan` is `θ(g) = (gᴴ)⁻¹` on an injective realization with self-adjoint range, S1.8) |
| `Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined`, `diagonalPower`, `conjugatedPower`, `conjugatedPower_mem`; `Langlands.Group.PositivePowerPolynomial.powerPoint`, `eval_powerPoint_eq_zero` | `Langlands.Group.AlgebraicMatrixPowers`, `Langlands.Group.PositivePowerPolynomial` | reuse (the matrix form of `equations` and `mem_hull`, D1.1; the hull in its regular realization is polynomially defined, S1.2 (0)) |
| `Langlands.Group.AlgebraicPolar.positivePower`, `positivePower_posDef`, `positivePower_add`, `positivePower_mem`, `exists_positive_sqrt` | `Langlands.Group.AlgebraicPolar` | reuse (real powers of positive elements stay in the matrix hull, S1.2 (1)) |
| `Langlands.Group.InternalPolarFactors.exists_unitary_posDef_factors`, `exists_posDef_unitary_factors`, `exists_unitary_posDef_factors_of_range`, `exists_posDef_unitary_factors_of_range`, `maximalCompactOfPolynomialStarClosed` | `Langlands.Group.InternalPolarFactors` | reuse (polar factors in the matrix hull, S1.2 (1); its maximal compact subgroup, S1.1); the passage to the open subgroup `G` and to the exponential charts is S1.2 (2)–(3) |
| `Langlands.Group.MatrixPolarCompact.unitarySubgroup`, `mem_unitarySubgroup`, `compact_overgroup_eq`, `isCompact_unitarySubgroup`, `maximalCompactOfClosedPolar` | `Langlands.Group.MatrixPolarCompact`, `Langlands.Group.ClosedPolarCompact` | reuse (maximality of `K` in `G` from the closed embedding `L ∘ toUnits` and the polar factors of S1.2 (2), S1.1) |
| `Langlands.Group.WeightedPolarIwasawa.weightedParabolicSubgroup`, `mul_compact_eq_univ_of_hermitian`; `Langlands.Group.ConjugatedWeightedPolarIwasawa.conjugatedRepresentation`, `conjugated_mul_compact_eq_univ_of_hermitian` | `Langlands.Group.WeightedPolarIwasawa`, `Langlands.Group.ConjugatedWeightedPolarIwasawa` | bridge (`G = P K` for a parabolic subgroup cut out by integral weights, with the polar factors of S1.2 (2) as Hermitian remainders; S9.1 (i) uses `G = K M A N`, there derived from S1.3) |
| `Langlands.GroupScheme.IsConnectedReductive.hasLeviCompatibleDecomposition`, `hasHermitianStarLeviRealization`, `hasDiagonalStarLeviRealization`; `Langlands.GroupScheme.Dynamic.reductiveLeviIwasawaCompact`, `reductiveLeviIwasawaCompact_spec`; `Langlands.CompactIwasawa.IsLeviCompatibleDecomposition`, `HasLeviCompatibleDecomposition`, `IsLeviCompatibleDecomposition.transport` | `Langlands.GroupScheme.Dynamic.ReductiveLeviIwasawa`; `Langlands.Global.InfinitePlaceLeviIwasawaBaseChange` | overlap and bridge (S5.1′, S9.1 (i)): on the actual real points of a connected reductive group scheme, a maximal compact `K'` with `G = P K'` and a Levi-compatible intersection, for the parabolic subgroup and the centralizer of one cocharacter. Hypotheses and the comparisons still needed are in the paragraph below the table |
| `Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary`; `Langlands.Global.InfinitePlaceGroupPoints.infinitePlaceMaximalCompactConjugacy` | `Langlands.Group.PolynomialStarCompactConjugacy`; `Langlands.Global.InfinitePlaceMaximalCompactConjugacy` | reuse (a compact subgroup of a closed, polynomially defined, self-adjoint subgroup of `GL_n(𝕜)`, `𝕜` `RCLike`, is conjugate into the unitary group by an element of that subgroup; comparison 3 below the table, on the image of S1.8) and overlap (conjugacy of maximal compact subgroups of `G(F_v)`, `v` an infinite place of a number field) |
| `Langlands.Group.StarPolarCyclic.IsStarPolar`, `isStarPolar_range_complexMatrixHom`, `isStarPolar_range_blockHom`; `Langlands.Archimedean.hasIsotypicPolynomialIdentities_of_isStarPolar`, `unitaryPreimage`; `Langlands.Analysis.HasIsotypicPolynomialIdentities` | `Langlands.Group.StarPolarIwasawa`, `Langlands.Group.StarPolarRealization`, `Langlands.Representation.Archimedean.StarPolarIsotypicIdentity`, `Langlands.Representation.Unitary.IsotypicPolynomialIdentity` | bridge (with the polar factors of S1.2 (2), the complexified image of `L ∘ toUnits` is a star-closed polar group, so `(G, K)` has the isotypic polynomial identities of Knapp's proof of Theorem 8.1; S2.5) |

*Levi-compatible decomposition on actual real points.* The theorem
`IsConnectedReductive.hasLeviCompatibleDecomposition` (module
`Langlands.GroupScheme.Dynamic.ReductiveLeviIwasawa`) takes the following data:
- a field `k` with `[RCLike k]`, which includes `ℝ`;
- a connected reductive group scheme `𝐆` over `Spec k` (`hG : IsConnectedReductive G`);
- a cocharacter `χ : 𝔾_m → 𝐆`;
- morphisms `p : 𝐏 → 𝐆` and `m : 𝐌 → 𝐆` with
  `hp : (Dynamic.parabolic χ).IsRepresentedBy p` and
  `hm : (Dynamic.centralizer χ).IsRepresentedBy m`.

The representability of the dynamic parabolic subgroup and of the centralizer of `χ`
is a hypothesis there, not a result. The conclusion,
`CompactIwasawa.HasLeviCompatibleDecomposition`, concerns the actual points
`𝐏(k) → 𝐆(k)` and `𝐌(k) → 𝐆(k)` (`affinePointsTarget p` and `affinePointsTarget m` at
`CommAlgCat.of k k`). These carry the regular-function evaluation topology
`affinePointsTopologicalSpace`. The conclusion is a subgroup `K'` of `𝐆(k)` with four
properties:
- `K'` is maximal compact (`IsMaximalCompact`: compact, and equal to every compact
  subgroup containing it);
- `𝐏(k) K' = 𝐆(k)`;
- `𝐏(k) ∩ K' = 𝐌(k) ∩ K'`;
- the inverse image of `K'` in `𝐌(k)` is maximal compact for the topology of `𝐌(k)`.

`Dynamic.reductiveLeviIwasawaCompact` is such a `K'`, chosen by `Classical.choose`, and
`reductiveLeviIwasawaCompact_spec` records the four properties. This overlaps the
coverage `G = K M A N` that S9.1 (i) derives from S1.3, and the intersection `K ∩ M`
up to which S9.1 (i) determines `κ(g)` and `μ(g)`. Three comparisons separate the
theorem from those uses.
None of them is stated in the Library; comparison 3 reduces in part to public Library
results:
1. *Topology.* For `G = 𝐆(ℝ)` with the structure of S1.8, the topology of D1.1 (from
   `𝔸ˣ`) is the evaluation topology, by the closed embedding of S1.8 (1).
   `IsLeviCompatibleDecomposition.transport` carries the four properties along
   multiplicative homeomorphisms of the ambient and Levi groups and a multiplicative
   equivalence of the parabolic groups, all commuting with `p` and `m`.
2. *Parabolic and Levi.* The parabolic subgroup `P = MAN` of D6.1 and S5.1′ is given by
   the split component `A` and a chamber, not by a cocharacter of a group scheme. To
   apply the theorem one needs a cocharacter `χ` of `𝐆` over `ℝ` with `𝐏(ℝ) = P` and
   `𝐌(ℝ) = MA` in `G`, and the hypotheses `hp` and `hm` for it.
3. *Compact subgroup.* `K'` is chosen, while S5.1 and S9.1 (i) use the prescribed `K`
   of D1.1, the fixed points of `θ`. For the structure of S1.8 that `K` is the unitary
   inverse image `ρ.affineUnitarySubgroup`, the value of `ρ.affineMaximalCompact`
   (S1.8 (3)). The two are conjugate by public Library results.
   `Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary` (module
   `Langlands.Group.PolynomialStarCompactConjugacy`) takes an `RCLike` field `𝕜`, a
   closed subgroup `H` of `GL_n(𝕜)` that is polynomially defined
   (`IsPolynomiallyDefined H`) and stable under `star`, and a compact subgroup `L ≤ H`.
   It gives `a ∈ H` with `a⁻¹ h a` unitary for every `h ∈ L`. For S1.8, take for `H`
   the range of `ρ.affineMatrix` on `𝐆(ℝ)`. It is closed by
   `isClosedEmbedding_affineMatrix`, polynomially defined by
   `affineMatrix_range_isPolynomiallyDefined`, and stable under the transpose by
   `realization_spec` (S1.8 (1)). Take `L = ρ(K')`, which is compact since `ρ` is
   continuous, and write `a = ρ(q)` with `q ∈ 𝐆(ℝ)`. Then `q⁻¹K'q` lies in
   `ρ.affineUnitarySubgroup = K`. Conjugation by `q` is a homeomorphism of `𝐆(ℝ)`, so
   `q⁻¹K'q` is maximal compact. As `K` is compact and contains it, `q⁻¹K'q = K`. The
   Library carries out these steps for `G(F_v)`, `v` an infinite place of a number
   field, in a private lemma of the module
   `Langlands.Global.InfinitePlaceMaximalCompactConjugacy`, whose public corollary is
   `Langlands.Global.InfinitePlaceGroupPoints.infinitePlaceMaximalCompactConjugacy`.
   For a group scheme over `ℝ` they remain to be written, as a short bridge from the
   public results above.
   Coverage then passes to `K`. Write `q⁻¹ = p₀k₀` with `p₀ ∈ 𝐏(ℝ)` and `k₀ ∈ K'`
   (by `𝐏(ℝ) K' = 𝐆(ℝ)`). Then `K = q⁻¹K'q = p₀K'p₀⁻¹`, and
   `𝐏(ℝ) K = 𝐏(ℝ) K' p₀⁻¹ = 𝐆(ℝ)`. So `G = P K` holds for the prescribed `K`. The Levi
   clause does not pass along in the same way: it gives
   `𝐏(ℝ) ∩ K = p₀𝐌(ℝ)p₀⁻¹ ∩ K`, for the Levi subgroup `p₀𝐌(ℝ)p₀⁻¹`. That subgroup need
   not be the `θ`-stable Levi subgroup `MA = P ∩ θ(P)` of S5.1′. Compatibility with
   the prescribed Levi subgroup, `P ∩ K = MA ∩ K`, is therefore a separate step.

The route keeps the derivation of S9.1 (i), which holds for every `R` of inner type. For
the structure of S1.8, the theorem gives the coverage once comparisons 1–3 are made.

### 3.5 Harish-Chandra Schwartz spaces

`Langlands.HarishChandraSchwartz.weight`, `nu`, `levelSubmodule`, `schwartzSubmodule`
(module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic`) and the 1806 files of
`Langlands/HarmonicAnalysis/HarishChandraSchwartz/` follow Waldspurger's p-adic
Plancherel formula: functions bi-invariant under compact open subgroups, with the norms
`sup |f| Ξ⁻¹ (1+σ)^r`. Use: **reuse** of `weight` and `nu` for the sup-norms (they are
stated for arbitrary weights `Ξ, σ : G → ℝ`), **shape** for the real space
`𝒞(G)`, whose seminorms add left and right derivatives by `U(𝔤_ℂ)`. The statements
S6.7 and S13.1–S13.4 use only the seminorms of order zero, `sup |f| Ξ⁻¹ (1+σ)^r`: S6.7
bounds the matrix coefficients of discrete series by them. The routes recorded for
S13.2 (a), S13.3 and S13.4, however, apply results of Harish-Chandra and Arthur stated
for the full space: the extension of tempered characters to `𝒞(G)` and the density of
compactly supported tests in it (S13.2 (a)), the convergence of orbital integrals of
`f ∈ 𝒞(G)` (S13.3), and Arthur's determination of the orbital integrals of `f ∈ 𝒞(G)`
by its tempered characters (S13.4). A proof along those routes therefore needs
`𝒞(⁰G)` with its `U(𝔤_ℂ)`-derivative seminorms, which the Library would build on the
shape of `schwartzSubmodule`, or it must name another route. The other consumers of §5
use only `C_c^∞(G, χ)`; §5.8 uses in addition one matrix coefficient of a discrete
series.

### 3.6 The p-adic counterparts

| p-adic declarations | Module | Real counterpart (§2) and use |
|---|---|---|
| `Langlands.IsSmooth`, `Langlands.SmoothRep`, `Langlands.SmoothRep.IsAdmissible` | `Langlands.Representation.Smooth.Definitions`, `…Category.Basic` | shape: continuous representations and Harish-Chandra modules (§2.1–2.3); the real carriers are topological |
| `Langlands.Aubert.General.leviNormalizedInductionFunctor`, `Langlands.PadicField.TopologicalData.normalizedParabolicInductionFunctor` | `Langlands.Representation.Aubert.General.Parabolic`, `Langlands.Representation.Induction.Parabolic` | shape: `normalizedInduction` (§2.5) |
| `Langlands.Aubert.General.normalizedJacquetFunctor` | `Langlands.Representation.Aubert.General.Parabolic` | shape only. The real analogue is the Jacquet module of Wallach 1988, 4.1.4–4.1.5, pp. 110–111: for a finitely generated admissible `(𝔤, K)`-module `V`, `j(V) = V^*[𝔫]`, the functionals on `V` killed by some power of `𝔫`, that is, the increasing union over `k` of the duals `(V/𝔫^k V)^*`, a `(𝔤, M_min)`-module; `V ↦ j(V)` is exact and faithful (Theorem 4.1.5). The duals `(V/𝔫^k V)^*` are the stages of this union. The quotients `V/𝔫^k V` themselves are the finite parabolic quotients: each is a finite-dimensional `(𝔭, M_min)`-module, and they carry the parabolic action used in the subrepresentation argument (Lemma 4.2.2 and Proposition 4.2.3, pp. 112–113). Both enter only inside the proofs of S5.3 and S7.1 and are not proposed as separate objects; for `GL_n(ℝ)` and `k = 1` the Library already has the first finite parabolic quotient (§3.3, the `RealJacquet` row) |
| `Langlands.IsSquareIntegrableModCenter`, `Langlands.IsEssentiallySquareIntegrableModCenter`, `Langlands.PadicField.TopologicalData.IsTempered`, `Langlands.Aubert.General.RepresentedParabolic.IsNormalizedExponentTempered` | `Langlands.Representation.MatrixCoefficient.ModuloCenter`, `…Classification.Essential`, `…Classification.Tempered`, `…Exponents.ArbitraryParabolicTempered` | shape: `IsDiscreteSeries`, `IsTempered` (§2.6) |
| `Langlands.Aubert.General.RepresentedParabolic.TemperedIrreducibleDiscreteSeriesStatement`, `TemperedIrreducibleUnitarizableStatement`, `LeviInductionNormalizedTemperedStatement` | `Langlands.Representation.Exponents.TemperedIrreducibleDiscreteSeriesStatement`, `Langlands.Representation.Exponents.TemperedIrreducibleUnitarizableStatement`, `Langlands.Representation.Exponents.LeviInductionNormalizedTemperedStatement` (one declaration each) | shape: S6.2–S6.4 |
| `Langlands.Aubert.General.RepresentedParabolic.IsLanglandsTriplet`, `LanglandsQuotientUniqueStatement`, `LanglandsQuotientInjectiveStatement`, `LanglandsQuotientExhaustiveStatement`, `LanglandsClassificationStatement` | `Langlands.Representation.LanglandsClassification.LanglandsTriplet`, `…LanglandsClassificationStatement` | shape: §2.7, S7.1 |

## 4. Dependency tree

Items are listed in dependency order: every input of an item is listed before it, and
the work packages are taken in the order WP1, …, WP13, except that WP14 comes after
S13.3 and before S13.4, its consumer. A second exception: the definitions D13.1, D13.1′ and D14.1
use only items of WP1 and WP5, and they are inputs of D7.1′–D7.1‴ and D7.2 in WP7 (and,
through them, of S6.1′ and S13.1′). They are listed with their other consumers in WP13
and WP14, and the items of WP7 that use them are worked after them. They are grouped into packages
of a size that can be checked as one unit. `D` marks a definition, `S` a statement (a
`Prop`-valued `def` to be stated and then proved), `B` a consumer bridge. Each item
gives its Lean name and module (in `Langlands/Representation/RealReductive/`, namespace
`Langlands.RealReductive`), its inputs, its source, its scope (§1.7: *general*, *inner
type* or *connected real points*) and the instances it specializes to (`ℝ` =
`GL_n(ℝ)`, `ℂ` = `GL_n(ℂ)`, `U` = `U(p,q)` and the Library's `U(n-1,1)`, `GU` = the
Harris similitude group `harrisSimilitude D C`); these four instances have connected real
points (S3.2), so every scope applies to them. The generic `similitudeReal σ h` is in
the general scope only (§1.7, second example). Definitions, and statements with no scope label, are general. Sources not readable in the shared literature are marked **missing**.
Modules: an item names its module after a dash (`— Module`). A statement entry `S…`
without one is placed in a module of its own name, `…RealReductive.<Name>` for the
declaration `<Name>` (for instance `…RealReductive.CartanDecompositionStatement`), one
statement per module as in the Library's statement modules (§3.6). Where §2 names a
module for the statement (for instance `…RealReductive.LanglandsClassification` in
§2.7), that module is used instead. Inputs: every item lists its direct inputs, the
earlier items and the Library or Mathlib declarations it uses.

### WP1. The structure and its derived data (definitions)

- D1.1 `polynomialFunctions`, `RealReductiveGroup` — `Basic`. Inputs: Mathlib
  `Algebra.adjoin`, Library `Langlands.Shimura.AlgebraInvolution`, `IsPositive`.
  Source: Wallach 1988, 2.1.1, p. 42; Knapp 1986, §I.1, p. 3. Instances: all.
  Overlap: the Library's polynomially defined matrix groups,
  `Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined` (module
  `Langlands.Group.AlgebraicMatrixPowers`), are the matrix form of `equations` and
  `mem_hull`. Through the left regular representation of §1.2 the hull becomes such a
  group, stable under transpose (S1.2 (0)), and the Library's polar results apply to it
  (S1.1, S1.2). The open subgroup `G` and its exponential charts are not covered by
  them (S1.2 (2)–(3)).
- D1.2 `RealReductiveGroup.cartanUnits`, `cartan`, `maximalCompact` — `Basic`. Inputs:
  D1.1. Source: Wallach 1988, 2.1.1 and 2.1.5, pp. 42 and 44. Instances: `O(n)`, `U(n)`,
  `U(p) × U(q)`, `K` of §1.4.
- D1.3 `moduleNormedAlgebra`, `lieAlgebra`, `expChartedSpace`, `exp` — `LieAlgebra`.
  Inputs: D1.1, `Langlands.LinearLieGroup.lieSubmodule`,
  `isExpLieAlgebra_of_isClosed`, `IsExpLieAlgebra.chartedSpace`. Source: Wallach 1988,
  2.1.1 and 2.1.4, pp. 42–43. Instances: `𝔤𝔩_n(F)`, `𝔲(p,q)`, the similitude Lie algebra
  (bridge to `CentralSimpleUnitaryData.realLieAlgebra`, S1.9).
- D1.4 `complexLieAlgebra`, `kAlgebra`, `pSpace`, `envelopingCenter` — `LieAlgebra`.
  Inputs: D1.3, Mathlib `LieAlgebra.ExtendScalars`, `UniversalEnvelopingAlgebra`.
  Source: Wallach 1988, 2.1.4, p. 43.
- D1.5 `harishChandraPair` — `Pair`. Inputs: D1.2–D1.4,
  `Langlands.Archimedean.HarishChandraPair`. Source: Knapp–Vogan 1995, (1.64), p. 67.
- D1.6 `splitComponent`, `zeroGroup`, `HasCentralCharacter`, `TestFunction R χ`
  (`C_c^∞(G, χ)`) — `SplitComponent`. Inputs: D1.1–D1.3. Source: Wallach 1988,
  2.2.1–2.2.2, pp. 48–49; Borel–Wallach 2000, 0.2.7 and 0.3.2, pp. 4–5;
  Clozel–Delorme 1985, remark on p. 387.
- D1.7 `adjoint`, `complexAdjoint`, `IsInnerType`, `IsConnectedRealPoints` —
  `InnerType`. Inputs: D1.1, D1.3, D1.4,
  `Langlands.LinearLieGroup.IsExpLieAlgebra.adjoint`, Mathlib `NormedSpace.exp`,
  `connectedComponent`. Source: Borel–Wallach 2000, 0.3.1, p. 5 (connected type);
  Wallach 1988, 2.2.1, p. 48 (`G⁺`); Clozel–Delorme 1990, Introduction, p. 193, and §1.2,
  p. 197; Vogan 1981, Definition 0.1.2, pp. 2–3. Definitions of §1.7.

### WP2. Structure theory (statements)

- S1.2 `CartanDecompositionStatement` — `CartanDecomposition`: `K × 𝔭 → G`,
  `(k, X) ↦ k exp X`, is a homeomorphism (a diffeomorphism for the exponential charts).
  Route, through the polynomial matrix hull. (0) *Matrix hull.* Let `L : 𝔸 → M_N(ℝ)`
  be the left regular representation in an orthonormal basis for `Tr(L_{x†y})` (§1.2),
  so that `L(u†) = L(u)ᵀ`, and let `H_mat = L(hull) ⊆ GL (Fin N) ℝ`. Then `H_mat`
  satisfies the Library's `Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined`
  (module `Langlands.Group.AlgebraicMatrixPowers`: membership cut out by polynomials in
  the matrix and inverse entries). Its equations are those of `R` composed with a linear
  left inverse of `L`, together with the linear equations of the subspace `L(𝔸)`; an
  invertible matrix in the subalgebra `L(𝔸)` has its inverse in `L(𝔸)` (Cayley–Hamilton),
  so it is `L(u)` for a unit `u`. `H_mat` is stable under `star` by `dagger_mem_hull`, and
  `L ∘ toUnits` is a closed embedding of `G`, since `G` is open, hence closed, in its
  hull. (1) *Polar factors in the matrix hull (in the Library).* For `h ∈ H_mat`,
  `Langlands.Group.InternalPolarFactors.exists_unitary_posDef_factors` (module
  `Langlands.Group.InternalPolarFactors`; `exists_unitary_posDef_factors_of_range` is
  the same for a faithful realization with this range) gives `h = k a` with `k, a ∈ H_mat`,
  `k` orthogonal and `a` the positive definite square root of `hᵀh`. Moreover
  `Langlands.Group.AlgebraicPolar.positivePower_mem` (module
  `Langlands.Group.AlgebraicPolar`) keeps every real power `positivePower (hᵀh) _ t` in
  `H_mat`. This is the Library's form of the interpolation argument for real powers
  (Borel's §6.3, the source of those modules). (2) *Passage to the open subgroup (not
  in the Library).* For `g ∈ G` and `h = L(toUnits g)`, the map
  `t ↦ positivePower (hᵀh) _ (t/2)`, `t ∈ [0, 1]`, is a path from `1` to `a` in `H_mat`.
  So `a` lies in the identity component of the hull, which is contained in `G` because
  `G` is open in its hull. Hence `a` and `k = h a⁻¹` come from `G`, and `k ∈ K`.
  (3) *Passage to the exponential charts (not in the Library).*
  `positivePower p _ t = exp(tX)` for the unique symmetric `X` with `exp X = p`, both
  being diagonal in one orthonormal eigenbasis. `X ∈ 𝔭`, since `exp tX ∈ G` for every
  real `t`. The map `(k, X) ↦ k exp X` is a continuous bijection `K × 𝔭 → G`, and its
  inverse `g ↦ (g exp(−X), X)` with `X = ½ log(g†g)` is continuous because the
  logarithm is continuous on positive definite elements. For the exponential charts of
  D1.3 it is a diffeomorphism. Inputs: D1.1 (polynomial equations, hull, open range),
  D1.2, D1.3 (`exp`, the exponential charts), D1.4 (`𝔭`), Library
  `Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined`,
  `Langlands.Group.AlgebraicPolar.positivePower_mem`,
  `Langlands.Group.InternalPolarFactors.exists_unitary_posDef_factors`,
  `Langlands.LinearLieGroup.IsExpLieAlgebra.chartedSpace`, Mathlib `NormedSpace.exp`.
  Source: Wallach 1988, Lemma 2.1.5, p. 44, and Theorem 2.1.8 (1), p. 46.
- S1.1 `MaximalCompactStatement`: `K` is compact and
  `Langlands.CompactIwasawa.IsMaximalCompact K`. Route: compactness is
  `Langlands.Group.MatrixCartanInvolution.isCompact_cartanUnitary` for the realization
  `L ∘ toUnits` of S1.2 (0). Maximality is
  `Langlands.Group.MatrixPolarCompact.maximalCompactOfClosedPolar` (module
  `Langlands.Group.ClosedPolarCompact`), applied to the closed embedding `L ∘ toUnits`
  with the polar factors `g = k a` of S1.2 (2) (`k ∈ K`, `a` positive definite). It
  returns the orthogonal preimage, which is `K`, as a compact subgroup contained in no
  larger compact subgroup. For the matrix hull itself the Library gives this directly,
  `Langlands.Group.InternalPolarFactors.maximalCompactOfPolynomialStarClosed`; the
  passage to `G` is S1.2 (2). Inputs: D1.2, S1.2, Library
  `Langlands.Group.MatrixCartanInvolution.isCompact_cartanUnitary`,
  `Langlands.Group.MatrixPolarCompact.maximalCompactOfClosedPolar`. Source: Wallach
  1988, 2.1.5, p. 44 (`K₀ = G₀ ∩ O(n)` compact); Borel–Wallach 2000, 0.3.3, p. 5.
- S1.3 `IwasawaDecompositionStatement` — `IwasawaDecomposition`: `A₁ × N₁ × K → G` is a
  diffeomorphism for a maximal abelian `𝔞 ⊆ 𝔭` and a positive system of restricted
  roots. Route: the operators `ad X`, `X ∈ 𝔞`, are self-adjoint for the inner product
  `⟨X, Y⟩ = tr(X^† Y)` of D1.3. They are simultaneously diagonalizable, which gives the
  restricted-root decomposition, `𝔫₁` and `𝔤 = 𝔨 ⊕ 𝔞 ⊕ 𝔫₁`. The group decomposition then
  follows from S1.2 as in Wallach. Inputs: D1.2, D1.3, D1.4, S1.1, S1.2, Mathlib
  `LinearMap.IsSymmetric` (simultaneous diagonalization of commuting self-adjoint
  operators). Source: Wallach 1988, 2.1.6–2.1.7, pp. 44–45, and Theorem 2.1.8 (2),
  p. 46.
- S1.7 `InnerTypeStatement` (scope *general*): (i) under `IsInnerType`, `Ad(g)` fixes
  `𝔷(𝔤)` pointwise; (ii) under `IsInnerType`, `Ad(g)` fixes `Z(𝔤_ℂ)` pointwise; (iii)
  `IsConnectedRealPoints` implies `IsInnerType`. Inputs: D1.7, S1.2. Source: §1.7
  (elementary for (i)–(ii)); Borel 1991, Corollary 18.3, p. 220 (density of real
  points), for (iii). The inheritance by `⁰G` is part of S1.4, that by Levi subgroups
  part of S5.1′.
- S1.4 `SplitComponentProductStatement` (scope *inner type*, except (o), which is
  *general*). Let `H` be the hull of `R`, so that `G` is an open subgroup of `H`, and
  `𝔞_G = 𝔭 ∩ 𝔷(𝔤)`, so that `A_G = S = exp 𝔞_G`.
  (o) *Character-square hulls.* Let `H'` be a `†`-stable subgroup of `𝔸ˣ` cut out by
  polynomial equations, and `𝔞` a space of pairwise commuting `†`-symmetric elements of
  `𝔸` with a basis `X_1, …, X_d` such that each left multiplication `L_{X_i}` on `𝔸`
  has integral eigenvalues `λ`, with eigenspaces `E_λ(X_i)`. Let
  `Z(𝔞) = {u ∈ 𝔸ˣ : uX_i = X_i u for all i}` be the centralizer in `𝔸ˣ`, and put
  `χ_i(u) = ∏_λ det(L_u|_{E_λ(X_i)})^λ` for `u ∈ Z(𝔞)`. Each such `L_u` preserves the
  `E_λ(X_i)`, so `χ_i` is a character of `Z(𝔞)`, and `χ_i(u)² = 1` is a polynomial
  equation once the denominators of negative `λ` are cleared. Let
  `Z_{H'}(𝔞) = H' ∩ Z(𝔞)`, cut out by the equations of `H'` and the linear equations
  `hX_i − X_i h = 0`, and restrict the `χ_i` to it. So
  `H'_𝔞 = {h ∈ Z_{H'}(𝔞) : χ_i(h)² = 1 for all i}` is cut out in `𝔸ˣ` by polynomial
  equations. It is `†`-stable: the `X_i` are `†`-symmetric, and `χ_i(h†) = χ_i(h)`,
  since `L_{h†}` is the adjoint of `L_h` for the positive form `tr L_{xy†}`. For
  `b ∈ 𝔞`, `exp b ∈ Z(𝔞)` (the elements of `𝔞` commute), whether or not it lies in
  `H'`, and `χ_i(exp b) = exp tr(L_{X_i} L_b)`; and `(X, b) ↦ tr L_{Xb}` is positive
  definite on `†`-symmetric elements because `†` is positive. So `χ_i(exp b)² = 1` for
  all `i` forces `b = 0`. For `𝔞 = 𝔞_G` such a basis exists; write `H₀` for `H'_𝔞`
  with `H' = H` and `𝔞 = 𝔞_G`.
  (i) `A_G` is central, and `G = ⁰G × A_G` as topological groups.
  (ii) `⁰G = G ∩ H₀`, `⁰G` is open in `H₀`, and `toUnits(⁰G)` is stable under `†`. So
  `⁰G`, with the hull `H₀` and its equations from (o), the restricted embedding and the
  same `†`, satisfies the fields of §1.1; it is the real reductive group D1.8, of inner
  type (`𝔤_ℂ = ⁰𝔤_ℂ ⊕ 𝔰_ℂ` with `𝔰` central) with compact centre. The hull of `R`
  does not serve: for `GL₁(ℝ)` it is `ℝˣ`, cut out by no equations, and `⁰G = {±1}` is
  not open in it, while (o) gives `X_1 = 1`, `χ_1(h) = h` and `H₀ = {±1} = ⁰G`.
  Route. For the basis in (o) with `𝔞 = 𝔞_G`: the `L_X`, `X ∈ 𝔞_G`, commute and are
  self-adjoint for `tr L_{xy†}`, so the Zariski closure `T` of `A_G` in `𝔸ˣ` is an
  `ℝ`-split diagonalizable group. `T` lies in `H`, which is Zariski closed and contains
  `A_G`. It commutes with `exp 𝔤`, which commutes with `A_G` because
  `𝔞_G ⊆ 𝔷(𝔤)`. It consists of `†`-symmetric elements, a Zariski-closed condition that
  holds on `A_G`. So its Lie algebra lies in `𝔷(𝔤) ∩ {X : X† = X} = 𝔞_G` (`G` is open
  in `H`, so `H` has Lie algebra `𝔤`), and it is `𝔞_G`. This Lie algebra is spanned by
  the differentials of the cocharacters of `T`, which act on `𝔸` with integral
  eigenvalues (Borel 1991, 8.5–8.7, pp. 114–115). For (ii): `G ⊆ Z_H(𝔞_G)` by (i), and
  each `χ_i` restricts to a continuous character of `G`, so `⁰G ⊆ H₀` by the definition
  of `⁰G` (D1.6). Conversely, write `g ∈ G ∩ H₀` as `g = m a` by (i). Then
  `χ_i(g)² = χ_i(a)²`, so `a = 1` by (o). `⁰G` is open in `H₀` because `G` is open in
  `H`. It is `†`-stable because `G` is (`dagger_mem_range`) and `H₀` is. Inputs: D1.1,
  D1.6, D1.7, S1.7 (i). Source: Wallach 1988, 2.2.1–2.2.2, pp. 48–49
  (the Lemma of 2.2.2: `S × ⁰G⁺ → G⁺` is a surjective isomorphism, where
  `G⁺ = {g | Ad(g)|_𝔷 = 1}`; `G = G⁺` under inner type by S1.7 (i)); Borel–Wallach 2000,
  0.3.1–0.3.2, p. 5 (under connected type); Wallach 1988, 2.2.3, p. 49 (the slices
  `⁰GL(n,ℝ) = {det² = 1}` and `⁰GL(n,ℂ) = {|det| = 1}`, which are the hulls `H₀` of (o)
  intersected with `G`) and 2.2.4, p. 49 (a subgroup given by an algebraic condition
  invariant under adjoints is again a real reductive group); Borel 1991, 8.5–8.7,
  pp. 114–115 (split tori and their cocharacters). The example of §1.7 shows that the
  inner-type hypothesis cannot be dropped in (i). Instances: for `harrisSimilitude D C`
  the Library already has the product, as
  `Langlands.Shimura.KottwitzReal.splitCentreContinuousEquiv :
  (positiveRealScalars × normOne σ) ≃ₜ* σ.Points ℝ` (module
  `Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`), a topological group isomorphism
  whose underlying multiplicative equivalence is `splitCentreEquiv`,
  `(r, g) ↦ scalarPoint σ r · g`, with inverse `g ↦ (scale σ g, normalized σ g)`.
  Under the identifications of S1.9 (`⁰G = normOne σ`, `A_G(ℝ)⁰` the image of
  `positiveRealScalars` under `scalarPoint`), S1.4 for this instance is
  `splitCentreContinuousEquiv`, and the bridge transports it rather than reproving it.
- D1.8 `zeroReductive hR : RealReductiveGroup 𝔸 R.zeroGroup` (for
  `hR : R.IsInnerType`): the structure of S1.4 (ii) on `⁰G`, with `hull := H₀`, the
  equations of S1.4 (o) (those of `R`, the commutation equations with the `X_i` and the
  cleared equations `χ_i(h)² = 1`), the restriction of `toUnits` and the same `†`; the
  fields `mem_hull` and `dagger_mem_hull` come from S1.4 (o), and `range_le`,
  `isOpen_range` and `dagger_mem_range` from S1.4 (ii) —
  `SplitComponent`. Every statement that applies a result to `⁰G` as a real reductive
  group uses this structure (S1.5, S6.1, S6.1′, S10.2, S10.3). Inputs: D1.1, D1.6, S1.4.
  Source: Wallach 1988, 2.2.2–2.2.4, pp. 48–49.
- S1.6 `HarishChandraPairCompatibleStatement`: `R.harishChandraPair.IsCompatible`, with
  the genuine tangent relation. Inputs: D1.5, S1.2. Source: Knapp–Vogan 1995, (1.64),
  p. 67.
- S1.8 `GroupSchemeRealPointsStatement`: the real points of a connected reductive
  group scheme over `ℝ` carry a `RealReductiveGroup` structure inducing
  `Langlands.GroupScheme.realSmoothAffineLieGroup`. Most of it is in the Library
  (§3.4); the statement is the remaining bridge. Let `G` be a connected reductive group
  scheme over `ℝ` and `X = G.affinePoints (CommAlgCat.of ℝ ℝ)`, with the
  regular-function evaluation topology.
  (1) *Realization.* `SelfAdjointRealization.realization ℝ G hG`, of size
  `d = realizationDim ℝ G hG`, is a closed matrix representation `ρ` whose image
  `ρ.affineMatrix (CommAlgCat.of ℝ ℝ)` on actual points is stable under conjugate
  transpose, here the transpose (`realization_spec`; Mostow's theorem). By
  `isClosedEmbedding_affineMatrix`, `ρ` is a closed embedding `X → GL_d(ℝ)`.
  (2) *Structure.* Take `𝔸 = M_d(ℝ)` with `† = ᵀ`, which is positive
  (`Tr_{𝔸/ℝ}(L_{xᵀx}) = d · tr(xᵀx) > 0` for `x ≠ 0`), `toUnits = ρ.affineMatrix`
  (into `GL_d(ℝ) = M_d(ℝ)ˣ`), and `hull` its range. Then `range_le` and `isOpen_range`
  hold trivially, and `dagger_mem_hull` and `dagger_mem_range` are the stability in (1).
  The equations come from `mem_affineMatrix_range_iff_equations`, which cuts out the
  range by polynomials `p(g, g⁻¹)` in matrix and inverse-matrix entries. D1.1 asks for
  polynomials in the entries of `g` alone. Since `g⁻¹ = adj(g) / det g`,
  `det(g)^m p(g, g⁻¹)` is a polynomial `p̃(g)` in the entries when `m` is at least the
  degree of `p` in the inverse entries. As `det g ≠ 0` on `GL_d(ℝ)`, the `p̃` have the same
  zero set there, so `equations = {p̃}` satisfies `mem_hull`.
  (3) *Cartan involution and `K`.* `θ(g) = (gᵀ)⁻¹` is
  `Langlands.Group.MatrixCartanInvolution.cartan` with `a = 1` (`cartanCenter 1 = 1`),
  and its fixed points, the preimage of `O(d)`, form
  `ρ.affineUnitarySubgroup`. This is the value of `ρ.affineMaximalCompact`
  (`affineMaximalCompact_val`), a maximal compact subgroup of `X`. So `K` of S1.1 for
  this instance is the Library's maximal compact subgroup.
  (4) *Lie charts.* `realSmoothAffineLieGroup` lives on `RingPoint ℝ G.X ℝ`, which
  `affinePointsRingPointHomeomorph` identifies homeomorphically with `X`. For its charts,
  a map into `X` is smooth exactly when every regular function composed with it is
  smooth (`realSmoothAffine_contMDiff_iff_coordinateSmooth`). Since `ρ` is a closed
  immersion, its coordinate ring is generated by the matrix entries of `ρ` and
  `det(ρ)⁻¹`, so this is smoothness of the matrix-valued map `ρ ∘ p`. For the
  exponential charts of D1.1, on the closed subgroup `ρ(X)` of `GL_d(ℝ)`, smoothness of
  a map is also smoothness of its matrix values: the inclusion into `M_d(ℝ)` is smooth
  (`LinearLieGroup.IsExpLieAlgebra.contMDiff_val`), and a map with smooth matrix values
  is smooth (`IsExpLieAlgebra.contMDiffAt_of_val`, module
  `Langlands.Geometry.Manifold.LinearLieGroup.Basic`). So the identity of `X` is smooth in
  both directions: the two manifold
  structures agree, and the structure induces `realSmoothAffineLieGroup`.
  What S1.8 adds to the Library: the assembly of the structure in (2), with the clearing
  of inverse entries; the identification of `θ` and `K` in (3); and the chart comparison
  in (4). Inputs: D1.1, D1.3, S1.1, Library `realSmoothAffineLieGroup`,
  `IsConnectedReductive`, `connectedReductiveSelfAdjointRealizationStatement`,
  `isClosedEmbedding_affineMatrix`, `mem_affineMatrix_range_iff_equations`,
  `affineMaximalCompact`, `MatrixCartanInvolution.cartan`,
  `affinePointsRingPointHomeomorph`, `realSmoothAffine_contMDiff_iff_coordinateSmooth`
  (§3.4). Source: Borel–Wallach 2000, 0.3.1, p. 5 (definition); Mostow 1955,
  Theorem 7.2, p. 55 (an algebraic group of automorphisms of a real vector space is
  self-adjoint for some positive definite form if and only if it is fully reducible,
  which a reductive group is in characteristic `0`), the classical source of the
  Library's realization. Not used by the consumers of §5; listed so that the
  group-scheme theory of the Library reaches the general notions.

### WP3. Instances and their identifications

- D3.1 `glReal`, `glComplex` — `Instances.GeneralLinear`. Inputs: D1.1,
  `Langlands.GeneralLinear`, `Langlands.Shimura.trace_mulLeft_conjTranspose_mul_self_pos`.
  Source: Wallach 1988, Examples 2.1.2 (1), (3), p. 42.
- D3.2 `unitaryGroup n p` (`U(p,q)`, `q = n - p`, in `Unit → M_n(ℂ)`: the unitary
  group of `signatureAdjoint n p`, `J_{p,q} = signatureMatrix n p = diag(1_p, -1_q)`,
  equations `ℓ(X J_{p,q} X* J_{p,q} - 1) = 0`, `K = U(p) × U(q)`), with
  `clozelNoncompactUnitary` for `(ClozelRealPlace.noncompactInvolution n).unitary`, the
  case `p = n - 1` with `K = harrisUnitaryK n Unit ()`, and the case `p = n` for
  `ClozelRealPlace.compactInvolution n` — `Instances.Unitary`. Inputs: D1.1,
  `Langlands.Shimura.piConjTranspose_isPositive`, `signatureMatrix`,
  `signatureAdjoint`, `harrisUnitaryK`. Source: Wallach 1988, Example 2.1.2 (7), p. 43.
- D3.3 `similitudeReal σ h` and `harrisSimilitude D C` — `Instances.Similitude`.
  Inputs: D1.1, `Langlands.Shimura.AlgebraInvolution.Points`, `ComplexHom.twist`,
  `PositiveComplexHom`, `CentralSimpleUnitaryData.realPositiveKottwitzHom`. Source:
  Kottwitz 1992, §1, pp. 654–655 (the group and `h₀`); Wallach 1988, 2.1.1.
- S3.1 `GeneralLinearStructureStatement`: for D3.1, `K = O(n)`, resp. `U(n)`,
  `⁰G = {|det| = 1}`, `A_G = ℝ_{>0}`, `𝔤 = 𝔤𝔩_n(F)`; for D3.2, `⁰G = G`. Inputs:
  D3.1, D3.2, D1.2, D1.3, D1.6. Source:
  Wallach 1988, 2.1.2, pp. 42–43, and Examples 2.2.3, p. 49.
- S3.2 `InstancesConnectedRealPointsStatement`: D3.1, D3.2 and `harrisSimilitude D C`
  satisfy `IsConnectedRealPoints`, hence `IsInnerType` (S1.7 (iii)). The generic
  `similitudeReal σ h` is not covered: it need not be of inner type (§1.7, second
  example), and a statement of scope *inner type* or *connected real points* is applied
  to it only with an explicit `IsConnectedRealPoints` hypothesis. Inputs: D3.1–D3.3,
  D1.7, S1.7. Source: §1.7 (for `GL_n(ℝ)`: `GL_n(ℝ)⁺` is a non-empty open subset of
  `M_n(ℝ)`; for `GL_n(ℂ)` and `U(p,q)`: the group is connected and equal to the hull; for
  the Harris similitude group: `σ = D.rationalInvolution` is of the second kind,
  `G = σ.Points ℝ` is the hull, and it is the group of real points of the connected
  unitary similitude group, whose identity component of real points is Zariski dense by
  Borel 1991, Corollary 18.3, p. 220; Kottwitz 1992, §1, pp. 654–655, for the group and
  the involution of the second kind).

### WP4. Representations and Harish-Chandra modules

- D4.1 `IsJointlyContinuous`, `IsTopologicallyIrreducibleLC`, `IsAdmissibleLC` (the
  locally convex predicates of §2.1), `HilbertRepresentation`, `FrechetRepresentation`,
  `HilbertRepresentation.IsEquivalent`, `IsIrreducible` (topological), `IsUnitary` —
  `Representation`. The three predicates need only a topological complex module;
  `FrechetRepresentation` asks for a Hausdorff, complete, first countable, locally
  convex uniform additive group (§2.1). Inputs: `Langlands.Archimedean.IsContinuousRepresentation`,
  `IsTopologicallyIrreducible`, `intertwiners`, Mathlib `LocallyConvexSpace`,
  `IsUniformAddGroup`, `CompleteSpace`, `T2Space`, `FirstCountableTopology`.
  Source: Borel–Wallach 2000, 0.2.1–0.2.4, pp. 3–4.
- S2.0 `LocallyConvexPredicatesNormedStatement` — `Representation`: for a complex normed
  carrier, `IsJointlyContinuous`, `IsTopologicallyIrreducibleLC` and `IsAdmissibleLC`
  are `Langlands.Archimedean.IsContinuousRepresentation`, `IsTopologicallyIrreducible`
  and `IsAdmissible` (by `Iff.rfl`: the formulas coincide). Inputs: D4.1,
  `Langlands.Archimedean.IsAdmissible`. Source: §2.1 (definitional).
- D4.2 `HasLieDerivativeFrechet` (the punctured limit `𝓝[≠] 0` of the difference
  quotients), `lieDerivativeFrechet` (its value, by `limUnder`, used on the domain where
  `HasLieDerivativeFrechet` has a witness, which is unique as the carrier is Hausdorff),
  `smoothVectorsFrechet` (the vectors all of whose iterated derivatives exist, with
  continuous orbit maps), `IsContinuousOnSmoothVectorsFrechet` — `SmoothVectors`, for
  `FrechetRepresentation` carriers. Inputs: D1.3, D4.1, Mathlib `Seminorm`,
  `Filter.Tendsto`, `nhdsWithin`, `limUnder`. Source: Borel–Wallach 2000, 0.2.3, p. 3;
  Knapp 1986, §III.3, p. 51.
- D4.3 `IsGKModule` (alias of the pair's), `harishChandraSpace`,
  `IsHarishChandraModuleOf` — `HarishChandraModule`. The space is the submodule
  `V_K ∩ V^∞`. The predicate requires the supplied actions on that submodule to agree
  with `π(k)` and `lieDerivativeFrechet R π X` on `k ∈ K` and `1 ⊗ X`, respectively,
  and to satisfy `R.IsGKModule` (§2.3). It uses D1.5, D4.1, D4.2 and
  `Langlands.Archimedean.kFiniteVectors`. See Borel–Wallach 2000, 0.2.4–0.2.6,
  printed pp. 3–4.
- D4.3′ `tensorKRepresentation`, `tensorLieAction`, `generalizedEigenspace`,
  `IsTensoringImage` — `TensoringFunctor`. Zuckerman's tensoring functor, on pairs of
  actions in the form of the Library's `(𝔤, K)`-modules (`ρ : Representation ℂ K V` and
  a Lie homomorphism `π : 𝔤_ℂ → End V`, as in `IsGKModule`). For `(ρ_X, π_X)` on `X`
  and `(ρ_F, π_F)` on a finite-dimensional `F`, `X ⊗ F` carries `ρ_X ⊗ ρ_F`
  (`tensorKRepresentation`, Mathlib `Representation.tprod`) and
  `Y ↦ π_X(Y) ⊗ 1 + 1 ⊗ π_F(Y)` (`tensorLieAction`, a Lie homomorphism). This is Knapp's
  `(·) ⊗ F`. For `χ : Z(𝔤_ℂ) → ℂ` (`envelopingCenter`, D1.4),
  `generalizedEigenspace π χ` is the subspace of the `v` such that every
  `z ∈ Z(𝔤_ℂ)` has `(π(z) − χ(z))ⁿ v = 0` for some `n`, with `π` extended to
  `U(𝔤_ℂ)`. The comparison with Knapp is made in Knapp's setting of §X.9, a connected
  group `G` (so `K` is connected), where `Ad(k)` fixes `Z(𝔤_ℂ)` for every `k ∈ K`:
  there the action of `Z(𝔤_ℂ)` commutes with `K`, so on a Harish-Chandra module `V`
  (finitely generated and admissible) each generalized eigenspace is `K`-stable,
  `Z(𝔤_ℂ)` acts locally finitely and `V` is the direct sum of these subspaces
  (Proposition 10.41, p. 375, whose proof uses that commutation); there this block is
  Knapp's `p_χ V`, a `(𝔤, K)`-module. Without that hypothesis a generalized eigenspace
  need not be `K`-stable: on the standard complex representation of `O(2)`, the
  generator `J` of the abelian Lie algebra acts with eigenvalues `i` and `−i`, the
  character `χ(J) = i` selects one line, and a reflection in `O(2)` exchanges the two
  lines. For such pairs, and for pairs of actions that are not Harish-Chandra modules,
  the definition makes sense but is not compared with Knapp.
  `IsTensoringImage (ρ, π) (ρ_X, π_X) (ρ_F, π_F) χ`
  says that `(ρ, π)` on `V` is isomorphic to `p_χ(X ⊗ F)`: there is an injective linear
  map `T : V → X ⊗ F` intertwining the actions of `K` and of `𝔤_ℂ`, with range
  `generalizedEigenspace χ`. The predicate is stated for any pairs; when the range is
  not `K`-stable no `T` exists, so it does not assume that stability. Knapp's `ψ`
  (p. 378) is defined only for parameters `λ` and `μ` with `Re λ` and `μ` dominant for
  one common positive system, and the comparison carries that hypothesis: if
  `χ = χ_λ` (the `χ` of parameter `(λ, 0)`, D7.1‴, when `𝔞_G = 0`), `Re λ` and `μ`
  are dominant for the same positive system, `F` is irreducible with lowest weight `−μ`
  for that system, `X` is a Harish-Chandra module with the infinitesimal character
  `χ_{λ+μ}` and `G` is connected, then `p_{λ+μ} X = X` and the image is Knapp's
  `ψ_λ^{λ+μ}(X) = p_λ[X ⊗ F_{−μ}]p_{λ+μ}`. Without the common dominance the
  conditions are not Knapp's: for `SU(2)`, `λ = −2ω` and `μ = ω` with `X` trivial
  and `F` of lowest weight `−ω` for the positive root `2ω` meet the other conditions,
  but no positive system makes both parameters dominant. D7.2 applies the predicate to
  the Harish-Chandra modules (D4.3) of a discrete series and of a finite-dimensional
  representation of the identity component, with `λ` and `μ` dominant for the same
  positive system; their tensor product is a Harish-Chandra module. Inputs: D1.4, D1.5, `Langlands.Archimedean.HarishChandraPair`,
  `IsGKModule`, Mathlib `Representation.tprod`, `TensorProduct`,
  `UniversalEnvelopingAlgebra.lift`. Source: Knapp 1986, §X.9, pp. 374–379
  (Proposition 10.41, the decomposition of a Harish-Chandra module by generalized
  infinitesimal characters; p. 378, the functors `p_λ`, `(·) ⊗ F`, `φ` and `ψ`).
- S2.1 `SmoothVectorsAgreeStatement` — `SmoothVectors`: on Banach carriers
  `smoothVectorsFrechet` equals `Langlands.Archimedean.smoothVectors` for the
  exponential charts (as sets); for `v` in this common smooth-vector domain and every
  `X`, `HasLieDerivativeFrechet π X v (lieDerivative I π X v)` holds, so
  `lieDerivativeFrechet π X v = lieDerivative I π X v`; and
  `IsContinuousOnSmoothVectorsFrechet` is `IsContinuousOnSmoothVectors`. Inputs: D1.3,
  D4.2, `Langlands.Archimedean.smoothVectors`, `lieDerivative`,
  `IsContinuousOnSmoothVectors`, `Langlands.LinearLieGroup.IsExpLieAlgebra.contMDiff_iff_expG`. Source:
  Borel–Wallach 2000, 0.2.3, p. 3.
- S2.2 `GKModuleClassicalStatement`: for `R.harishChandraPair`, `IsGKModule` is the
  classical notion of Borel–Wallach 2000, 0.2.5, p. 4. Inputs: S1.6.
- S2.12 `HarishChandraModuleExistsStatement` — `HarishChandraModuleExists`. For every
  `R` and every `π : FrechetRepresentation G`, there are `ρ` and `dπ` with
  `IsHarishChandraModuleOf R π ρ dπ`. It uses D4.3 and S1.6. See Borel–Wallach 2000,
  0.2.4–0.2.5, printed pp. 3–4.
- S2.3 `AdmissibleFiniteVectorsSmoothStatement`. For admissible `π`, `V_K ⊆ V^∞`, so
  `harishChandraSpace R π` is all of `V_K`. For `(ρ, dπ)` satisfying
  `IsHarishChandraModuleOf R π ρ dπ`, `π` is irreducible iff `(ρ, dπ)` is irreducible.
  It uses D4.3. See Borel–Wallach 2000, 0.2.4, p. 3, and Knapp 1986, §VIII.2, p. 205.
- S2.4 `IrreducibleAdmissibleCharactersStatement`: an irreducible admissible `π` has a
  central character (scope *general*) and, if `R.IsInnerType`, an infinitesimal
  character (`Langlands.Archimedean.HasInfinitesimalCharacter`); without inner type,
  the `Ad(G)`-invariant elements of `Z(𝔤_ℂ)` act by scalars. Inputs: S2.3, S1.7 (ii)
  (elements of `Z(𝔤_ℂ)` then commute with the action of `K` and act on the irreducible
  Harish-Chandra module by scalars, Wallach 1988, 0.5.2–0.5.3, pp. 10–11). Source:
  Borel–Wallach 2000, 0.2.5 and 0.2.7, p. 4 (under connected type, 0.3.1). The example
  of §1.7 shows that the hypothesis cannot be dropped. Instances:
  `HasInfinitesimalCharacter` statements of the GL modules (§3.3).
- S2.4′ `InfinitesimalCharacterFiniteLengthStatement` (scope *inner type*): up to
  equivalence there are finitely many irreducible `(𝔤, K)`-modules with a given
  infinitesimal character `χ`, and every admissible `(𝔤, K)`-module `X` on which
  `Z(𝔤_ℂ)` acts by `χ` has finite length.

  **Finiteness of the irreducible classes.** Fix one minimal parabolic pair, with
  `𝔞` maximal abelian in `𝔭`. Use S1.2–S1.4 and D6.1 for the pair and S5.1–S5.1′
  for its Langlands decomposition. Here `M = Z_K(A)` is compact. In the Cartan
  decomposition of `Z_G(A)`, the positive factor has Lie algebra
  `𝔷_𝔤(𝔞) ∩ 𝔭 = 𝔞` by maximality, and the factorization `Z_G(A) = MA` then
  identifies `M` with `Z_K(A)`. The definitions of the pair and its
  smooth and Hilbert inductions are D4.3, D6.1–D6.2. By S1.7 (ii),
  `Langlands.RealReductive.innerType` gives `Z_G(𝔤) = Z(𝔤_ℂ)` in Wallach's
  notation.

  1. **Occurrence in the principal series.** S5.3a below puts every irreducible
     algebraic `(𝔤, K)`-module into one principal series for the chosen pair.
     Its occurrence forces the scalar infinitesimal character of that series
     (S5.5) to agree with the specified `χ`, since the injection intertwines
     the enveloping actions and its source is nonzero.
  2. **Finitely many inducing data.** S5.5a below bounds the pairs `(σ, ν)`
     up to equivalence of `σ`. The fixed `χ` gives a finite complex Weyl
     orbit in `(𝔱_ℂ ⊕ 𝔞_ℂ)^*`. Projection to `𝔞_ℂ^*` gives finitely many `ν`.
     Projection to `𝔱_ℂ^*`, with the compact highest-weight shift, gives
     finitely many irreducibles of `M⁰` that can occur in `σ|_{M⁰}`.
     Induction from the finite-index subgroup `M⁰` is finite-dimensional, so
     Frobenius reciprocity bounds the possible irreducibles of `M` over each
     of these `M⁰`-types.
  3. **Finite length of each series.** S5.3b below supplies finite generation and
     S5.2(c) supplies admissibility by compact Frobenius reciprocity. S2.4a
     then gives both chain conditions. In a module with a composition series,
     an irreducible submodule or subquotient is isomorphic to a factor of the
     series, by intersecting the series with the submodule and taking images
     in the quotient. Use `Langlands.Archimedean.gkCompositionSeries` on
     `GKStableSubspaces`; the resulting finitely many factors cover the
     irreducibles at `χ`.

  Wallach reduces from `K` to `K⁰` using the finite-coset induced module
  `I(V)` in Theorem 5.5.6, pp. 155–156. The route here keeps the full `K`
  throughout by using the algebraic subrepresentation theorem for the full
  group and counting extensions at the compact minimal `M`. The compact
  realization and multiplicity bound in S5.2(c) follow from `G = KP` and the
  compact induction model. The central character calculation in S5.5 is
  the enveloping-algebra projection calculation. The three inputs S5.3a,
  S5.5a and S5.3b and the length input S2.4a give their independent proofs
  below. Together these use the structural items and compact representation
  theory, without the tempered induction decomposition S5.4 or the
  classification that uses it.

  **Finite length at the specified character.** This follows from the first part. Let
  `V_1, …, V_r` be the irreducible classes with character `χ` and `τ_j` a `K`-type of
  `V_j`. In a chain `0 = X_0 ⊊ X_1 ⊊ ⋯ ⊊ X_ℓ ⊆ X` of submodules, each `X_k/X_{k-1}` has an
  irreducible quotient of a submodule generated by one `K`-finite vector (Zorn's lemma,
  the generating `K`-module being finite-dimensional). That quotient has character `χ`,
  so it is some `V_j`, and `τ_j` occurs in `X_k/X_{k-1}`. The `τ`-isotypic components
  are exact, so `ℓ ≤ ∑_j n_{τ_j}(X)`. Admissibility alone does not give finite length:
  the `K`-finite vectors of the regular representation of `U(1)` form an admissible
  module with one irreducible submodule for each integer. The algebraic inputs
  are D4.3, `IsGKSubmodule`, `GKStableSubspaces`, the Zorn argument in
  `Langlands.Archimedean.exists_isIrreducibleGKModule_quotient`, compact
  averaging in `Langlands.Archimedean.exists_lift_intertwiner_of_compact_mul_scalar`,
  and `Langlands.Archimedean.GKStableSubspaces.wellFounded_of_exists_intertwiner`.
  Source: Wallach 1988, Theorem 5.5.6, printed p. 155 (finitely many irreducible
  `(𝔤, K)`-modules with infinitesimal character `χ : Z_G(𝔤) → ℂ`, for his real
  reductive groups, with no connectedness), and 3.4.1, p. 82 (`Z_G(𝔤)` is the algebra of
  `Ad(G)`-invariants of `U(𝔤_ℂ)`). `Z_G(𝔤) ⊆ Z(𝔤_ℂ)` always, by invariance under `G⁰`,
  and equality holds under inner type by S1.7 (ii). *Lean form.* "Finite length" is
  stated as both chain conditions, `WellFoundedLT` and `WellFoundedGT`, on the
  subspaces stable under the actions of `K` and `𝔤_ℂ`, the Library's
  `Langlands.Archimedean.GKStableSubspaces ρ π` (module
  `…Archimedean.GKCompositionSeries`, with `IsGKSubmodule` from
  `…Archimedean.RealLargeLanglandsQuotientReduction`). The chain bound above gives both
  conditions. *Overlap.* The Library has two finiteness results that S2.4′ does not
  replace. (i) `Langlands.Archimedean.gkCompositionSeries : GKCompositionSeriesStatement`
  (module `…Archimedean.GKCompositionSeries`) is generic: for any group `K`, complex
  Lie algebra and pair of actions `ρ`, `π` on one space, the two chain conditions give
  a finite composition series of every interval of stable subspaces (Jordan–Hölder for
  modular lattices). It applies unchanged to the conclusion of S2.4′, which is how
  composition series of the Harish-Chandra modules of D4.3 are obtained. (ii)
  `Langlands.Archimedean.RealStandardFiniteLength.realStandardFiniteLength :
  RealStandardFiniteLengthStatement` (module `…Archimedean.RealStandardFiniteLength`) is
  GL-specific. It proves both chain conditions for `realStandardModule n ds` at
  `realRank ds = n`, with no infinitesimal character: the ascending one from finite
  generation over `U(𝔤𝔩_n(ℂ))` and Noetherianity, the descending one by pairing with
  the inverse principal series. `RealSmoothComparisonFiniteLengthStatement` (module
  `…Archimedean.RealSmoothComparisonFiniteLength`) consumes these chain conditions.
  S2.4′ is the general statement, for arbitrary admissible modules with an
  infinitesimal character and every `R` of inner type. For the real standard modules it
  is not needed, and it does not follow from (ii). (iii)
  `Langlands.Shimura.KottwitzReal.HarrisGKFinitenessStatement` (module
  `Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction`) is the first part of
  S2.4′ for the Harris similitude group, stated for the pair `(𝔤, K_∞)` and a character
  of the centre of `U(𝔤)` rather than for `(𝔤, K)`. It is an unproved input of
  `harrisDiscreteSeriesFinitenessReduction`, beside a submodule input and a
  determination input that allows a twist by the sign of the multiplier. The `(𝔤, K)`
  form records the action of the whole maximal compact subgroup `K` of `normOne σ`,
  including its elements of multiplier `-1`, which `K_∞` omits. This is why the direct
  route in §5.1 needs no twist; §5.1 compares the two routes.
- S2.4a `FinitelyGeneratedAdmissibleGKFiniteLengthStatement` (scope *inner type*).
  Every admissible `(𝔤, K)`-module finitely generated over `U(𝔤_ℂ)`
  satisfies both chain conditions, with no restriction on its infinitesimal
  character. Use `Langlands.Algebra.UniversalEnveloping.envelopingNoetherian`
  for the ascending condition and finite generation of submodules. For the descending condition use the
  contravariant Jacquet functor `V ↦ V^*[𝔫]` of Wallach 1988, 4.1.4–4.1.5,
  pp. 110–111, and Theorem 4.2.1, p. 112. The successive annihilators of a
  descending chain form an ascending chain in `V^*[𝔫]`, which has finite
  length as a Lie algebra module. Exactness and nonvanishing on nonzero modules
  detect every strict step. The proof of exactness uses Osborne's finite
  generation over `U(𝔫_ℂ)` (3.7.1–3.7.2, pp. 95–96) and the filtration lemma
  (0.6.4, pp. 14–15). Nonvanishing uses Casselman's theorem (3.8.3, pp. 98–100).
  Finite length on the Jacquet side uses the weight-space argument of
  4.1.3–4.1.4, pp. 109–110, and the finite Weyl orbit of a central character
  (3.2.3–3.2.4, pp. 78–79). These inputs use D4.3, S1.3, S1.7 and the minimal
  parabolic structure. They precede the principal-series finiteness argument.
- S2.10 `AnalyticMatrixCoefficientStatement` (scope *general*): matrix coefficients of
  smooth `K`-finite, `Z(𝔤_ℂ)`-finite vectors are real analytic and are determined by the
  `(𝔤, K)`-action. Let `(π, V)` be a `FrechetRepresentation` of `G` (D4.1) and `v` a
  vector of `smoothVectorsFrechet R π` (D4.2) that is `K`-finite and whose span under
  `R.envelopingCenter` (D1.4, acting by iterated derivatives) is finite-dimensional.
  (a) *Analyticity.* For every continuous linear functional `λ` on `V` and every
  `x ∈ G`, the function `Y ↦ λ(π(x · R.exp Y) v)` on `R.lieAlgebra` is real analytic at
  `0` (Mathlib `AnalyticAt ℝ`). (b) *Determination.* Let `(π', V')` be a second
  `FrechetRepresentation`, `X` a subspace of `V` of vectors as above that is stable under
  `π(K)` and the derivatives `dπ(Y)`, `Y ∈ 𝔤`, and `T` a linear map from `X` to the smooth
  `K`-finite vectors of `π'` intertwining the actions of `K` and of `𝔤`. Let `λ`, `λ'` be
  continuous linear functionals on `V`, `V'` with `λ(π(k) w) = λ'(π'(k) T w)` for all
  `k ∈ K` and `w ∈ X`. Then `λ(π(x) w) = λ'(π'(x) T w)` for all `x ∈ G` and `w ∈ X`.
  In particular the coefficients `x ↦ λ(π(x) w)` with `w` in the Harish-Chandra module
  of an admissible `π` are determined by that module and by the restrictions of the
  functionals `λ ∘ π(k)` to it, whatever the completion. *Proof outline.* (a) `f(x) =
  λ(π(x) v)` is smooth, with right derivatives `λ(π(x) dπ(D) v)`, `D ∈ U(𝔤)`. Let `C`
  be the Casimir element of a nondegenerate invariant form `B` on `𝔤`, `C_K` that of
  `𝔨`, and `Δ = C − 2C_K`, the sum of the squares of a basis of `𝔤` orthonormal for
  `−B(·, θ·)`. `C` is central and `C_K` acts on the finite-dimensional span of `π(K) v`,
  so `ℂ[Δ] v` is finite-dimensional and `p(Δ) f = 0` for a monic polynomial `p`. In
  exponential coordinates `p(Δ)` is an elliptic operator with analytic coefficients, so
  `f` is real analytic (analytic elliptic regularity). (b) `T` intertwines `U(𝔤)`, so
  `T w` again satisfies the hypotheses, and both sides are real analytic on `G` by (a).
  At `k ∈ K` their derivatives along `D ∈ U(𝔤)` are `λ(π(k) dπ(D) w)` and
  `λ'(π'(k) dπ'(D) T w) = λ'(π'(k) T dπ(D) w)`, equal by hypothesis since `dπ(D) w ∈ X`.
  So the two sides agree on the component `k G⁰`, and `G = K G⁰` (S1.2). Inputs: D1.3–D1.5,
  D4.1–D4.3, S1.2, Mathlib `AnalyticAt`, Library
  `Langlands.Analysis.scalarEllipticAnalyticity` (module
  `Langlands.Analysis.ScalarEllipticAnalyticityProof`). Source: Wallach 1988, 3.4.9,
  printed p. 85 (stated for Hilbert representations; the proof uses only the coefficient
  `c_{v,w}` and the equation `p(Δ) c_{v,w} = 0`, so it applies to every continuous
  functional on a Fréchet carrier), and Theorem 3.4.11 with its proof, printed pp. 85–86
  (infinitesimal equivalence determines the coefficients, through `G = K G⁰`). *Overlap.*
  For `GL_n` the analytic step is in the Library in two forms, for functions and for
  normed carriers. `Langlands.Global.ArchimedeanGL.jointFiniteAnalyticity :
  JointFiniteAnalyticityStatement K n` (module
  `Langlands.Global.ArchimedeanJointFiniteAnalyticityProof`): a smooth function on the
  archimedean `GL_n` of a number field `K` whose joint orbit under the centre of the
  enveloping algebra and the compact Lie algebra is finite-dimensional is real analytic.
  `Langlands.Archimedean.MixedOrbit.analyticOnNhd_orbitCoefficient` and
  `orbitCoefficient_eq_zero_of_stable` (module
  `Langlands.Representation.Archimedean.MixedOrbitCoefficient`): (a), and the vanishing on
  a component behind (b), for Banach representations of the mixed archimedean matrix
  model and vectors annihilated by a monic polynomial in the Cartan square sum. They do
  not treat Fréchet carriers or general `R`. *Consumer.* B12.8 applies (b) to the right
  regular representation on continuous functions and to the unitary representation of
  S2.11.
- S2.11 `UnitaryGlobalizationStatement` (scope *general*): Harish-Chandra's theorem
  that an infinitesimally unitary admissible module is the Harish-Chandra module of a
  unitary representation. Let `(ρ, π)` be a `(𝔤, K)`-module of `R.harishChandraPair`
  (`R.IsGKModule ρ π`, D1.5) that is admissible (`IsAdmissibleGKModule ρ`) and finitely
  generated (some finite set lies in no proper subspace stable under `ρ(K)` and
  `π(𝔤_ℂ)`), and `b : Langlands.InvariantPositiveForm ρ` a positive definite
  `K`-invariant Hermitian form with `b(π(Y) v, w) + b(v, π(Y) w) = 0` for `Y ∈ 𝔤`, the
  witness of `R.harishChandraPair.IsUnitarizable ρ π`. (a) *Existence.* There are a
  `HilbertRepresentation` `Π` of `G` with `IsUnitary Π`, actions `(ρ_Π, dΠ)` satisfying
  `IsHarishChandraModuleOf R Π.toFrechet ρ_Π dΠ`, and a linear isomorphism `e` of
  `V` onto `harishChandraSpace R Π.toFrechet` intertwining the actions of `K` and of
  `𝔤_ℂ`, with `⟪e v, e w⟫ = b(v, w)`. (b) *Uniqueness.* For two such pairs
  `(Π₁, e₁)`, `(Π₂, e₂)` there is a unitary `G`-equivariant isomorphism `U` of the two
  Hilbert spaces with `U ∘ e₁ = e₂`. For irreducible `V` two invariant positive forms are
  proportional (Schur's lemma for irreducible `(𝔤, K)`-modules, Wallach 1988, 3.3.2,
  p. 80), so `Π` is then unique up to unitary equivalence. *Proof outline.* (a)
  Wallach's proof for connected `G` (6.A.4.2, p. 221): `V` has finite length, and a
  submodule and its `b`-orthogonal complement split it, so one may assume `V`
  irreducible; then the Casimir operator acts by a scalar, as Lemma 6.A.4.1 (p. 220)
  requires. By Casselman's theorem `V` has a Hilbert
  realization `(π₁, H₁)` (Wallach 1988, Proposition 4.2.3 and Corollary 4.2.4, p. 113: an
  embedding into a principal series, the Jacquet-module argument of the route of S5.3,
  followed by the closure); with the norm of `b` the series `A(Y) v = ∑ Y^n v / n!`
  converges on `V` for small `Y` (Lemma 6.A.4.1), the operators `A(Y)` preserve `b` by
  the analyticity of S2.10 (a), extend to unitary operators of the completion `H` of
  `(V, b)`, and with the unitary extension of `ρ` they define `Π`. The passage from `G⁰`:
  apply the connected case to `G⁰`, whose maximal compact subgroup is `K⁰ = K ∩ G⁰`
  (S1.2), to `V` as a `(𝔤, K⁰)`-module, finitely generated and admissible by Wallach
  1988, 4.2.7, p. 114; then set `Π(k g₀) = ρ̄(k) Π⁰(g₀)` on `G = K G⁰`, with `ρ̄` the
  unitary extension of `ρ` to `H`. This is well defined and multiplicative once
  `ρ̄(k) Π⁰(g₀) ρ̄(k)⁻¹ = Π⁰(k g₀ k⁻¹)`; both sides are unitary representations of `G⁰`
  that agree on `K⁰` and differentiate on `V` to the same action, since
  `ρ(k) π(Y) ρ(k)⁻¹ = π(Ad(k) Y)`, so they are equal by S2.10 (b) for `G⁰`. (b) The
  closure `U` of `e₂ ∘ e₁⁻¹` is unitary, since both `e_i` are isometric for `b` with
  dense image (`K`-finite vectors are dense), and `K`-equivariant; S2.10 (b) applied to
  `Π₁`, `Π₂`, `T = e₂ ∘ e₁⁻¹` and the functionals `⟨e₂ w, U ·⟩`, `⟨e₂ w, ·⟩` gives
  `U Π₁(x) = Π₂(x) U` on `e₁ V`, hence everywhere. Inputs: D1.5, D4.1, D4.3, S1.2, S2.3,
  S2.10; for the Hilbert realization D6.1–D6.2, S5.2 and the embedding of the route of
  S5.3; Library `Langlands.InvariantPositiveForm` (module
  `Langlands.Representation.Unitary.Basic`),
  `Langlands.Archimedean.HarishChandraPair.IsUnitarizable`, `IsAdmissibleGKModule`.
  *Order.* The statement uses only the definitions of WP1 and WP4; its proof uses the
  principal series of WP6, so it is proved after WP6. Source: Wallach 1988, Lemma 6.A.4.1
  and Theorem 6.A.4.2, printed pp. 220–224 (for connected `G`); Proposition 4.2.3,
  Corollary 4.2.4 and 4.2.5, p. 113 (Hilbert realizations); Theorem 3.4.11, pp. 85–86
  (uniqueness); Harish-Chandra 1953, Theorem 8, p. 231, and Theorem 9, p. 233 (the
  original, for quasi-simple irreducible Banach representations of connected semisimple
  groups). *Overlap.* For the `GL_n(ℝ)` instance the Hilbert realization is in the Library:
  `Langlands.Archimedean.realHilbertGlobalization : RealHilbertGlobalizationStatement`
  (module `Langlands.Representation.Archimedean.RealHilbertGlobalizationProof`) realizes
  every irreducible admissible `(𝔤𝔩_(r+1)(ℝ), O(r+1))`-module as the compact-finite smooth
  vectors of an irreducible admissible Hilbert representation;
  `ComplexHilbertGlobalizationStatement` (module
  `Langlands.Representation.Archimedean.HilbertGlobalizationStatement`) states the same
  for `GL_(r+1)(ℂ)`, and the Library does not prove it. Neither gives a unitary
  realization. *The Casselman–Wallach extension.*
  `Langlands.Archimedean.realSmoothCasselmanWallachExtension :
  RealSmoothCasselmanWallachExtensionStatement` (module
  `Langlands.Representation.Archimedean.SmoothCasselmanWallachProof`) gives, for
  `GL_(r+1)(ℝ)`: if an irreducible admissible module `V` is identified with all
  compact-finite smooth vectors of a jointly continuous representation `R₁` on a complex
  Banach space, then every `(𝔤, K)`-map from `V` into the smooth vectors of a second such
  representation `R₂` extends to a continuous `G`-equivariant map of the smooth carriers.
  With `R₁` the unitary representation of (a) this would compare it with any Banach
  realization `R₂`. It is not enough for the function realizations
  `Langlands.NormalizedIntertwining.Archimedean.Block` of §5.10: a block is a space of
  smooth functions of moderate growth with right translation and no topology, and a
  Banach `R₂` containing its `K`-finite functions as smooth vectors would need one growth
  exponent for all of them, which the block's `moderateGrowth` field (one exponent for
  each function) does not provide; and it says nothing for `GL_n(ℂ)`. The family form,
  for holomorphic families of induced modules of `R` and of its finite central coverings,
  is S5.7. B12.8 needs no
  such extension. For a block with admissible `K`-finite module `X`, the form `b(u, ·)`
  restricted to `X` factors through the `K`-isotypic projection `E_τ` of the types `τ`
  of `u`, and `E_τ X` is finite-dimensional, so `b(u, w) = ∑_j a_j (E_τ w)(y_j)` for
  finitely many points `y_j`. That is an integral of `w` over the finitely many orbits
  `y_j K`, a continuous functional on continuous functions, and it is defined on every
  translate `R(x) w`. S2.10 (b) identifies its values on translates with the unitary
  coefficients `⟨u, Π(x) w⟩` (forms conjugate-linear in the first argument). The projection is also defined on the translates
  themselves: `E_τ (R(x) w) ∈ X` for `w ∈ X`, by the analyticity of S2.10 (a) on `G⁰`
  (the derivatives at `1` are `E_τ (R(D) w) ∈ E_τ X`) and `G = G⁰ K`, though B12.8 does not
  use this.
- S2.9 `GeneralLinearHarishChandraModuleBridgeStatement` — `Bridge.GeneralLinear`
  (scope *general*, instance `ℝ`): for `glReal (r + 1)` and a representation satisfying
  `Langlands.Archimedean.IsIrreducibleAdmissibleHilbertRepresentation ℝ (r + 1)`, the
  module with actions `(ρ, dπ)` satisfying `IsHarishChandraModuleOf R π.toFrechet ρ dπ`
  and the module on `smoothHilbertKFinite`
  given by `Langlands.Archimedean.realSmoothHilbertHarishChandraModule` have the same
  underlying space (both are `V_K ∩ V^∞`), the same action of `O(r+1)` and the same
  action of `𝔤𝔩_(r+1)(ℝ)`; hence the irreducibility in S2.3 for this instance is the
  Library's theorem. Inputs: D3.1, D4.3, S2.3,
  `Langlands.Archimedean.RealSmoothHilbertHarishChandraModuleStatement`,
  `realSmoothHilbertHarishChandraModule`. Source: Borel–Wallach 2000, 0.2.4–0.2.5,
  pp. 3–4 (the Harish-Chandra module of an admissible representation).
- S1.9 `HarrisSimilitudeBridgeStatement` — `Bridge.HarrisSimilitude`: for D3.3 with
  Harris data, `zeroGroup = normOne σ`; `A_G(ℝ)⁰` is the image of `positiveRealScalars`
  under `scalarPoint`; `K_∞ = A_G(ℝ)⁰ · (K_∞ ∩ K)` and `K_∞ ∩ G₁ = K_∞ ∩ K` has index
  at most two in `K`; `lieAlgebra ≅ D.realLieAlgebra` compatibly with `exp` and
  `D.pointsExp C`; `D.archimedeanPair C` restricted to `K_∞ ∩ K` is
  `R.harishChandraPair` restricted to `K_∞ ∩ K`; `IsSmoothReal` is smoothness for the
  exponential charts; `KottwitzReal.HasCentralCharacter` is D1.6; for a representation
  with a character of `A_G(ℝ)⁰` its `K_∞`-finite vectors are its `K`-finite vectors and
  `IsAdmissible` for `K_∞` is `IsAdmissible` for `K`; and every irreducible admissible
  Hilbert representation of `R` (after transport along an isometry of separable
  Hilbert spaces) underlies a `RealRepresentation D C`, the Lie action being the
  differential on `K_∞`-finite vectors; and the decomposition `G = ⁰G × A_G` of S1.4
  is `Langlands.Shimura.KottwitzReal.splitCentreContinuousEquiv` (with underlying
  `splitCentreEquiv`, module `Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`) under
  these identifications. *Overlap: the compact part.* Part of this is in the Library
  (§3.1), for the multiplier-one group or for groups whose multipliers are all positive.
  In the Harris matrix model: `harrisKInfinity_multiplier_pos` gives `ν > 0` on `K_∞`.
  `harrisKInfinityUnitaryProjection`, with `harrisKInfinityUnitaryProjection_inclusion`
  and `harrisKInfinityUnitaryProjection_compactInclusion`, gives `K_∞ = A_G(ℝ)⁰ · K_c`
  with `K_c = K_∞ ∩ ker ν` (`harrisUnitaryCompact`, inside the multiplier-one group
  `HarrisUnitaryGroup = ker ν`). `harrisUnitaryCompact_isMaximalCompact` makes `K_c` a
  maximal compact subgroup of `ker ν`.
  Through `realChartHomeomorph`, `archimedeanCompact_isMaximalCompact` makes
  `K_∞ ∩ ker ν` a maximal compact subgroup of `GG(ℝ)` under Harris's rank alternative
  (`3 ≤ n` or a real place besides the distinguished one), where every multiplier is
  positive (`harrisRealGroup_multiplier_positive`). S1.9 concerns instead the maximal
  compact subgroup `K` of the norm-one group `normOne σ = ⁰G = {ν² = 1}`, which the
  direct finiteness route of §5.1 uses. The bridge from the Library's results runs as
  follows. On `K_∞`, `θ(g) = ν(g)⁻¹ g` (§1.4), so `K_∞ ∩ K = K_∞ ∩ ker ν = K_c`. Then
  `K ∩ ker ν` is a compact subgroup of `ker ν` containing `K_c`, hence equal to `K_c` by
  `harrisUnitaryCompact_isMaximalCompact`. And `ν` maps `K ⊆ normOne σ` to `{±1}` with
  kernel `K ∩ ker ν`, so `[K : K_∞ ∩ K] ≤ 2`. Under the rank alternative `ν > 0` on all
  of `GG(ℝ)`, so `normOne σ = ker ν` and `K = K_c = archimedeanCompact`. A coset of
  multiplier `-1` in `K` can occur only outside the rank alternative, for `n = 2` with
  a single real place (signature `(1, 1)`). The Library's results do not cover it: its
  description in §1.4 and the maximality of `K` in `normOne σ` (from S1.1) belong to this
  bridge. Inputs: D3.3, S3.2, D1.2–D1.7, S1.4, D4.1,
  D4.3, S2.3. Source: Kottwitz 1992, §1 and §3, pp. 654–659 (the positive centre and
  the covariance at the opening of §3, p. 658).

### WP5. Integration, trace class, characters

- D5.1 `HasIntegratedOperator`, `HasTraceOn`, `integratedOperator` (for
  `f ∈ TestFunction R χ` and a representation with `A_G`-character `χ⁻¹`) —
  `IntegratedOperator`. Inputs: D1.6, D4.1, `IsTraceClass`, `operatorTrace`. Source:
  Knapp 1986, §X.1, p. 333; Kottwitz 1992, (4.1), p. 660. Instances: `GU` (definitional,
  §7), `ℂ`/`U` (`ClozelRealPlace.HasTrace` with `B = 1`). For `G = GL_n(ℝ)` and tests on
  all of `G` (`HasTraceOn` with `H = G`, not the slice tests above), the Library has the
  integrated operator of real-valued tests for every continuous representation,
  `Langlands.Archimedean.realIntegratedOperator` (module
  `…Archimedean.RealSmoothKernelCharacter`), and its trace class on the minimal principal
  series, `RealPrincipalSeriesHilbert.isTraceClass_integrated` (§3.3, through S5.6 (d)).
- D5.2 `HasGlobalCharacter`, `character`, `sliceCharacter` — `Character`.
  `HasGlobalCharacter π μ_G` says that `π(f) = ∫_G f(g) π(g) dμ_G(g)` is trace class for
  every `f ∈ C_c^∞(G)` (`HasTraceOn` with `H = G`) and that `character π μ_G :
  f ↦ tr π(f)` is a distribution on `C_c^∞(G)`. This ordinary character, integrated
  over `G`, is the one used to compare representations (S2.7). For `π` with
  `A_G`-character `χ⁻¹`, `sliceCharacter π χ μ` is `f ↦ tr π(f)` on `C_c^∞(G, χ)`, the
  integral taken over `⁰G` (D5.1). For `G = GL_n(ℝ)` the Library's
  `Langlands.Archimedean.realHilbertCharacter` (module `…Archimedean.RealHilbertCharacter`,
  §3.3) is `character` restricted to real-valued tests `Test n = 𝓓(matrixOpen n, ℝ)`,
  with `GL_n(ℝ)` identified with the open set `matrixOpen n` of invertible matrices. The
  bridge: a complex test is `f = φ₁ + iφ₂` with `φ₁, φ₂` real, and `π(f) = T φ₁ + i T φ₂`
  for the `ℝ`-linear integrated operator `T`. So `character π μ_G f =
  realHilbertCharacter φ₁ + i realHilbertCharacter φ₂`, and continuity on complex tests
  is that of the real and imaginary parts. `realHilbertCharacter` takes the trace class
  of every `T φ` as a hypothesis and any measure finite on compact sets; D5.2 takes a
  Haar measure `μ_G`, for which the Library also proves conjugation invariance.
  Inputs: D5.1, D1.6. Source: Knapp 1986, §X.1,
  pp. 333–334 (the distribution on compactly supported smooth functions on `G`);
  Kottwitz 1992, (4.1), p. 660 (the slice form).
- S1.5 `CompactCentreTraceTransferStatement` (scope *inner type*): for a character `χ`
  of `A_G` and `f ∈ C_c^∞(G, χ)`, restriction to `⁰G` is a bijection from Hilbert
  representations of `G` with `A_G`-character `χ⁻¹`, for this fixed `χ`, onto those of
  `⁰G` (D1.8; without fixing `χ` restriction is not injective, §1.6), preserving
  irreducibility, admissibility and the traces: `π` has trace `c` at `f` over `⁰G` iff
  `π|_{⁰G}` has trace `c` at `f|_{⁰G} ∈ C_c^∞(⁰G)`. Unitarity is not preserved by itself:
  `π` is unitary iff `π|_{⁰G}` is unitary (the slice unitarity, the Library's
  `IsUnitaryOnNormOne` for the similitude group) *and* `χ` is unitary. For `GL₁(ℝ)` and
  `π(x) = |x|`, the restriction to `⁰G = {±1}` is the trivial representation, while `π`
  is not unitary. The statements that the Harris predicates use (temperedness, discrete
  series, S6.5) are made with slice unitarity, which allows a non-unitary positive
  split character, as `RealRepresentation.IsTempered` and `IsDiscreteSeries` do.
  Inputs: S1.4, D1.8, D4.1, D5.1. Source: Clozel–Delorme 1985, remark on p. 387; Kottwitz
  1992, (4.1), p. 660; Wallach 1988, 2.2.2–2.2.3, pp. 48–49 (the factors `⁰G` and `A_G`
  of `GL_n(ℝ)`). (Temperedness is added in S6.5, after D7.1.) Instances: for
  `harrisSimilitude D C` the test-function side is in the Library: by
  `Langlands.Shimura.KottwitzReal.TestFunction.eq_extendFromNormOne` (module
  `Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`), every `f : TestFunction σ χ` is
  `extendFromNormOne σ χ` of its restriction to `normOne σ`, and `extendFromNormOne_apply`
  and `extendFromNormOne_scalar_mul` say that this extension restricts back to the given
  function and has the positive-scalar covariance. So a covariant function is determined
  by its restriction to `⁰G`; the bridge uses these identities for the passage
  `f ↦ f|_{⁰G}` of S1.5.
- S1.5′ `SplitAverageTraceStatement` (scope *inner type*): fix Haar measures `μ_{⁰G}` on
  `⁰G` and `μ_{A_G}` on `A_G`, and on `G` the product measure `μ_G = μ_{⁰G} × μ_{A_G}`
  for `G = ⁰G × A_G` (S1.4). For `f ∈ C_c^∞(G)`, the average
  `f^χ(g) = ∫_{A_G} f(ag) χ(a)⁻¹ dμ_{A_G}(a)` lies in `C_c^∞(G, χ)`; every element of
  `C_c^∞(G, χ)` is such an average (of `f = φ · F` with `φ` a cut-off on `A_G` of
  integral `1`); and for `π` with `A_G`-character `χ⁻¹`, `π` has trace `c` at `f` over
  `(G, μ_G)` iff it has trace `c` at `f^χ` over `(⁰G, μ_{⁰G})`. For another Haar measure
  on `G` the traces over `G` are multiplied by the ratio to `μ_G`. Inputs: S1.4, D5.1.
  Source: elementary (Fubini for the product measure on `G = ⁰G × A_G`); Kottwitz 1992,
  (4.1), p. 660.
- S2.5 `GlobalCharacterStatement` (scope *inner type*): an admissible `π` with
  `n_τ ≤ C dim τ` (in particular every irreducible unitary `π`; induced representations
  are added in S5.2, and arbitrary irreducible admissible `π` in S5.3′) has trace-class
  `π(f)` for `f ∈ C_c^∞(G)` and for
  `f ∈ C_c^∞(G, χ)`, an ordinary global character on `C_c^∞(G)` and, when it has an
  `A_G`-character `χ⁻¹`, a slice character on `C_c^∞(G, χ)` (D5.2). Inputs: S1.5,
  S1.5′, S1.2, D5.2. Source:
  Knapp 1986, Theorem 10.2, p. 334 (with Theorem 8.1, p. 205), whose proof is for
  connected `G`. The passage from `G⁰` is made here. By S1.2, `G⁰ = K⁰ exp 𝔭`, so
  `K ∩ G⁰ = K⁰` and `G/G⁰ ≅ K/K⁰` is finite; with representatives `k_i ∈ K` and
  `f_i = f(k_i ·)|_{G⁰}`, `π(f) = ∑_i π(k_i) π|_{G⁰}(f_i)`, a finite sum of bounded
  operators times trace-class ones. For an irreducible `τ'` of `K⁰`, Frobenius
  reciprocity gives `Hom_{K⁰}(τ', π) = Hom_K(Ind_{K⁰}^K τ', π)`. The induced
  representation has dimension `[K:K⁰] dim τ'`, so the multiplicity of `τ'` in
  `π|_{G⁰}` is at most `C [K:K⁰] dim τ'`. The constant `C` itself does not pass to `G⁰`.
  For `G = {±1}` (compact, of inner type) and `π = 1 ⊕ sgn`, the two `K`-types have
  `n_τ = 1 = dim τ`, while `π|_{G⁰}` contains the trivial type of `G⁰ = {1}` twice. So
  `π|_{G⁰}` is admissible with the constant `C [K:K⁰]`, and Knapp's theorem applies
  to it. For irreducible unitary `π` the bound `n_τ ≤ dim τ` is Knapp's Theorem 8.1.
  The Library has the polynomial identity of its proof for groups realized as
  star-closed polar matrix groups,
  `Langlands.Archimedean.hasIsotypicPolynomialIdentities_of_isStarPolar` (module
  `Langlands.Representation.Archimedean.StarPolarIsotypicIdentity`). It applies to `R`
  through `Langlands.Group.StarPolarCyclic.isStarPolar_range_complexMatrixHom` (module
  `Langlands.Group.StarPolarRealization`) and the polar factors of S1.2 (2). At commit
  `48659691…` the Library also derives finite isotypic dimensions from that identity,
  that is, admissibility of irreducible unitary representations
  (`Langlands.IsotypicOccurrence.isotypicPolynomialIdentityAdmissibility`, module
  `Langlands.Representation.Unitary.IsotypicPolynomialIdentityAdmissibility`), and proves
  the identity for the Harris unitary group
  (`Langlands.Shimura.harrisUnitaryIsotypicIdentity`, module
  `Langlands.Shimura.Unitary.HarrisUnitaryIsotypicIdentity`). The linear bound
  `n_τ ≤ C dim τ` that S2.5 uses is not stated there. Instances:
  generalizes `isTraceClass_integratedTestFunction_of_isFiniteVector` (`GU`, `K`-finite
  `f`). For `GL_n(ℝ)` the Library has two cases of S2.5 on tests over all of `G` (§3.3):
  the minimal principal series `RealPrincipalSeriesHilbert.representation a e`, by
  `RealPrincipalSeriesHilbert.isTraceClass_integrated` and `realHilbertCharacter`
  (through S5.6 (d) and the bridge of D5.2), and the irreducible closed subrepresentations
  `frobeniusClosureRepresentation` of these, by `isTraceClass_frobeniusRealTestOperator`
  and `frobeniusCharacter`. Neither covers the slice tests `C_c^∞(G, χ)` or another group.
- S2.6 `HasTraceUniqueStatement`: at most one trace. Inputs: D5.1. Source: elementary
  (uniqueness of the integrated operator). Instances: generalizes `RealRepresentation.hasTrace_unique`.
- S2.7 `CharacterLinearIndependenceStatement` (scope *inner type*, connected `G`): let
  `π_1, …, π_r` be irreducible admissible representations, each satisfying the
  hypothesis `n_τ ≤ C dim τ` of S2.5 (so that each has a global character by S2.5), and
  pairwise *infinitesimally* inequivalent (non-isomorphic Harish-Chandra modules, D4.3,
  S2.3). Then their ordinary global characters `Θ_{π_i}` (D5.2), distributions on
  `C_c^∞(G)` integrated over `G`, are linearly independent. No split character is fixed:
  the `π_i` may have different `A_G`-characters. The slice form needs one common
  `A_G`-character `χ⁻¹` for all `π_i`. Then the slice characters on `C_c^∞(G, χ)` are
  linearly independent, because `Θ_{π_i}(f) = tr π_i(f^χ)` and `f ↦ f^χ` is onto
  `C_c^∞(G, χ)` (S1.5′). Without a common `χ` the slice characters are not defined on a
  common space (the `GL₁(ℂ)` example of §2.4). The trace hypothesis
  is part of the statement here; S5.3′ (WP6) shows later that every irreducible
  admissible representation satisfies it, and S2.7 is not used before that. Infinitesimal
  inequivalence is the right hypothesis:
  infinitesimally equivalent realizations have equal characters (Knapp 1986,
  Proposition 10.5, p. 336), so the characters see only the Harish-Chandra module.
  Inputs: D5.2, S2.3, S2.5, S1.5′. Source: Knapp 1986, Theorem 10.6 and Proposition 10.5,
  p. 336 (for distributions on compactly supported smooth functions on `G`). Not used
  by the consumers of §5.

### WP6. Parabolic subgroups and induction

- D6.1 `ParabolicPair` with the subgroups `Z_G(A)` and `M` of §2.5 (`leviSubgroup`,
  `zeroLeviSubgroup`) — `Parabolic`; the subgroups `A`, `N` and `P` of §2.5 and the
  parabolic subalgebra (`ParabolicPair.splitSubgroup`, `nilradicalSubgroup`,
  `parabolicSubgroup`, `parabolicSubalgebra`) — `ParabolicSubgroups`; `IsMinimal`, which
  `Parabolic` does not define. Inputs: D1.1–D1.6, S1.3. Source: Knapp 1986, §V.5,
  pp. 132–133, (5.7) and Proposition 5.23; Wallach 1988, §2.2 (from p. 48), 2.2.4, p. 49; Clozel–Delorme
  1990, §1.2, p. 197.
- S5.1 `CentralizerRealReductiveStatement` (scope *general*). Let `H` be the hull of
  `R`; `G` is an open subgroup of `H`. Each of `Z_G(A)` and `M` is the intersection of
  `G` with a hull cut out by polynomial equations, and is open in that hull; these
  hulls and equations are the fields of the constructors D6.1′.
  (i) The hull of `Z_G(A)` is `Z_H(A) = {h ∈ H : hX = Xh for X ∈ 𝔞}`. It is cut out in
  `𝔸ˣ` by the equations of `R` and the linear equations `hX_i − X_i h = 0` for a basis
  `X_1, …, X_d` of `𝔞`; commuting with `𝔞` is the same as commuting with `A = exp 𝔞`.
  It is `†`-stable, since the `X_i` are `†`-symmetric. `Z_G(A) = G ∩ Z_H(A)` is open in
  `Z_H(A)`, because `G` is open in `H`.
  (ii) The hull of `M = ⁰(Z_G(A))` (D1.6 for the group of (i)) is the character-square
  hull `H_M = H'_𝔞` of S1.4 (o), with `H' = H` and the space `𝔞`: the subgroup of
  `Z_H(A)` cut out by the further equations `χ_i(h)² = 1`, for a basis `X_i` of `𝔞`
  on which left multiplication on `𝔸` has integral eigenvalues. By S1.4 (o) it is cut
  out in `𝔸ˣ` by polynomial equations and is `†`-stable; `M = G ∩ H_M`, and `M` is
  open in `H_M`. Under inner type, for the pair `(G, A_G)` one has `Z_G(A_G) = G`
  (S1.4 (i)) and `M = ⁰G`. So `zeroLevi` of that pair and D1.8 have the same group,
  realization and involution; their hulls `H_M` and `H₀` and their equations are the
  character-square constructions for the integral weight bases that the two definitions
  choose (from S5.1 (ii), resp. S1.4 (o)), and agree when these bases are the same
  elements of `𝔸`.
  (iii) `Z_G(A)` normalizes `N`, `P_A = Z_G(A) N` is a closed subgroup of `P`, and
  `M × A × N → P_A` is a homeomorphism.
  Route. For (ii), such a basis exists. The operators `L_X`, `X ∈ 𝔞`, commute and are
  self-adjoint for `tr L_{xy†}`, so the Zariski closure of `A` is an `ℝ`-split
  diagonalizable group. Its real points lie in `Z_H(A)`, centralize `Z_H(A)` and have
  `†`-symmetric Lie algebra, so its Lie algebra is `𝔞`. The Lie algebra of a split torus
  is spanned by the differentials of its cocharacters, which act on `𝔸` with integral
  eigenvalues (Borel 1991, 8.5–8.7, pp. 114–115). Each `χ_i` restricts to a continuous
  character of `Z_G(A)`, so `M ⊆ H_M` by the definition of `⁰`. Conversely,
  `Z_G(A) = M × A` (Wallach 1988, 2.2.7, p. 51, from Lemma 2.2.2, p. 48, whose proof
  uses only that `Ad(Z_G(A))` fixes `𝔞`). For `a ∈ A`, `χ_i(a)² = 1` for all `i`
  forces `a = 1` by S1.4 (o), so `G ∩ H_M = Z_G(A) ∩ H_M = M`. `M` is open in `H_M`
  because `G` is open in `H`. For (iii), `Ad(z)`, `z ∈ Z_G(A)`, fixes `𝔞`, hence preserves its root spaces
  and `𝔫`. `Z_G(A) ∩ N = 1` follows by contracting `N` with `exp tH`, where `H ∈ 𝔞`
  is positive on the roots of `𝔫`. Wallach proves the decomposition this way for
  standard pairs (2.2.7, Lemma (1)–(2), p. 51), and his proof uses only such an `H`.
  Inputs: D6.1, D1.6, S1.4. Source: Wallach 1988, 2.2.4, p. 49 (the centralizer of `𝔞` is
  given by an algebraic condition invariant under adjoints, hence is a real reductive
  group), 2.2.2, p. 48 (the definition of `⁰G` and the Lemma `S × ⁰G⁺ ≅ G⁺`), and
  2.2.6–2.2.7, pp. 50–51 (`M_F`, `P_F = M_F N_F`, its Langlands decomposition); Borel
  1991, 8.5–8.7, pp. 114–115.
  Lean (module `…RealReductive.CentralizerRealReductiveStatement`, namespace
  `Langlands.RealReductive.ParabolicPair`): `leviHull : Subgroup 𝔸ˣ` (`Z_H(A)`) with
  `leviHullEquations` (`R.equations` and `ℓ(hX − Xh) = 0` for all `X ∈ 𝔞` and all real
  linear forms `ℓ`, the same zero set as for a basis of `𝔞`); for
  `b : Module.Basis (Fin d) ℝ P.splitPart`, `splitBasisFamily b`,
  `IsIntegralWeightBasis b`, `zeroLeviHull b = characterSquareHull R.hull
  (splitBasisFamily b)` (`H_M`, a `Set 𝔸ˣ`) and `zeroLeviHullEquations b =
  characterSquareEquations R.equations (splitBasisFamily b)`, with the general
  constructions of `…RealReductive.SplitComponentProduct`. The statement
  `Langlands.RealReductive.CentralizerRealReductiveStatement` gives in (i) and (ii) the
  field conditions of `RealReductiveGroup` for `Z_G(A)` and `M` (for `M`, the existence of
  an integral weight basis and, for every one, the hull conditions, including `1 ∈ H_M` and
  closure under products and inverses); in (iii), with `Z = leviSubgroup`,
  `N = nilradicalSubgroup`: `z n z⁻¹ ∈ N`, `↑(Z ⊔ N) = ↑Z * ↑N` as sets, `↑Z * ↑N`
  closed, `Z ⊔ N ≤ parabolicSubgroup`, and a homeomorphism
  `M × A × N ≃ₜ ↥(Z ⊔ N)` with forward map `(m, a, n) ↦ m a n`.
- D6.1′ `ParabolicPair.leviGroup`, `ParabolicPair.zeroLevi` (the real reductive groups
  `Z_G(A)` and `M`, with the hulls and fields of S5.1) — `LeviGroup`, a module of its own
  because these fields come from the proof of S5.1. Both use the restriction of
  `R.toUnits` and `R.dagger`; `zeroLevi` chooses an integral weight basis of `𝔞` by S5.1
  (ii), and `exists_zeroLevi_hull` gives its hull and equations as those of S5.1 (ii) for
  some such basis. Their maximal compact subgroups are `K ∩ Z_G(A)` and `K ∩ M`
  (`leviGroup_maximalCompact`, `zeroLevi_maximalCompact`). Inputs: D6.1, S5.1, D1.1. Further
  `ParabolicPair.inductionSubgroup` (`P_A = Z_G(A) N`, defined as the join of
  `P.leviSubgroup` and `N`; by S5.1 (iii) the join is the product set `Z_G(A) N`),
  `ParabolicPair.zeroLeviLieAlgebra` (`𝔪`, defined algebraically as the `X ∈ 𝔤` that
  commute with `𝔞` and are orthogonal to `𝔞` for the trace form, after Knapp 1986, §V.5,
  p. 133, (i) and (v): `𝔪 ⊥ 𝔞` and `𝔪 ⊕ 𝔞 = Z_𝔤(𝔞)`; so it does not need the group
  `zeroLevi`) and `ParabolicPair.IsCuspidal` (a Cartan subalgebra of `𝔪`, in the sense of
  Mathlib's `LieSubalgebra.IsCartanSubalgebra` as in D14.1, contained in `𝔨`: `M` has a
  compact Cartan subgroup, §2.5) — `Levi`. Inputs: D6.1, D1.3.
- S5.1′ `LanglandsDecompositionStatement` (scope *inner type*): `P_A = P`, that is
  `P = MAN` (with `M × A × N → P` a homeomorphism by S5.1 (iii)), `MA = Z_G(A) =
  P ∩ θ(P)`, and the Levi group `MA` is of inner type, resp. has connected real points,
  when `R` is, resp. has. Inputs: D6.1′, D1.7, S1.7. Source: Clozel–Delorme 1990,
  §1.2, p. 197 (Levi components and the Langlands decomposition `P = MAN_P` for `G` in
  Harish-Chandra's class); Knapp 1986, §V.5, p. 133, (i)–(iii) after (5.7) (connected
  groups); for the inheritance, §1.7 and Borel 1991, Corollary 11.12, p. 152 (the
  centralizer of a torus in a connected group is connected). The hypothesis cannot be
  dropped (§2.5). Library overlap on actual real points:
  `IsConnectedReductive.hasLeviCompatibleDecomposition` gives `𝐏(ℝ) K' = 𝐆(ℝ)` and
  `𝐏(ℝ) ∩ K' = 𝐌(ℝ) ∩ K'` for the parabolic subgroup `𝐏` and the centralizer `𝐌` of a
  cocharacter, with `K'` a chosen maximal compact subgroup. It assumes that both are
  represented. Its use for `P = MAN` needs the comparisons of §3.4 (paragraph
  *Levi-compatible decomposition on actual real points*): the topology, a cocharacter
  with `𝐏(ℝ) = P` and `𝐌(ℝ) = MA`, and the prescribed `K`.
- D6.2 `normalizedInductionSmooth`, `normalizedInductionSpace`,
  `normalizedInductionTranslation`, `normalizedInductionCompact`,
  `NormalizedInductionStatement` — `Induction`; `normalizedInduction P σ ν` —
  `InducedRepresentation`. Defined for every `R` and every Hilbert representation `σ` of
  `M` as induction from the induction subgroup `P_A = MAN` of D6.1′, by the covariance
  under the subgroups `M`, `A`, `N` (§2.5). It is not induction from the normalizer `P`;
  the two differ without inner type (§2.5). Lean model: the smooth vectors
  `normalizedInductionSmooth` are `inducedSmooth` of `SmoothInduction` at the identity
  covering `MonoidHom.id G`; `normalizedInductionCompactSmooth` is `compactSmooth` there,
  the covariant maps `K → σ.Space` that are smooth along `K`. The restrictions to `K` of
  `normalizedInductionSmooth` lie in `normalizedInductionCompactSmooth`, and for a
  Hilbert `σ` they can form a proper subspace of it (a vector of `σ` that is smooth under
  `K ∩ M` need not be smooth under `M`). `normalizedInductionSpace` is the completion of
  `normalizedInductionSmooth` in the norm `‖F‖² = ∫_K ‖F(k)‖² dk` for the normalized Haar
  measure `RealReductiveGroup.maximalCompactHaar`, realized as the closure of the
  restrictions in `L²(K, σ.Space)`; `G` acts on the smooth vectors by `F ↦ F(g⁻¹ ·)`.
  The compact picture `normalizedInductionCompact` is the closed subspace of the
  `f ∈ L²(K, σ.Space)` with `f(· m) = σ(m)⁻¹ f` as `L²` classes for each `m ∈ K ∩ M`;
  restriction to `K` is the isometric inclusion `normalizedInductionToCompact`.
  `NormalizedInductionStatement`, for every `R` and every Hilbert `σ`, says that this
  inclusion is onto and that the action extends to a jointly continuous representation on
  `normalizedInductionSpace`. The extension is `normalizedInductionRep` of
  `InductionRepresentation`: each translation extends from the dense smooth vectors to a
  bounded operator, and these operators are jointly continuous by an operator-norm bound on
  compact sets. It is the only homomorphism into the bounded operators that agrees with the
  translations on the smooth vectors (`eq_normalizedInductionRep`, as these are dense), and
  `normalizedInduction` (`InducedRepresentation`) has space `normalizedInductionSpace` and
  action `normalizedInductionRep` by definition. The isometric equivalence
  `normalizedInductionCompactEquiv` with the compact picture (`InductionCompactPicture`) is
  built from the proof of the statement, which gives that the inclusion is onto.
  Inputs:
  D4.1, D6.1, `SmoothInduction`. Sources, as models under their own hypotheses: Knapp
  1986, §VII.1, pp. 167–169 ((7.2), induction from `MAN`; the compact picture, with its
  dense subspace of continuous covariant functions on `K`, p. 169) and §VII.2, (3), p. 170
  (continuity, by an estimate that uses that `σ` preserves norms), for a linear connected
  reductive group and irreducible unitary `σ`; Clozel–Delorme 1990, §1.3, p. 198, for `G`
  in Harish-Chandra's class and unitary `δ`: on the smooth covariant functions
  `I_P^∞(δ, ν)`, `I_P(δ, ν)` is the subspace of `K`-finite vectors and `I_P^2(δ, ν)` the
  Hilbert completion (the counterpart of `normalizedInductionSpace`); the restrictions to
  `K` of `I_P^∞(δ, ν)`, `I_P(δ, ν)` and `I_P^2(δ, ν)` are the spaces `I_M^G(δ)^∞`,
  `I_M^G(δ)` and `I_M^G(δ)^2`, independent of `ν`, so the smooth compact space
  `I_M^G(δ)^∞` is the image of `I_P^∞(δ, ν)` under restriction to `K`; Wallach 1988,
  2.2.6–2.2.7, pp. 50–51
  (`P_F = M_F N_F`). Instance: for the real minimal
  parabolic of `GL_n(ℝ)`, the Library's completion
  `Langlands.Archimedean.RealPrincipalSeriesHilbert.Hilbert a e` with
  `RealPrincipalSeriesHilbert.representation a e` (module
  `…Archimedean.RealPrincipalSeriesHilbertAction`, §3.3) is the compact picture of
  `normalizedInduction`, up to the unitary inversion of S5.6 (d).
- S5.2 `InductionBasicStatement` (scope *inner type*). The Hilbert action is continuous
  by construction, and its compact picture is independent of `ν` (D6.2).
  (a) For unitary `σ` and imaginary `ν`, `normalizedInduction P σ ν` is unitary.
  (b) Given `P = MAN` and a parabolic pair `Q = M_* A_* N_*` of `M`, there is a
  refining pair `P_*` of `G` with factors `M_*`, `A_* A` and `N_* N`, where the
  factors of `Q` are viewed as subgroups of `G` through `M`. The split Lie algebra
  is `𝔞_* ⊕ 𝔞`, and `ρ_{P_*}` restricts to `ρ_Q` on `𝔞_*` and to `ρ_P` on `𝔞`.
  For every unitary `σ_*` of `M_*` and arbitrary complex exponents `ν_*` on `𝔞_*`
  and `ν` on `𝔞`, the iterated induction
  `normalizedInduction P (normalizedInduction Q σ_* ν_*) ν` is isometrically
  `G`-equivariantly equivalent to `normalizedInduction P_* σ_* (ν_* ⊕ ν)`,
  using the same inducing action via the inclusion of `M_*` and the normalized
  Haar measures of the compact pictures. In the function model the map evaluates
  the inner function at the identity of `M`.
  (c) For each irreducible unitary `σ` there is a constant `C` such that for every
  complex `ν` the induced representation is admissible and its multiplicities
  satisfy `n_τ ≤ C dim τ` for every `K`-type `τ`, so S2.5 applies. Inputs: D6.2, S5.1′,
  S1.3, S2.5. Source: Knapp 1986, §VII.2, (1)–(4), pp. 169–171, (7.5); Proposition 8.4,
  p. 207 (the `K`-types of the induced representation are those of `ind_{K∩M}^K σ`,
  independent of `ν`); Clozel–Delorme 1990, §1.3, p. 198 (the compact models
  `I_M^G(δ)^∞` and `I_M^G(δ)^2`, independent of `ν`, in Harish-Chandra's class). Instances (§3.3, through S5.6 (d)): for the real minimal
  parabolic of `GL_n(ℝ)`, continuity is
  `RealPrincipalSeriesHilbert.isContinuousRepresentation`, and the trace class of `π(f)`
  that S2.5 then gives is `RealPrincipalSeriesHilbert.isTraceClass_integrated`. The
  latter is restricted to tests `f ∈ C_c^∞(GL_n(ℝ))` (compact support and smooth zero
  extension to `M_n(ℝ)`) and to s-finite left and right invariant measures. It takes the
  bounded operator with its vectorwise integral formula as a hypothesis and proves trace
  class directly from a smooth kernel on `O(n) × O(n)`, without the bound
  `n_τ ≤ C dim τ`.
- S5.3 `SubquotientTheoremStatement` — `SubquotientTheorem` (scope *inner type*): the
  Harish-Chandra module of every irreducible admissible Hilbert representation is a
  subquotient of the Harish-Chandra module of a principal series
  `normalizedInduction P_min σ ν`, with `(P_min, A_min)` a minimal parabolic pair,
  `σ` a finite-dimensional irreducible representation of `M_min` and
  `ν ∈ 𝔞_{min,ℂ}^*`. Route: by Wallach 1988, Theorem 3.4.12, p. 86, the
  Harish-Chandra module `V` of an irreducible admissible Hilbert representation is
  irreducible as a `(𝔤, K)`-module. The closure of a non-zero submodule is
  `G`-invariant, because its `K`-finite vectors are analytic (3.4.9, p. 85),
  Proposition 1.6.6, pp. 34–35, gives invariance under `G⁰`, and `G = K G⁰` (S1.2).
  So the closure is the whole space, and the continuous `K`-isotypic projections show
  that the submodule is all of `V`. Then the algebraic subquotient theorem S5.3c, for
  any minimal pair, makes `V` a quotient of a `(𝔤, K)`-submodule of the
  Harish-Chandra module of a principal series `normalizedInduction P_min σ ν`. This
  route does not use Casselman's theorem. Wallach's Proposition 4.2.3, p. 113, also
  proves S5.3, for every real reductive group in the sense of his 2.1.1 (4.1.1,
  p. 108), through the finite parabolic quotients `V/𝔫^k V` (Theorem 4.2.1, p. 112,
  and Lemma 4.2.2, p. 113). It needs these quotients to be non-zero, that is
  `V ≠ 𝔫V`, which is Casselman's theorem (3.8.3, pp. 98–100). S5.3a proves that
  theorem through S5.3c, so the route through 4.2.3 is not used. Inputs: D4.3, S2.3,
  D6.1, D6.2, S5.1, S5.2, S1.2, S2.10, S5.3c. Source: Wallach 1988, 1.6.6,
  pp. 34–35, 3.4.9 and 3.4.12, pp. 85–86, Theorem 3.5.6, pp. 88–91, and 3.9.4,
  p. 100; Knapp 1986, §VIII.9, p. 238 (the subrepresentation theorem for connected
  groups). Instances: `RealPrincipalSeriesSubquotientStatement` (`ℝ`). Overlap: for
  `GL_n(ℝ)`, the first finite parabolic quotient `V/𝔫V` (`k = 1`) of Wallach's route is
  already in the Library. `Langlands.Archimedean.RealJacquetFiniteDimensionalStatement`
  (module `Langlands.Representation.Archimedean.RealJacquetFiniteDimensional`) states
  that it is finite-dimensional, and
  `Langlands.Archimedean.realJacquetFiniteDimensional_of_finiteGeneration` (same module)
  derives this from finite generation over `U(𝔫)`, proved as `realJacquetFiniteGeneration`
  (module `…Archimedean.RealJacquetFiniteGenerationProof`). Its non-vanishing is
  `realJacquetNonvanishing` (module `…Archimedean.RealJacquetNonvanishingTheorem`).
- S5.3a `AlgebraicMinimalPrincipalSeriesSubrepresentationStatement` (scope
  *inner type*). For a fixed minimal parabolic pair every irreducible
  algebraic `(𝔤, K)`-module with a specified infinitesimal character admits a
  linear injection into the smooth `K`-finite module of a principal series
  induced from an irreducible finite-dimensional unitary `σ` of `M` and
  `ν ∈ 𝔞_ℂ^*`. The injection intertwines both actions. This is the algebraic
  subrepresentation input to S2.4′. It starts with an abstract module, while
  S5.3 starts with a Hilbert representation. A nonzero vector generates
  after adjoining its finite-dimensional `K`-span. Admissibility follows
  from the specified scalar action and Wallach 1988, 3.4.7, p. 84, proved by
  finite generation of each `K`-isotypic component over `Z_G(𝔤)` (3.4.1,
  pp. 82–84). By 3.7.2, p. 96, and 3.8.3, pp. 98–100, `V/𝔫V` is
  finite-dimensional and nonzero. An irreducible quotient of this
  `(𝔪 ⊕ 𝔞, M)`-module gives `σ` and the action `ν + ρ` of `𝔞`. Evaluation
  at the identity gives the Frobenius bijection of 3.8.2, pp. 97–98, for
  the full `K`, so the quotient map gives a nonzero map to the principal
  series, necessarily injective. The structural inputs are D4.3, S1.2–S1.3,
  S1.7, D6.1–D6.2 and S5.1–S5.1′. This route uses the
  first parabolic quotient and the compact picture. The non-vanishing of `V/𝔫V`
  (3.8.3) follows the coefficient method of Casselman–Miličić 1982, 8.16–8.21,
  pp. 912–914, not Wallach's proof. Let `X ≠ 0` be finitely generated and
  admissible with `𝔫X = X`. A maximal proper submodule (finite generation and
  Zorn's lemma) gives an irreducible quotient `Q` with `Q = 𝔫^k Q` for every `k`.
  By S5.3c and S5.3d, `Q` is the Harish-Chandra module of an admissible Hilbert
  representation `π` on which `K` acts unitarily. Let `P₀` be the opposite pair
  (`ParabolicPair.opposite`), so that `𝔫` is the sum of the root spaces of the
  negative restricted roots of `P₀`. For `v ∈ Q` and a `K`-finite smooth vector `x`
  of the Hilbert contragredient, `f_{x,v}(g) = ⟨π(g)v, x⟩` is `Z(𝔤)`-finite and
  `K`-bifinite (`isEnvelopingCenterFiniteFunction_coefficient`,
  `isKBifiniteFunction_coefficient`). So `CoefficientAsymptoticsStatement` gives
  its expansion on the open chamber of `P₀`, with finitely many leading exponents
  and the growth criterion. Write `v = Σ_I Y_I w_I` with `w_I ∈ Q` and `Y_I` a
  product of `k` root vectors of negative roots `-β_{I,1}, …, -β_{I,k}`. As
  `Ad(exp H)` multiplies a vector of `𝔤_{-β}` by `e^{-β(H)}`, moving the `Y_I` to
  `x` gives `f_{x,v}(exp H) = Σ_I e^{-β_I(H)} f_{x_I,w_I}(exp H)`, with `β_I` a sum
  of `k` positive roots and `x_I` again `K`-finite. The split centre acts on `Q` by
  a character. On the derived part `‖π(exp H)‖ ≤ M^{⌈‖H‖⌉}`, with `M ≥ 1` a bound
  of `‖π‖` on `exp` of the unit ball, and `‖H‖ ≤ c ρ(H)` on the closed chamber. So
  `‖π(exp H)‖ ≤ C e^{η(H)}` on the closed chamber for a linear `η`. As `K` acts
  unitarily, every `f_{x_I,w_I}` satisfies the bound of the growth criterion with
  this `η`, so its leading exponents `μ` satisfy `Re μ(H) ≤ η(H) + ρ(H)` there. At
  `k₁ = k₂ = 1` the uniqueness of expansions S5.3e compares the expansion of
  `f_{x,v}` with the sum of the shifted expansions of the `f_{x_I,w_I}`. Every
  exponent `ν` of `f_{x,v}` there is `μ - β_I - γ` with `γ` a sum of positive roots,
  so `Re ν(H₀) ≤ η(H₀) + ρ(H₀) - k m` at a fixed `H₀` of the open chamber, where
  `m > 0` is the least value of a positive root at `H₀`. The expansion of `f_{x,v}`
  does not depend on `k`, so `f_{x,v}` vanishes on the open chamber. With `x = v`,
  which is `K`-finite for the contragredient since `K` acts unitarily,
  `f_{v,v}(1) = ‖v‖² ≠ 0` contradicts continuity at the identity. Wallach's proof
  of 3.8.3, pp. 98–100, inducts on the split rank through the Levi factors of
  maximal parabolics, with the holomorphy of 3.8.1, p. 97, and 2.4.2, p. 61. It
  needs those Levi factors as real reductive groups of inner type, while the
  coefficient route uses no group other than `G`. Its further inputs are S2.10,
  S5.3c–S5.3e and `CoefficientAsymptoticsStatement` (module
  `Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement`).
- S5.3b `MinimalPrincipalSeriesFiniteGenerationStatement` (scope *inner type*).
  For a minimal pair, irreducible finite-dimensional unitary `σ` of `M`
  and arbitrary complex `ν`, the smooth `K`-finite principal series is
  finitely generated over `U(𝔤_ℂ)`. Use the compact-`M` specialization of
  Wallach 1988, 5.3.1–5.3.4, pp. 144–147, and the generation argument of
  5.4.2, pp. 149–150. Compactness supplies the weak inequality in the
  intertwining integral. In a strictly positive chamber, the matrix
  coefficient limit in 5.3.4 shows that any vector with nonzero opposite
  intertwining integral generates. Indeed, the orthogonal complement of
  its generated submodule would contain a `K`-finite vector with nonzero
  value at the identity after a compact translate, contradicting the limit
  and irreducibility of `σ`. Passing from algebraic generation to the
  closed generated space uses finite compact multiplicities and analytic
  `K`-finite matrix coefficients (3.4.9–3.4.12, pp. 85–86). Then use the
  finite-dimensional tensor and quotient shift of 5.5.5, p. 155, to move
  an arbitrary parameter into the positive chamber. When there is a
  central split direction, use the direct product with `A_G` (S1.4 and
  Wallach 1988, 2.2.2–2.2.3, pp. 48–49) to apply the chamber argument on
  the zero-character group of 5.1.1, p. 138. The split central factor
  acts by the corresponding scalar character throughout. The inputs are D6.2,
  S1.2–S1.4, S5.1–S5.1′, the compact admissibility in S5.2(c), and the
  analytic and intertwining arguments just specified. The inducing module
  in this proof is a single compact-group irreducible.
- S5.3c `AlgebraicSubquotientTheoremStatement` (scope *inner type*). For a
  minimal parabolic pair `P`, every irreducible algebraic `(𝔤, K)`-module `X` is a
  subquotient of the smooth `K`-finite module of a principal series of `P`, induced
  from an irreducible finite-dimensional unitary `σ` of `M` and some `ν ∈ 𝔞_ℂ^*`:
  some `(𝔤, K)`-module `W` has an injective intertwiner into that module and a
  surjective intertwiner onto `X`. The statement reuses `MinimalPrincipalSeriesData`
  and its `HarishChandraModule` from the module of S5.3a. Unlike S5.3a, it specifies
  no infinitesimal character, and its conclusion is a subquotient, not a submodule.
  `X` is admissible by Wallach 1988, 3.4.7–3.4.8, pp. 84–85. Route: Lepowsky's
  proof, Wallach 1988, Theorem 3.5.6, statement p. 88, proof pp. 88–91, written for
  connected `G`. The connectedness of `K` enters in 3.5.2, p. 87, through
  `V(γ) = {v : I_γ v = 0}`. Wallach 3.9.4, p. 100, extends the theorem to groups of
  inner type. The Hecke algebra `H(𝔤, K) = U(𝔤) ⊗_{U(𝔨)} H(K)` of 3.9.7,
  pp. 101–102, and the inner-type forms 3.9.8–3.9.9, p. 103, of 3.5.3–3.5.4 carry
  the argument over. Inputs: D4.3, D6.1–D6.2, S1.2–S1.3, S5.1–S5.1′ and the compact
  admissibility of S5.2 (c). S5.3 and S5.3a use it.
- S5.3d `SubquotientGlobalizationStatement` (scope *inner type*). Let `π` be an
  admissible Hilbert representation of `G` on which `K` acts unitarily, with its
  Harish-Chandra module. If a `(𝔤, K)`-module `W` has an injective intertwiner
  into that module and a surjective intertwiner onto `X`, then `X` is equivalent to
  the Harish-Chandra module of an admissible Hilbert representation on which `K` acts
  unitarily. Route: let `U` be the image of `W` and `U₀` the image of the kernel.
  The closures of `U₀ ⊆ U` are `G`-invariant. Their `K`-finite vectors are
  `Z(𝔤)`-finite by admissibility, so their matrix coefficients are analytic and
  determined by the `(𝔤, K)`-action (S2.10; Wallach 1988, 3.4.9, p. 85). This
  gives invariance under `G⁰` (Proposition 1.6.6, pp. 34–35), and `G = K G⁰`. The
  quotient of the closures is realized on the orthogonal complement of the closure
  of `U₀` in the closure of `U`, which is `K`-stable since `K` acts unitarily. The
  continuous `K`-isotypic projections give `cl(U)(γ) = U(γ)` and
  `cl(U₀)(γ) = U₀(γ)`, both finite-dimensional. So the Harish-Chandra module of the
  quotient is `U/U₀ ≅ X`, and it is admissible. This is the closure argument of
  Wallach 1988, 3.4.10–3.4.12, pp. 85–86, as used in the proof of 3.8.3,
  pp. 98–99. For a principal series, admissibility is
  `normalizedInductionAdmissible` and the unitarity of `K` is
  `normalizedInductionCompactUnitary`. Inputs: D4.2–D4.3, S1.2, S2.10. S5.3a uses
  it after S5.3c.
- S5.3e `ChamberExpansionVanishingStatement` (scope *inner type*). For a minimal
  pair `P`, let `p_ν` (`ν ∈ 𝔞_ℂ^*`) be the coefficient polynomials of a
  `CoefficientExpansion` at one argument (they have bounded degree). Suppose every
  `ν` with `p_ν ≠ 0` lies in `S - ℕΔ⁺` for a finite set `S`, where `ℕΔ⁺` is the
  additive monoid generated by the positive restricted roots. If
  `Σ_ν p_ν(H) e^{(ν - ρ)(H)}` converges absolutely with sum `0` at every `H` of
  the open positive chamber, then every `p_ν` is zero. This is the uniqueness of
  the expansions of `CoefficientAsymptoticsStatement` (module
  `Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement`).
  S5.3a uses it to compare one expansion with a finite sum of shifted ones. Route:
  peel off the exponents of largest real part at a generic point `H₀` along the
  rays `H + tH₀`, `t → ∞`. Absolute convergence near `H` and the degree bound
  dominate the other terms by `e^{-δt}` times a polynomial in `t`, and an
  exponential polynomial in `t` with imaginary exponents that tends to zero
  vanishes. Source: Casselman–Miličić 1982, Lemma 5.1, p. 888, and Theorem 5.6,
  p. 891, whose uniqueness rests on Lemma A.1.7, p. 924 (proof pp. 925–927).
  Inputs: D6.1 and the definitions of `CoefficientAsymptoticsStatement`.
- S5.3′ `IrreducibleTraceClassStatement` (scope *inner type*): every irreducible
  admissible Hilbert representation `π` of `G` has `K`-type multiplicities
  `n_τ ≤ dim τ`. Hence S2.5 applies to it: `π(f)` is trace class for every
  `f ∈ C_c^∞(G)`, and for every `f ∈ C_c^∞(G, χ)` when `π` has `A_G`-character `χ⁻¹`,
  and `π` has a global character. Route: by S5.3 the Harish-Chandra module of `π` is a
  subquotient of that of a principal series `normalizedInduction P_min σ ν` with `σ`
  irreducible. `M_min` is compact: its Lie algebra lies in `𝔨` by the maximality of
  `𝔞_min` in `𝔭`, and the Cartan decomposition (S1.2) of the real reductive group
  `M_min` (S5.1) gives `M_min ⊆ K`. So `σ` is finite-dimensional, and by Frobenius
  reciprocity the multiplicity of `τ` in the induced representation is
  `dim Hom_{M_min}(τ|_{M_min}, σ) ≤ dim τ` (S5.2: its `K`-types are those of
  `ind_{M_min}^K σ`). A subquotient has at most these multiplicities, and infinitesimally
  equivalent representations have the same `K`-types (S2.3). Inputs: S5.3, S5.1, S5.2,
  S1.2, S2.3, S2.5. Source: Knapp 1986, the remark after Theorem 10.2, p. 334 (the
  subrepresentation theorem and Proposition 8.4 give the bound for every irreducible
  admissible `π`), Proposition 8.4, p. 207, and §VIII.9, p. 238; Vogan 1981, Lemma 4.1.5,
  p. 139 (the multiplicity of a `K`-type `μ` in a principal series is at most
  `dim μ`). S8.2 and the bridges B12.1 and B12.2 use S5.3′ for the existence of the
  traces of arbitrary irreducible admissible Hilbert representations. Instance: for
  `GL_n(ℝ)` the Library realizes each irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-module
  with a non-zero functional satisfying `IsRealJacquetFunctional` inside the Hilbert
  principal series, and proves trace class and a character there, on real-valued tests
  over all of `G` (`exists_frobeniusEquiv_globalization`, `frobeniusCharacter`, §3.3).
  It does not bound `K`-type multiplicities, and it starts from the `(𝔤, K)`-module
  with such a functional rather than from a Hilbert representation.
- S5.5 `InducedInfinitesimalCharacterStatement` (scope *inner type*): let `𝔱` be a
  `θ`-stable Cartan subalgebra of `𝔪`, so that `𝔥 = 𝔞 ⊕ 𝔱` is a Cartan subalgebra of
  `𝔤`, and let `σ` have infinitesimal character `Λ_σ ∈ 𝔱_ℂ^*` (S2.4 for `M`, which is of
  inner type by S5.1′). Then `normalizedInduction P σ ν` has infinitesimal character
  `Λ_σ + ν ∈ 𝔥_ℂ^*`. Two parameters `Λ, Λ' ∈ 𝔥_ℂ^*` give the same infinitesimal character
  of `Z(𝔤_ℂ)` exactly when `Λ' ∈ W(𝔤_ℂ, 𝔥_ℂ) Λ`. So for fixed `σ` and a fixed
  infinitesimal character `χ_Λ`, the `ν ∈ 𝔞_ℂ^*` with `Λ_σ + ν ∈ W Λ` form a finite
  set, with at most one `ν` for each `w ∈ W`. Inputs: D6.2, S2.4, S5.1′. Source: Knapp 1986,
  Proposition 8.22, p. 225, for irreducible unitary `σ`; its proof, (8.34)–(8.36), uses
  only the scalar action of `Z(𝔪_ℂ)` on `σ`. Proposition 8.20, p. 224, gives the "only
  if", and (8.33), p. 224, the "if"; Knapp 1986, §VIII.5–VIII.6, pp. 218–225.
  Instances: `ComplexPrincipalSeriesInfinitesimalCharacterStatement`.
- S5.5a `MinimalPrincipalSeriesParameterFinitenessStatement` (scope *inner
  type*). For one fixed minimal pair and an algebra character `χ` of
  `Z(𝔤_ℂ)`, there is a finite list of pairs `(σ, ν)` accounting for all
  principal series with character `χ`, up to equivalence in the inducing
  representation. Use S5.5 and the Harish-Chandra isomorphism (Wallach 1988,
  3.2.3–3.2.4, pp. 78–79, and 3.5.7–3.5.8, pp. 89–90, with Wallach's lowest
  weight convention). For an irreducible summand of `σ|_{M⁰}`, the
  projection of a parameter in the finite Weyl orbit gives its shifted
  weight. The highest-weight theorem for connected compact groups identifies
  the summand, and finite-index compact induction bounds its extensions
  to `M`. This is the finite-fibre use of 3.5.8 (2) in Theorem 5.5.6,
  pp. 155–156. The other inputs are S1.2–S1.3, S1.7, D6.1–D6.2, S5.1–S5.1′,
  the compact highest-weight theorem and Frobenius reciprocity.
- S5.6 `GeneralLinearInductionBridgeStatement` — `Bridge.GeneralLinear` (scope
  *general*; instances `ℝ`, and `ℂ` for the minimal parabolic): for D3.1 and the
  standard block-upper-triangular parabolic of a composition of `n`: (a) for the
  minimal parabolic, `F ↦ (g ↦ F(g⁻¹))` maps the smooth `K`-finite vectors of
  `normalizedInduction P σ ν` (Knapp's right-covariant induced picture,
  `F(xman) = e^{-(ν+ρ) log a} σ(m)⁻¹ F(x)`) onto the `K`-finite vectors of
  `Langlands.Archimedean.principalSeries F n χ` (the Library's left-covariant convention
  `f(diag(a) u g) = principalSeriesCharacter F n χ a · f(g)`, real `C^∞` functions) for
  the characters `χ` matching `σ ⊗ e^ν` itself on the diagonal torus `MA`:
  `χ_i(x) = σ_i(x/‖x‖) |x|_F^{ν_i}`. Two absolute values occur here. The phase
  `x/‖x‖ ∈ {±1}`, resp. `U(1)`, uses the Euclidean norm `‖·‖`, while
  `|x|_F = ‖x‖^{[F:ℝ]}` is the normalized absolute value, so `|z|_ℂ = ‖z‖²`. The
  coordinate `ν_i` of `ν` is taken against `log |a_i|_F`, so that
  `e^{ν(log a)} = ∏_i |a_i|_F^{ν_i}`. For `F = ℂ` and `σ_i(u) = u^{k_i}`, `χ_i` is the
  character of `Langlands.LocalFactor.Archimedean.ComplexCharacterData` with weight
  `k_i` and exponent `ν_i`, whose radial factor is `‖z‖^{2ν_i} = |z|_ℂ^{ν_i}`. Indeed
  `f(man g) = F(g⁻¹ n⁻¹ a⁻¹ m⁻¹) = e^{(ν+ρ) log a} σ(m) f(g)` after moving `n⁻¹` past
  `(ma)⁻¹`, and `e^{ρ log a}` is the positive half-modulus `∏ |a_i|_F^{(n-1)/2 - i}` that
  `principalSeriesCharacter` adds to `χ`. The map intertwines the actions of `K` and of
  `𝔤𝔩_n` (`Langlands.Archimedean.principalSeriesLie`). For `GL₁(ℝ)`, `ν = 1` and trivial
  `σ`: `F(x) = |x|⁻¹`, `f(g) = |g|`, the principal series of `χ = |·|`. (b) For blocks of
  size one and two over `ℝ`: `σ = ⊗_j σ_j` with `σ_j` a character of `{±1}` (size one)
  or the discrete series `D_{k_j}` of `⁰GL₂(ℝ)` with `K`-types `|k| ≥ k_j ≥ 2` (size
  two), and `e^ν = ∏_j |det_j|^{t_j}` on `A`. The same map, composed with induction in
  stages and with the embedding of each `D_{k_j} ⊗ |det|^{t_j}` into the principal series
  of `GL₂(ℝ)` whose inducing torus character is, by the rule of (a),
  `(sgn^{k_j} |·|^{t_j + (k_j - 1)/2}, |·|^{t_j - (k_j - 1)/2})`, identifies the
  `K`-finite vectors of `normalizedInduction P σ ν` with those of
  `Langlands.Archimedean.realStandardModule n ds`. Here `ds` lists `.character χ_j` with
  `χ_j(x) = σ_j(x/|x|) |x|^{t_j}` for the blocks of size one and `.induced d_j` with
  `|d_j.weight| = k_j - 1`, `d_j.exponent = t_j` for the blocks of size two; the Library's
  `realInducedFirstCharacter`, `realInducedSecondCharacter` are exactly
  `sgn^{|m|+1} |·|^{t + |m|/2}` and `|·|^{t - |m|/2}`, again with the positive half-modulus
  in `principalSeriesCharacter`. `realStandardModule` is the subspace of the principal
  series cut out by the vanishing of the Fourier coefficients of weight `|k| < |m|`
  along the rotations of each block of weight `m`; with the parity `k ≡ |m| + 1` of the
  central character these are the `K`-types `|k| ≥ k_j` of `D_{k_j}`.
  (c) *Induction blocks of weight zero.* The Library's `.induced d` with
  `d.weight = 0` and exponent `t` is no discrete-series block, and (b) does not cover
  it. Its two position characters are `sgn |·|^t` and `|·|^t`, and the Fourier cutoff
  `|k| < 0` is vacuous. So its standard module is the principal series of these two
  characters, irreducible and equal to the limit of discrete series
  `δ(t, 0) × δ(t, 1)` (Badulescu–Renard 2010, §9.2, (9.1), Remark 9.3 and (9.4),
  p. 1133). `Langlands.Archimedean.realBlockExpand` (module
  `…Archimedean.RealUnlinkedSwapReduction`) replaces such a block by the two character
  blocks `sgn |·|^t`, `|·|^t` and leaves every other block unchanged. Three results of
  the same module show what this preserves. `realStandardModule_append_expand` gives
  equality of the standard modules as subspaces of functions, at any position of the
  list. `realRank_realBlockExpand` preserves the rank, and
  `realBlockExponent_of_mem_expand` preserves the real exponents, hence the weak
  Langlands order `IsRealLanglandsOrdered`. The actions `realStandardRep` and
  `realStandardLie` (module `…Archimedean.RealStandardModuleGKModule`) are right
  translation and right derivative on functions. So equal standard modules carry equal
  `(𝔤, K)`-actions under the identity of functions (`LinearEquiv.ofEq`), as in
  `RealInjectiveIntertwinerExists.of_eq` of the same module as `realBlockExpand`.
  Expanding every weight-zero block therefore replaces `ds` by a list of character
  blocks and blocks of nonzero weight, with the same standard module, actions, rank,
  real exponents and tie classes, to which (b) applies with `σ_j = sgn`, resp. trivial,
  and `t_j = t` for the two new blocks.
  (d) *Hilbert completion, minimal parabolic over `ℝ`.* (a) compares smooth `K`-finite
  vectors; the Library also has the Hilbert space (§3.3). For `a : Fin n → ℂ` and
  `e : Fin n → Fin 2`, `RealPrincipalSeriesHilbert.PrincipalSeries a e` is
  `principalSeries ℝ n (posChar a e)`, where `RealJacquetFrobenius.posChar a e` lists
  the characters `sgn^{e_j} |·|^{a_j − (n−1)/2 + j}`, `j = 0, …, n − 1`. By the rule of
  (a) these are `σ_j = sgn^{e_j}` and `ν_j = a_j − (n−1)/2 + j`, so `a = ν + ρ` is the
  total exponent. `RealPrincipalSeriesHilbert.Hilbert a e` is the closure, in `L²(O(n))`
  for the Haar measure `haarK n`, of the restrictions to `O(n)` of these functions, and
  `representation a e` is the bounded extension of right translation
  (`representation_embed`), a continuous representation (`isContinuousRepresentation`).
  Knapp's compact picture of `normalizedInduction P_min σ ν` (D6.2) is the space of
  `F ∈ L²(K)` with `F(km) = σ(m)⁻¹ F(k)` for `m ∈ K ∩ M_min = M_min`, the diagonal
  matrices with entries `±1`. The restrictions of smooth vectors are dense in it, and its
  action is transported from the induced picture by restriction to `K`. Inversion
  `F ↦ (k ↦ F(k⁻¹))` preserves Haar measure on the compact group `O(n)`, so it is unitary
  on `L²(O(n))`. On restrictions of smooth vectors it is the map of (a), so it carries
  them onto the restrictions of `PrincipalSeries a e`, and the compact picture onto
  `Hilbert a e`. It intertwines the actions: for `f(x) = F(x⁻¹)`,
  `(π(g)F)(x⁻¹) = F(g⁻¹x⁻¹) = f(xg)`. This holds on a dense subspace, and so everywhere
  since both actions are bounded. So `Hilbert a e` with `representation a e` is the
  minimal-parabolic `GL_n(ℝ)` instance of D6.2 (the identification is isometric up to
  the normalization of `haarK n`). For `f ∈ C_c^∞(GL_n(ℝ))` the inversion carries `π(f)` to the operator `T`
  of `RealPrincipalSeriesHilbert.isTraceClass_integrated`, since both are the integrals
  of the intertwined actions against `f dμ`. The Library's results for this completion
  (trace class, character, the irreducible closures of §3.3) therefore apply to
  `normalizedInduction P_min σ ν` for `GL_n(ℝ)`, within the restrictions on parabolic,
  measure and tests stated in §3.3.
  Inputs: D3.1, S3.1, D4.3, D6.1′, D6.2, S5.1′, S5.2, `principalSeries`,
  `principalSeriesCharacter`, `realStandardModule`, `principalSeriesLie`,
  `realBlockExpand`, `realStandardModule_append_expand`, `realRank_realBlockExpand`,
  `realBlockExponent_of_mem_expand`, `realStandardRep`, `realStandardLie`,
  `ComplexCharacterData`, `RealJacquetFrobenius.posChar`,
  `RealPrincipalSeriesHilbert.Hilbert`, `RealPrincipalSeriesHilbert.representation`,
  `RealPrincipalSeriesHilbert.isTraceClass_integrated`. Source: Knapp 1986, §VII.1,
  p. 169 (the compact picture, (7.3a), and its action, for (d)); Badulescu–Renard 2010,
  §9.1, p. 1132 (`δ(z) = |z|^{2β} (z/|z|)^n = |z|_ℂ^β (z/|z|)^n`, the two absolute values of `ℂ`);
  Knapp 1986, §VII.1, pp. 168–169 (the induced picture, (7.2): functions with
  `F(xman) = e^{-(ν+ρ) log a} σ(m)⁻¹ F(x)`, and induction in stages, §VII.2, (7.5),
  p. 171, for (b)); Knapp 1986, §II.5, pp. 35–39 (the discrete series of `SL(2, ℝ)`,
  with `K`-types `|k| ≥ m`) and §VIII.9, p. 238 (the subrepresentation theorem, for
  their embedding into principal series); Wallach 1988, 2.2.3, p. 49, for the split
  component of `GL(n, ℝ)`; Badulescu–Renard 2010, §9.2, (9.1), Remark 9.3 and (9.4),
  p. 1133, for (c).
- S5.7 `HolomorphicFamilyLiftingStatement` — module
  `Langlands.Representation.Archimedean.HolomorphicFamilyCasselmanWallachStatement`
  (scope *inner type*, for `G` and for its finite central coverings): the
  Casselman–Wallach theorem for holomorphic families of induced Harish-Chandra modules,
  Bernstein–Krötz 2014, Theorems 11.6 and 11.7. It is the family form of the
  single-module lifting recorded in S2.11 (*The Casselman–Wallach extension*).
  *Coverings.* The structure of §1.1 has no covering field (§1.2). A finite central
  covering of `G` enters as a topological group `G̃` with a surjective homomorphism
  `p : G̃ →* G` that is a local homeomorphism and whose kernel is finite and central (a
  predicate `IsFiniteCentralCover p`); `p = id` is the linear case, so the statement for
  coverings contains the statement for `G`. Through `p`, `G̃` is a Lie group; its
  subgroups are `K̃ = p⁻¹(K)`, `M̃ = p⁻¹(M)` and the identity components `Ã`, `Ñ` of
  `p⁻¹(A)` and `p⁻¹(N)`, which `p` maps isomorphically onto the simply connected groups
  `A` and `N`; derivatives are taken along the lifts `t ↦ exp^~(tX)` of the one-parameter
  subgroups of `G`. *Data.* A parabolic pair `P` (D6.1) and an irreducible unitary
  representation `σ` of `M̃` on a Hilbert space `H_σ` whose `K̃ ∩ M̃`-finite vectors form an
  admissible `(𝔪, K̃ ∩ M̃)`-module: Bernstein–Krötz's irreducible unitarizable
  Harish-Chandra module `V_σ` of Theorem 11.5 (p. 48), with its smooth globalization
  `H_σ^∞`. For minimal `P` the group `M̃` is compact and `σ` is any irreducible
  finite-dimensional representation. For `ν ∈ 𝔞_ℂ^*`, `π_{σ,ν}` is the smooth normalized
  induced representation `Ind_{M̃ÃÑ}^{G̃}(σ ⊗ e^ν ⊗ 1)` (D6.2, with `G̃` and `M̃ÃÑ` in place
  of `G` and `MAN`) in its compact picture, whose space does not depend on `ν` (S5.2): the space `I^∞(σ)` of smooth `f : K̃ → H_σ^∞` with
  `f(km) = σ(m)⁻¹ f(k)` for `m ∈ K̃ ∩ M̃`, a Fréchet space for the supremum norms on `K̃`
  of all iterated derivatives along `𝔨` (Bernstein–Krötz's `C^∞(V_σ^∞ ×_{K_P} K)`,
  p. 48), and its `K̃`-finite subspace `I_K(σ)` (their `C[V_σ ×_{K_P} K]`), a
  `(𝔤, K̃)`-module under every `π_{σ,ν}`. (a) *Holomorphic lifting* (Theorem 11.7,
  p. 49). Let `(π, E)` be a jointly continuous representation of `G̃` on a complex Banach
  space and `E^∞` its smooth vectors, with the topology of all iterated derivatives. Let
  `Ω ⊆ 𝔞_ℂ^*` be open and, for `ν ∈ Ω`, let `T(ν) : I_K(σ) → E^∞` be linear maps that
  intertwine the `(𝔤, K̃)`-actions of `π_{σ,ν}` and `π`, such that `ν ↦ T(ν) v` is
  holomorphic on `Ω` for every `v ∈ I_K(σ)`. Then there are continuous linear maps
  `T^∞(ν) : I^∞(σ) → E^∞`, `G̃`-equivariant from `π_{σ,ν}` to `π`, with `T^∞(ν) = T(ν)` on
  `I_K(σ)`, such that `ν ↦ T^∞(ν) v` is holomorphic on `Ω` for every `v ∈ I^∞(σ)` and
  `(ν, v) ↦ T^∞(ν) v` is continuous on `Ω × I^∞(σ)`. (b) *Holomorphic Schwartz
  preimages* (Theorem 11.6, p. 49, with the vector of Theorem 11.5, p. 48). For every
  compact `Q ⊆ 𝔞_ℂ^*` there are `ξ_Q ∈ I_K(σ)` and a continuous map
  `F : Q × I^∞(σ) → 𝒮(G̃)`, holomorphic in `ν` and linear in `v`, with
  `Π_{σ,ν}(F(ν, v)) ξ_Q = v`, where `Π_{σ,ν}` is the integrated action. The vector depends
  on `Q`: Theorem 11.5 fixes `Q` before choosing it, and one vector for all of `𝔞_ℂ^*`
  does not exist in general. For the identity cover of `SL(2, ℝ)`, the upper triangular
  minimal parabolic and `σ` trivial, the compact picture consists of the even
  `K`-weights; for even `d` the homogeneous polynomials of degree `d` in `g e₁` span a
  closed invariant subspace at `ν = −(d + 1)` (with `ρ = 1`) whose restrictions to `K`
  have exactly the weights `−d, −d + 2, …, d`, and for `Q = {−(d + 1)}`, `d` larger than
  the weights of a given `K`-finite `ξ`, the integrated action on `ξ` stays in that
  subspace.
  Here `𝒮(G̃)` is the Schwartz algebra of Bernstein–Krötz §2.5 (pp. 11–12): the smooth `f` with
  `s(g)^n L_u R_w f ∈ L¹(G̃)` for all `u, w ∈ U(𝔤)` and `n ∈ ℕ`, for the maximal scale
  structure `[s]` (§2.1.1, p. 5; for connected reductive groups it is the algebraic one,
  Lemma 2.1, p. 6). Every representation on a seminormed space is bounded for this
  scale (Example 2.7 (a), p. 8), so `𝒮(G̃)` acts on `E` and on `E^∞`. *Relations.* (a)
  follows from (b) and the lifting at one parameter (Proposition 11.2, pp. 46–47): on a
  relatively compact open `Ω' ⊆ Ω` with closure `Q ⊆ Ω`, set
  `T^∞(ν) v = Π(F(ν, v)) T(ν) ξ_Q` (proof of Theorem 11.7, p. 50). The extensions defined
  from two such sets agree on their overlap, since both are continuous and agree with
  `T(ν)` on the dense subspace `I_K(σ)`. Through the continuity of the action of `𝒮(G̃)`
  (§2.5), the same formula gives the joint continuity in (a) locally in `ν`, which the
  statement of Theorem 11.7 does not record. At one
  parameter the conclusion of (a) is Proposition 11.2 for `I_K(σ)` with `π_{σ,ν}`. The
  statement of (a) is what the consumer below uses; (b) needs the Schwartz algebra
  `𝒮(G̃)` as a definition. *Source and coverings.* Bernstein–Krötz assume `G` linear (§1,
  p. 2 and §4, p. 20). For linear groups, the proof of Theorem 11.5 uses double induction
  to reduce to minimal principal series (p. 49), then uses a finite-dimensional group
  representation with the inducing compact type in its unipotent invariants, up to an
  `A`-character. Appendix A applies the spherical estimates of Theorem 12.3 and the
  Schwartz construction of Theorem 12.8. For the connected metaplectic double cover of
  `SL₂(ℝ)`, the complexified differential of a finite-dimensional representation integrates
  to `SL₂(ℂ)`. Its restriction to `SL₂(ℝ)`, pulled back to the cover, agrees with the
  original representation by connectedness. The covering kernel therefore acts trivially
  on the unipotent invariants used in the reduction. The inverse image of `{±I}` in the
  cover is cyclic of order four and has a character acting by `−1` on the nontrivial
  kernel element. For this genuine inducing type, the proposed extension to covers
  requires a Schwartz preimage estimate for genuine principal series or a direct
  holomorphic lifting result for covering groups. *Overlap.* The Library
  has the single-parameter lifting for `GL_n(F)` and `p = id` only, in two forms, and no
  family form. `Langlands.Archimedean.realSmoothCasselmanWallachExtension :
  RealSmoothCasselmanWallachExtensionStatement` (module
  `Langlands.Representation.Archimedean.SmoothCasselmanWallachProof`) treats an
  irreducible admissible module of `GL_(r+1)(ℝ)` realized in a Banach representation
  (S2.11). The property `Langlands.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension F n χ`
  (module `Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesBanachExtension`)
  is the conclusion of (a) at one parameter for the minimal principal series of
  `GL_n(F)`, with `‖T h‖` bounded by finitely many supremum norms on `K` of
  right-derivative words; it is proved for `GL_(r+1)(ℝ)` by
  `Langlands.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension.principalSeriesBanachExtension_succ`,
  and for `GL_n(ℂ)` it is `ComplexPrincipalSeriesBanachExtensionStatement` (module
  `…NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtensionStatement`),
  which that module states and does not prove. The family statement extends these rather
  than replacing them: its target carrier `E^∞` is the Library's
  `Langlands.Archimedean.DerivativeSmoothVectors I π` (module
  `Langlands.Representation.Archimedean.SmoothDerivativeTopology`), defined for every Lie
  group and Banach representation with the topology of all word derivatives, and for
  `G = GL_n(F)`, `p = id` and minimal `P` the conclusion of (a) at each `ν ∈ Ω` is to be the
  property `PrincipalSeriesBanachExtension`, with the constants of its bound uniform for
  `ν` in compact subsets of `Ω`. *Consumer.* The extension of Bernstein–Lapid's
  Theorem 2.3 from `K_∞`-finite to smooth sections of finite level, Bernstein–Krötz's
  Remark 11.8 (p. 50) carried to the adelic quotient. Remark 11.8 applies to a quotient by
  a discrete subgroup of finite covolume (Example 11.1 (a), p. 46), and the fixed-level
  quotient of `G(F) \ G(𝔸)` need not have finite volume: for `GL_1` over `ℚ` at level
  `Ẑ^×` it is `ℝ^× / {±1} ≅ ℝ_{>0}`, of infinite volume for `dt/t`. So the connected split
  central direction is separated first: `G(𝔸) = A_G × G(𝔸)^1`, with `A_G` the identity
  component of the real points of the maximal `ℚ`-split central torus of `Res_{F/ℚ} G`,
  and `G(𝔸)^1` the common kernel of the `|χ|_𝔸` for the rational characters `χ` of `G`
  (on a covering, through the preimage of `G(𝔸)^1` and the unique lift of the simply
  connected group `A_G`). At a fixed level the quotient of the norm-one part is a finite union of quotients
  `Γ_i \ G̃_∞^1` by arithmetic lattices of finite covolume, and the dependence on `A_G` is
  recovered from `E(ag, φ, λ) = e^{⟨λ, H_P(a)⟩} E(g, φ(a ·), λ)` for `a ∈ A_G` (`ρ_P`
  vanishes on `H_P(A_G)`), where `φ(a ·)` is again a section. Suppose that on a
  neighbourhood of a parameter `ν₀`, a product of powers of affine root forms clears
  the poles for the entire fixed-level inducing family. Suppose also that on each
  lattice component the cleared `K_∞`-finite series form an intertwining family
  holomorphic on that neighbourhood into the smooth vectors of a fixed weighted
  Banach representation `L²_α(Γ_i \ G̃_∞^1)` as in Remark 11.8. Part (a) then extends
  the cleared family to the smooth inducing space, and division gives the local
  meromorphic continuation. Theorem 2.3(6) and the §8.6 Corollary of Bernstein–Lapid
  (2024, pp. 191, 226) fix an inducing section before bounding its poles and growth.
  The common neighbourhood, clearing factor and Banach target are separate inputs
  for the family argument. For example, on an algebraic direct sum with basis `e_j`,
  the family `T(z)e_j = z⁻ʲ` has only the hyperplane `z = 0` as a pole for every section
  and requires unbounded clearing orders as the section varies. Inputs:
  D1.1–D1.5, D1.7, D4.1–D4.3, D6.1, D6.1′, D6.2, S5.2. Source:
  Bernstein–Krötz 2014, Example 11.1 (a), p. 46, Proposition 11.2, pp. 46–47, §11.3, Theorems 11.5–11.7,
  pp. 48–49, the proof of Theorem 11.7 and Remark 11.8, p. 50.

### WP7. Tempered representations and discrete series

Knapp's theorems cited here are for connected linear groups. For finitely many
components the definitions and S2.8, S6.3, S6.4 pass from `G⁰` directly: `G = K G⁰`
(S1.2), and for `k ∈ K` a `K`-finite matrix coefficient `x ↦ ⟨π(kx)v, w⟩` on the coset
`kG⁰` is the `K⁰`-finite coefficient `⟨π(x)v, π(k)⁻¹w⟩` of `π|_{G⁰}`, so `L^p` conditions
on `G` and on `G⁰` agree.

- D7.1 `HasLpCoefficients`, `IsTempered`, `IsDiscreteSeries`, `IsTemperedXi` —
  `Tempered`. Inputs: D1.6, D4.1, D4.3, `Langlands.HarishChandraSchwartz.weight`.
  Source: Knapp 1986, §VII.11, p. 198; Borel–Wallach 2000, 0.2.8, p. 4 (the classical
  definition, unitary on `G` and modulo the full centre; compared with D7.1 in S6.5).
- D7.1′ `identityComponent`, `IsCompactCartan`, `HasCompactCartan`, `compactCartanSubgroup`,
  `IsEllipticCartan` — `CompactCartan`. *Identity component.* `R.identityComponent`, a
  `RealReductiveGroup 𝔸 G⁰` with `G⁰ = Subgroup.connectedComponentOfOne G`, is the
  structure of D1.1 with the `†`, `equations` and `hull` of `R` and the restriction of
  `toUnits`. The fields `isEmbedding` and `range_le` restrict. `G` is a manifold
  modelled on `𝔤` (D1.3), hence locally connected, so `G⁰` is open in `G` and its image is
  open in `hull` (`isOpen_range`). The Cartan involution `θ(g) = (g†)⁻¹` (D1.2, `cartan`)
  is a continuous automorphism of `G`, so it maps `G⁰` to itself (`dagger_mem_range`).
  The Lie algebra of `G⁰` is `𝔤`, as a subspace of `𝔸`, since the curves `t ↦ exp(tX)`
  lie in `G⁰`, and its maximal compact subgroup is `K ∩ G⁰`. Both Lie algebras are Lie
  subalgebras of `𝔸` (D1.3), the module proves
  `R.identityComponent.lieAlgebra = R.lieAlgebra`, and objects of the two structures are
  compared through it (Mathlib `LieSubalgebra.equivOfEq`).
  *Compact Cartan subalgebras.* For a Lie subalgebra `𝔥 ⊆ 𝔤`, `R.IsCompactCartan 𝔥` is
  `R.IsCartanSubalgebra 𝔥 ∧ 𝔥 ≤ R.realKAlgebra` (D14.1, D1.3): `𝔥` is a Cartan
  subalgebra of `𝔤` contained in `𝔨`. It is θ-stable, as θ is `1` on `𝔨`, and has split
  rank `0` (D14.1). A Cartan subalgebra contains the centre `𝔷` of `𝔤`, so
  `𝔞_G = 𝔭 ∩ 𝔷` (`lieSplitComponent`) is `0`: a group with a compact Cartan subalgebra
  has no split centre. `R.HasCompactCartan` is `∃ 𝔥, R.IsCompactCartan 𝔥`; for `M` it is
  the condition of D6.1′ (a Cartan subalgebra of `𝔪` contained in `𝔨`). "The identity
  component of `H` has a compact Cartan subgroup" (D7.2) is
  `R.identityComponent.HasCompactCartan`, equivalently `R.HasCompactCartan`, as the Lie
  algebras agree.
  *Compact Cartan subgroup.* `R.compactCartanSubgroup 𝔥 : Subgroup G` is the centralizer of
  `𝔥` in the identity component, `B = {g ∈ G⁰ : Ad(g) X = X for X ∈ 𝔥}` (`adjoint`,
  D1.7): Wallach's Cartan subgroup (2.3.6, p. 59) of the connected group `G⁰`, not of
  `G` or `⁰G`. For a compact Cartan subalgebra `𝔥`, `B` is the analytic subgroup with Lie
  algebra `𝔥`, a maximal torus of `K ∩ G⁰`. Indeed, by the Cartan decomposition (S1.2)
  `G⁰ = (K ∩ G⁰) exp 𝔭` with `K ∩ G⁰` connected. For `b = k exp X ∈ B` (`k ∈ K ∩ G⁰`,
  `X ∈ 𝔭`) the element `θ(b)⁻¹ b = exp 2X` fixes `𝔥`, since θ fixes `𝔥`. As `ad X` is
  symmetric for the positive form `−Tr(Y θZ)`, `e^{2 ad X} = 1` on `𝔥` gives `ad X = 0`
  there, so `X ∈ 𝔷_𝔤(𝔥) ∩ 𝔭 = 𝔥 ∩ 𝔭 = 0` (a Cartan subalgebra of the reductive `𝔤` is
  its own centralizer). So `B = Z_{K∩G⁰}(𝔥)`. Being its own centralizer, `𝔥` is a maximal
  abelian subalgebra of `𝔨`, so the closure `T` of `exp 𝔥` is a maximal torus of the
  connected compact group `K ∩ G⁰`, with Lie algebra `𝔥`, and
  `Z_{K∩G⁰}(𝔥) = Z_{K∩G⁰}(T) = T` (Knapp 1986, Corollary 4.23, as used in §IV.9,
  p. 101). Hence `B = T = exp 𝔥` is compact, connected and abelian, and it is its own
  centralizer in `G⁰`: an element centralizing `B` fixes its Lie algebra `𝔥`. It is
  Knapp's compact Cartan subgroup, the analytic subgroup with Lie algebra `𝔟 = 𝔥`
  (pp. 310 and 460). `G⁰` lies in `⁰G` (D1.6, `zeroGroup`): a continuous homomorphism
  `χ : G⁰ → ℝ_{>0}` has a differential vanishing on `[𝔤, 𝔤]`, on `𝔷 ∩ 𝔨` (its values
  on the compact group `K ∩ G⁰` are `1`) and on `𝔷 ∩ 𝔭 = 0`, so `χ = 1`; in particular
  `⁰G = G` for connected `G`, and `B ⊆ ⁰G`.
  *Elliptic Cartan subalgebras.* `R.IsEllipticCartan 𝔥` is
  `R.IsThetaStableCartan 𝔥 ∧ R.splitRank 𝔥 = 0` (D14.1). Then `𝔥 ∩ 𝔭 = 𝔞_G` and
  `𝔥 = 𝔟 ⊕ 𝔞_G` with `𝔟 = 𝔥 ∩ 𝔨`. This Lie-algebraic notion carries the infinitesimal
  character of a parameter with an `A_G`-part (D7.1‴). No group is attached to it here:
  in the example of §1.7 (the orthogonal group of `J`) `𝔥 = 𝔭 = 𝔞_G` is elliptic, and its
  centralizer in `⁰G = G` contains the noncompact positive diagonal group. A compact
  Cartan subalgebra is elliptic, with `𝔟 = 𝔥`, and an elliptic one is compact when
  `𝔞_G = 0`. For `G` of inner type with `⁰G` connected, `𝔤 = ⁰𝔤 ⊕ 𝔞_G` with `⁰𝔤` the
  Lie algebra of `⁰G` (S1.4), and `𝔨 ⊆ ⁰𝔤`, as `K ⊆ ⁰G`. So `𝔱 ↦ 𝔱 ⊕ 𝔞_G` maps the
  compact Cartan subalgebras of `⁰G` (D1.8, `zeroReductive`) onto the elliptic Cartan
  subalgebras of `𝔤`. `Ad(⁰G)` fixes the central `𝔞_G`, so the compact Cartan subgroup of
  `𝔱` for `⁰G` is the Cartan subgroup `cartanSubgroup (𝔱 ⊕ 𝔞_G)` of D14.1, as subgroups
  of `⁰G`. S6.1′, S13.1′ and S14.5 pass between the two descriptions this way.
  Inputs: D1.1–D1.3, D1.6, D1.7, D14.1, Mathlib `Subgroup.connectedComponentOfOne`,
  `LieSubalgebra.equivOfEq`. Source: Wallach 1988, 2.1.1, p. 42 (an open subgroup of a
  real reductive group satisfies the definition), §2.3, pp. 56–59 (θ-stable Cartan
  subalgebras, and the Cartan subgroup as a centralizer, 2.3.6, p. 59); Knapp 1986,
  §IV.9, p. 101 (`W(T : G) = N_G(T)/Z_G(T)` and `Z_G(T) = T` for a maximal torus of a
  compact connected group, Corollary 4.23), p. 310 (`B` the analytic subgroup with Lie
  algebra `𝔟`) and §XII.7, p. 460 (`rank G = rank K`, a compact Cartan subgroup `B` with
  Lie algebra `𝔟`).
- D7.1″ `rootSpace`, `IsRoot`, `IsCompactRoot`, `IsPositiveSystem`, `IsSimpleRoot`, `rho`,
  `corootVector`, `rootPairing`, `IsDominant`, `IsRegularParameter`, `rootReflection`,
  `IsCharacterDifferential`, `IsAnalyticallyIntegral`, `IsHarishChandraParameter`,
  `weylQuotient`, `compactWeylGroup`, `ambientWeylGroup`, `weylAct`, `IsWeylConjugate`,
  `RegularParameterOrbit`, `IsRealizedReflection` — `HarishChandraParameter`. The roots,
  positive systems and the pairing are defined for `𝔟 = 𝔥 ∩ 𝔨`, `𝔥` an elliptic Cartan
  subalgebra (D7.1′); the characters, parameters and Weyl groups for a compact one, with
  `𝔟 = 𝔥` and `B = R.compactCartanSubgroup 𝔥`. Forms are `ℝ`-linear maps `𝔟 → ℂ`, that
  is, `ℂ`-linear forms on `𝔟_ℂ`.
  *Roots.* For a subspace `𝔰 ⊆ 𝔤` and `α : 𝔰 → ℂ`,
  `rootSpace 𝔰 α = {Y ∈ 𝔤_ℂ : [X, Y] = α(X) Y for X ∈ 𝔰}` (D1.4, `X` acting as
  `1 ⊗ X`), and `α` is a root (`IsRoot 𝔰 α`) if `α ≠ 0` and its root space is not `0`.
  For `𝔰 = 𝔟` these are the roots of `(𝔤_ℂ, 𝔥_ℂ)` restricted to `𝔟` (they vanish on the
  central `𝔞_G`), with one-dimensional root spaces and imaginary values. D14.2 takes the
  roots of `(𝔤_ℂ, 𝔥_ℂ)` as `IsRoot 𝔥`. A root of `𝔟` is *compact* if its root space lies in
  `𝔨_ℂ` (`kAlgebra`) and *noncompact* otherwise. θ fixes `𝔟`, so it acts on a root
  space by `±1`, and a noncompact root space lies in `𝔭_ℂ`.
  *Positive systems.* The roots of `𝔟` form a finite set, the restrictions to `𝔟` of the
  roots of `(𝔤_ℂ, 𝔥_ℂ)`. A positive system is a set of roots: `Δ⁺` is a positive system
  if `Δ⁺ = {α : IsRoot 𝔟 α ∧ Im α(X₀) > 0}` for some `X₀ ∈ 𝔟` with `α(X₀) ≠ 0` for every
  root `α` (the roots in the Weyl chamber of `X₀`; Knapp 1986, (9.49), p. 310, selects
  them from `Δ` in the same way). The condition `IsRoot 𝔟 α` matters: the half-space
  `{α : Im α(X₀) > 0}` of all forms is infinite, and for `SL₂(ℝ)` it contains every
  positive multiple of the root positive on `X₀`. In Lean `Δ⁺` is a `Finset` of the
  root subtype (or a set of forms each satisfying `IsRoot 𝔟`), so the sum below is
  finite. `ρ_{Δ⁺} = ½ Σ_{α∈Δ⁺} α`, and a simple root of `Δ⁺` is an element of `Δ⁺` that is
  not the sum of two elements of `Δ⁺`.
  *Pairing.* The trace form `Tr(XY)` (`traceForm`, module `Parabolic`) is invariant, and
  `−Tr` is positive definite on `𝔨` by the positivity of `†`. For a form `α`,
  `corootVector α = H_α ∈ 𝔟` is the vector with `−Tr(H_α X) = Im α(X)` for `X ∈ 𝔟`, and
  `⟨λ, α⟩ = Im λ(H_α)` (`rootPairing`). On the imaginary-valued forms this is the inner
  product dual to `−Tr`. Knapp's pairing comes from another invariant form that is
  positive on `𝔨`. `H_α` is orthogonal to the centre and lies in the simple ideal of
  `α`, and on a simple ideal the two forms differ by a positive factor. So the
  conditions below, which use only the sign of `⟨λ, α⟩` and the reflections, are
  Knapp's. `IsDominant Δ⁺ λ` is `⟨λ, α⟩ ≥ 0` for `α ∈ Δ⁺`, `IsRegularParameter λ` is
  `⟨λ, α⟩ ≠ 0` for every root `α`, and `λ` is singular otherwise.
  `rootReflection α X = X − 2 (Im α(X)/Im α(H_α)) H_α` is the reflection `s_α` of `𝔟`.
  *Characters and parameters.* A continuous character `ξ : B → ℂˣ` has differential
  `ν` (`IsCharacterDifferential ξ ν`) if `ξ(exp X) = e^{ν(X)}` for `X ∈ 𝔟` (`exp` of D1.3;
  `exp 𝔟 ⊆ B`), and `dX^*(B)` is the set of these differentials
  (`IsAnalyticallyIntegral`). Every root `α` lies in `dX^*(B)`: `Ad(b)` (`complexAdjoint`,
  D1.7) commutes with `ad 𝔥`, so it acts on the one-dimensional root space by a scalar
  `ξ_α(b)`, a character with differential `α`. `IsHarishChandraParameter λ` says that
  `λ − ρ_{Δ⁺} ∈ dX^*(B)` for some positive system `Δ⁺` making `λ` dominant. Then this
  holds for every positive system, dominant or not, since `ρ_{Δ⁺} − ρ_{Δ'⁺}` is a sum of roots. Every `λ`
  is dominant for some positive system, so the parameters are the elements of the shifted
  lattice `ρ + dX^*(B)` of S6.1′. They take imaginary values, as `B` is compact.
  *Weyl groups.* For subgroups `S` and `B` of a group, `weylQuotient S B` is
  `W(B : S) = N_S(B)/Z_S(B)`, the normalizer of `B` in `S` modulo the centralizer, a
  normal subgroup of it. Two quotients for the same torus `B` are used:
  `R.compactWeylGroup 𝔥 = W(B : G⁰)` (`S = G⁰`), the Weyl group of Harish-Chandra's
  formula (D7.1‴, S6.1′), and, for `𝔥` a compact Cartan subalgebra of
  `R.identityComponent` with torus `B ⊆ G⁰`, `R.ambientWeylGroup 𝔥 = W(B : G)`, the
  quotient `weylQuotient ⊤ B′` for the image `B′` of `B` in `G` (D7.2, with `G = H`).
  Since `B` is connected with Lie algebra `𝔥`, `n ∈ G` normalizes `B` iff
  `Ad(n) 𝔥 = 𝔥`, and centralizes `B` iff `Ad(n)` is `1` on `𝔥`. So `W(B : S)` acts
  faithfully on `𝔥` by `Ad` (D1.7), and `Z_{G⁰}(B) = B` (D7.1′). An element `n` of
  `N_G(B)` acts on forms by `(n·λ)(X) = λ(Ad(n)⁻¹X)` (`weylAct`, stated on `N_G(B)`); the
  action factors through `W(B : G)`, and `det(w) = det(Ad(w)|_𝔟)`. `Ad(n)` maps the root
  space of `α` to that of `n·α`, so the action permutes the roots. It is conjugation in
  `𝔸`, so it preserves the trace form, and `⟨n·λ, n·α⟩ = ⟨λ, α⟩`; hence it preserves
  regularity and maps the positive system of `X₀` to that of `Ad(n)X₀`, one making `λ`
  dominant to one making `n·λ` dominant. It maps `dX^*(B)` to itself
  (`ξ ↦ ξ(n⁻¹ · n)`), so it preserves the Harish-Chandra parameters.
  `IsWeylConjugate λ λ′` is `∃ n ∈ N_{G⁰}(B), λ′ = n·λ`, an equivalence relation, and
  `RegularParameterOrbit 𝔥` is the quotient of the regular Harish-Chandra parameters by
  it: the set of `W(B : G⁰)`-orbits of S6.1′ (i).
  *Comparison with D14.1.* For connected `G`, `⁰G = G` (D7.1′), the Cartan subgroup
  `cartanSubgroup 𝔥 = Z_{⁰G}(𝔥)` of D14.1 is `B`, and, as `Z_G(B) = B`,
  `cartanWeylGroup 𝔥 = N_{⁰G}(B)/B` is `W(B : G⁰) = W(B : G)`, with the same action on
  `𝔥`. For a disconnected group the quotients differ in general: D14.1 centralizes `𝔥`
  in all of `⁰G`, and the normalizer of `B` in `G` can meet several components.
  *Realized reflections.* `IsRealizedReflection R′ 𝔥 α`, for a real reductive group `R′`
  on the same `𝔸` (the ambient group), says that some `h` in the group of `R′` satisfies
  `h X h⁻¹ = s_α X` in `𝔸` for every `X ∈ 𝔟`. Such an `h` normalizes `B = exp 𝔟`, and
  the condition says that `s_α` is the image of an element of `W(B : H)`, `H` the group
  of `R′`. With `R′ = R` it is `s_α ∈ W(B : G)`. D7.2 takes `R` to be
  `R_H.identityComponent` and `R′ = R_H`, so that the reflection is tested in the full
  group `H`. Stating the condition by conjugation in `𝔸` lets a root of `H⁰` be compared
  with the elements of `H`. Every compact root `α` has `s_α ∈ W(B : G⁰)`: for connected
  `G⁰`, `W(B : G⁰) = W(B : K ∩ G⁰)` is the Weyl group `W_K` of the compact roots (Knapp
  1986, p. 310, by Theorem 4.41).
  Inputs: D7.1′, D1.3, D1.4, D1.7, D14.1, Library `traceForm` (module
  `…RealReductive.Parabolic`), Mathlib `Subgroup.normalizer`, `Subgroup.centralizer`.
  Source: Harish-Chandra 1966, §1, p. 3 (the characters of `B` as a lattice in the
  real-valued forms on `(−1)^{1/2} 𝔟`, the roots of `(𝔤, 𝔟)` and their pairing by the
  Killing form, `W_G = N_G(B)/B` for connected `G`); Knapp 1986, §XII.7, p. 460 (integral
  forms on `𝔟`, a positive system making `λ` dominant, the `Δ⁺`-simple compact roots),
  Chapter IX, p. 310 (`W_K = W(B : G)` for connected `G`, `B` the analytic subgroup of
  `𝔟`), and §IV.9, p. 101 (`W(T : G) = N_G(T)/Z_G(T)`); Knapp–Zuckerman 1982, Part I, §1,
  p. 394 (the compact Cartan subgroup `B` as the connected analytic subgroup of the
  identity component, distinct from the full centralizer of its Lie algebra, and
  `W(B : G) = N_G(B)/Z_G(B)`).
- D7.1‴ `IsInfinitesimalCharacterOfParameter`, `compactPartInclusion`,
  `positiveRootsOfForm`, `IsDiscreteSeriesCharacterFormula`, `IsDiscreteSeriesOfParameter`
  — `DiscreteSeriesParameter`.
  *Infinitesimal character of a parameter.* For an elliptic Cartan subalgebra `𝔥`
  (D7.1′) with `𝔟 = 𝔥 ∩ 𝔨`, a positive system `Δ⁺` of the roots of `𝔟` (D7.1″), forms
  `λ : 𝔟 → ℂ` and `ν : 𝔞_G → ℂ` (`lieSplitComponent`), and `χ : Z(𝔤_ℂ) → ℂ`
  (`envelopingCenter`, D1.4), `IsInfinitesimalCharacterOfParameter 𝔥 Δ⁺ λ ν χ` says:
  there are a `𝔤_ℂ`-module `W` and a vector `w ≠ 0` in it, annihilated by the root spaces
  of `Δ⁺`, on which `X ∈ 𝔟` acts by `(λ − ρ_{Δ⁺})(X)`, `X ∈ 𝔞_G` by `ν(X)`, and
  `z ∈ Z(𝔤_ℂ)` by `χ(z)`. The positive system is an argument, so that a consumer
  computes `χ` from one vector for one `Δ⁺`; S6.1′ and S13.1′ use the `Δ⁺` that makes `λ`
  dominant, the one of the character formula below. The form `ν` is needed because
  `𝔟_ℂ` is a Cartan subalgebra of `⁰𝔤_ℂ` but not of `𝔤_ℂ` when `𝔞_G ≠ 0`, and without
  `ν` every `χ_{(λ,ν)}` would qualify. If `𝔞_G = 0`, as for `⁰G` (D1.8, `zeroReductive`)
  and for every group with a compact Cartan subalgebra (D7.1′), then `𝔥 = 𝔟` is compact
  and `ν = 0` is the only form. `𝔥_ℂ = 𝔟_ℂ ⊕ 𝔞_{G,ℂ}` is a Cartan
  subalgebra of `𝔤_ℂ`, the roots of `(𝔤_ℂ, 𝔥_ℂ)` are those of `𝔟` extended by `0` on
  the central `𝔞_G`, and `z` acts on such a `w` by `γ(z)(λ, ν)`, with `γ` the
  Harish-Chandra homomorphism: by Knapp 1986, Lemma 8.17 and (8.24)–(8.25),
  pp. 219–220, `z` lies in `γ′(z) + Σ_{α∈Δ⁺} U(𝔤_ℂ)E_α` and
  `γ(z)(Λ) = γ′(z)(Λ − ρ)`. The Verma module of highest weight `(λ − ρ_{Δ⁺}, ν)`
  provides `W` (p. 221). So for every `Δ⁺` exactly one `χ` qualifies,
  `χ_{(λ,ν)} = γ(·)(λ, ν)`, and it does not depend on `Δ⁺` (Theorem 8.18, p. 220).
  `Z(𝔤_ℂ)` is `Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)`,
  the centre that `Langlands.Archimedean.HasInfinitesimalCharacter` (module
  `…Archimedean.RealGenericLargeReduction`) uses for `L = 𝔤_ℂ`, so the two notions meet
  without a bridge. A representation has the infinitesimal character of parameter
  `(λ, ν)` if `Z(𝔤_ℂ)` acts on its Harish-Chandra module by such a `χ`. A highest weight
  vector of the finite-dimensional representation of highest weight `λ − ρ` is such a
  `w`, which gives the description of S6.1′ (Borel–Wallach 2000, II.5.1, p. 40).
  The predicate takes its forms on `𝔟 = 𝔥 ⊓ 𝔨`; `compactPartInclusion 𝔥 : 𝔟 → 𝔥` is the
  inclusion. For a compact `𝔥` (so `𝔟 = 𝔥`, but the two types differ), a form `λ` and a
  positive system `Δ⁺` on `𝔥`, the infinitesimal character of `λ` is a `χ` with
  `IsInfinitesimalCharacterOfParameter 𝔥 ((· ∘ₗ compactPartInclusion 𝔥) '' Δ⁺)
  (λ ∘ₗ compactPartInclusion 𝔥) 0 χ`; S6.1′, S13.1′ and D7.2 state it in this form, with
  `Δ⁺ = positiveRootsOfForm 𝔥 λ` (below) in S6.1′ and S13.1′, and with the given positive
  system making `λ` dominant in D7.2.
  *Discrete series of a parameter.* Let `𝔥` be a compact Cartan subalgebra (D7.1′), so
  `𝔟 = 𝔥`, `𝔞_G = 0` and `B = R.compactCartanSubgroup 𝔥 ⊆ G⁰ ⊆ ⁰G`. For a regular
  Harish-Chandra parameter `λ` (D7.1″), a measure `μ` on `⁰G` and a Hilbert
  representation `δ` of `G` (D4.1), `IsDiscreteSeriesOfParameter 𝔥 λ μ δ` says: `μ` is a
  Haar measure (Mathlib `MeasureTheory.Measure.IsHaarMeasure`; it is non-zero and
  positive on non-empty open sets), `δ` is irreducible, `IsDiscreteSeries R δ μ` (D7.1),
  and there are a character `η` of `A_G` and a function `Θ` with
  `IsRegularCharacterFunction δ η μ Θ` (D13.1′, where this argument is written `χ`; it
  is not an infinitesimal character), and continuous characters `ξ_w` of `B` with
  differentials `wλ − ρ` (`w ∈ W(B : G⁰)`, `compactWeylGroup`), such that for every
  regular `b ∈ B` (D13.1)

  `Θ(b) ∏_{α∈Δ⁺} (1 − ξ_{−α}(b)) = (−1)^q Σ_{w∈W(B : G⁰)} det(w) ξ_w(b)`.

  Here `Δ⁺ = {α : ⟨λ, α⟩ > 0}` (`positiveRootsOfForm 𝔥 λ`), `ρ = ρ_{Δ⁺}`,
  `q = ½ dim(⁰G/K)` and `ξ_{−α}` is the character of `B` on the root space of `−α`. The
  identity for a given function `Θ : ⁰G → ℂ`, with the `ξ_w`, `det(w)` and `ξ_{−α}`
  quantified inside, is the separate predicate `IsDiscreteSeriesCharacterFormula 𝔥 λ Θ`,
  and `IsDiscreteSeriesOfParameter` asks it of a regular character function of `δ`. A
  statement that supplies its own `Θ`, such as S13.1′, uses the separate predicate.
  Each `wλ − ρ = w(λ − ρ) + (wρ − ρ)` lies in `dX^*(B)`, so the `ξ_w` exist, and they
  are unique, as `B` is connected. The Haar
  measure is part of the definition because D7.1 and D13.1′ accept any measure: for
  `μ = 0` all integrated operators and integrals vanish, so every `Θ` satisfies the
  trace identity. For `G = U(1)`, the trivial `δ` and `μ = 0`, every `Θ_n(z) = zⁿ` would
  satisfy the formula (`B = G`, no roots, `W` trivial), and the predicate would hold for
  every parameter `n`. The predicate is used for connected groups: S6.1′ and S13.1′ apply
  it to connected `⁰G` (through D1.8), and D7.2 to `H⁰`. It is defined for every `R`, but
  for a disconnected `G` it is not the classification of S6.1′ (see the example of `S₃`
  there).
  *Regular elements of `B`.* "Regular" is that of D13.1, for `b` as an element
  of `⁰G`. `Ad(b)` is `1` on `𝔥_ℂ` and `ξ_α(b)` on the root space of `α`, so
  `det((t + 1) − Ad b) = t^ℓ ∏_α (t + 1 − ξ_α(b))` with `ℓ = dim 𝔥`, and
  `D_ℓ(b) = ∏_α (1 − ξ_α(b))`. So `b` is regular iff `ξ_α(b) ≠ 1` for every root, and
  then the product on the left does not vanish. These elements are dense in `B`: the
  others form the finite union of the proper closed subgroups `ker ξ_α`. The values of
  `Θ` there are determined by `δ`: by D13.1′ (i) `Θ` is continuous on the regular
  elements of `⁰G`, an open set; by (iii) two such functions for `δ` have the same
  integrals against the test functions, hence agree `μ`-almost everywhere; the set where
  they differ is then an open `μ`-null subset of the regular set, and it is empty because
  the Haar measure `μ` is positive on non-empty open sets. Dividing by the product gives
  the formula of S13.1′,
  `Θ(b) = (−1)^q Σ_w det(w) ξ_{wλ−ρ}(b) / ∏_{α∈Δ⁺} (1 − ξ_{−α}(b))`, in Knapp's
  normalization (`ε(λ) = 1` for the positive system of `λ`). Where `ξ_ρ` exists, it is
  Knapp 1986, Theorem 12.7 (a), p. 436 (the numerator
  `(−1)^q Σ_{w∈W_K} det(w) ξ_{wλ}` on `B`, with `W(B : G⁰) = W_K`, D7.1″) divided by the
  Weyl denominator `ξ_ρ ∏_{α∈Δ⁺} (1 − ξ_{−α})`.
  *A fixed positive system.* For a positive system `Δ₀⁺` with half-sum `ρ₀`, let
  `S = {β ∈ Δ₀⁺ : ⟨λ, β⟩ < 0}`. Then `Δ⁺ = (Δ₀⁺ ∖ S) ∪ (−S)` and `ρ₀ − ρ = Σ_{β∈S} β`.
  Since `1 − ξ_β = −ξ_β (1 − ξ_{−β})`,
  `∏_{α∈Δ⁺} (1 − ξ_{−α}) = (−1)^{|S|} ξ_{ρ₀−ρ} ∏_{α∈Δ₀⁺} (1 − ξ_{−α})`, with
  `ξ_{ρ₀−ρ} = ∏_{β∈S} ξ_β`. Dividing the defining identity by `ξ_{ρ₀−ρ}` gives

  `Θ(b) ∏_{α∈Δ₀⁺} (1 − ξ_{−α}(b)) = (−1)^q ε₀(λ) Σ_{w∈W(B : G⁰)} det(w) ξ_{wλ−ρ₀}(b)`,

  with `ε₀(λ) = (−1)^{|S|} = sign ∏_{α∈Δ₀⁺} ⟨λ, α⟩` and `ξ_{wλ−ρ₀} = ξ_w ξ_{ρ₀−ρ}⁻¹`,
  the character with differential `wλ − ρ₀`. This is Harish-Chandra's normalization, with
  one positive system for all parameters and the sign `ε(λ)` of Theorem 16.
  *Uniqueness of the parameter.* Let `δ` satisfy the predicate for regular `λ` and `λ′`,
  with the same `Θ` on the regular elements of `B` (above). The fixed-`Δ₀⁺` form gives
  `ε₀(λ) Σ_w det(w) ξ_{wλ−ρ₀} = ε₀(λ′) Σ_w det(w) ξ_{wλ′−ρ₀}` on the regular elements
  of `B`, hence on `B` by density and continuity. Characters of `B` with different
  differentials are different, hence linearly independent. The `wλ`, `w ∈ W(B : G⁰)`,
  are distinct: `W(B : G⁰)` acts faithfully on `𝔟` (D7.1″) as a subgroup of the Weyl group
  of the roots (Knapp 1986, p. 310), in which only `1` fixes a regular form. So both
  sides are sums of distinct characters with coefficients `±1`, the two sets
  `{wλ − ρ₀}` and `{wλ′ − ρ₀}` agree, and `λ′ ∈ W(B : G⁰) λ`. Comparing numerators for
  the two positive systems `Δ⁺(λ)` and `Δ⁺(λ′)` without this change of denominator would
  not suffice: for `SL(2, ℝ)` the parameters `ρ` and `−ρ` both have numerator `1`.
  *Equivalence.* Let `T` be a continuous linear isomorphism from the space of `δ` to that
  of `δ′` with `T δ(g) = δ′(g) T`, both representations unitary on `⁰G` (bounded
  equivalence). Then `IsDiscreteSeriesOfParameter 𝔥 λ μ δ` implies the same for `δ′`.
  Irreducibility passes through `T`. `T` and `T*` intertwine the actions of `K`, so they
  preserve `K`-finite vectors, and `⟨δ′(g)Tv, w⟩ = ⟨δ(g)v, T*w⟩`, so `δ′` has the
  square-integrable coefficients of D7.1. `δ′(f) = T δ(f) T⁻¹` has the trace of `δ(f)`
  (D5.1), so the same `η` and `Θ` serve.
  *Why the character.* The predicate characterizes the discrete series of parameter `λ`
  by Harish-Chandra's character on the regular elements of `B`. Harish-Chandra 1966,
  Theorem 16, p. 96, gives, for connected semisimple `G` and each regular `λ`, a unique
  discrete series `ω(λ)` with `Θ_{ω(λ)} = (−1)^q ε(λ) Θ_λ`. The map `λ ↦ ω(λ)` is
  surjective, and `ω(λ₁) = ω(λ₂)` iff `λ₁` and `λ₂` are `W_G`-conjugate. On the regular
  elements of `B`, `Θ_λ` is the quotient of `Σ_{s∈W_G} ε(s) ξ_{sλ}` by the Weyl
  denominator (S13.1′). For connected `G`, if `δ` satisfies the predicate, then
  `δ = ω(λ′)` for some `λ′`, which also satisfies it, and the uniqueness above gives
  `λ′ ∈ W(B : G⁰) λ`, so `δ ≅ ω(λ)`. Conversely `ω(λ)` satisfies it. The passage to
  connected `⁰G` with compact centre and to the shifted lattice is that of S13.1′. The
  ρ-cover of D14.2 is not needed: the quotient is written with the integral `wλ − ρ`.
  The alternative, the infinitesimal character `χ_λ` with the lowest `K`-type
  `λ + ρ_n − ρ_k` (S6.6), would need a further uniqueness theorem to characterize the
  representation and is not used.
  *Consequences.* S6.1′ keeps its content. Every regular parameter has a discrete series
  of parameter `λ`, and two parameters give equivalent ones iff they are
  `W(B : G⁰)`-conjugate. Every discrete series of a connected `⁰G` has a parameter, and
  it has the infinitesimal character of parameter `λ`. For S13.1′ the formula becomes the
  defining property: it asserts that every discrete series `π` of `G` modulo `A_G`
  satisfies `IsDiscreteSeriesOfParameter 𝔥 λ μ π` for `⁰G` (`zeroReductive`, D1.8, where
  `𝔞 = 0`) and some regular `λ`, with the infinitesimal character of parameter `(λ, 0)`.
  The existence of `λ` is its content. In S14.5 (a) the case of the discrete series of
  parameter `λ` is this definition multiplied by `ξ_ρ` on the ρ-cover (D14.2), a
  transcription; S14.5's Cartan subgroup of split rank `0` is `B` by the comparison in
  D7.1′. The general shape of (a) and the case of limits keep their content.
  Inputs: D1.4, D4.1, D7.1, D7.1′, D7.1″, D13.1, D13.1′, Mathlib
  `MeasureTheory.Measure.IsHaarMeasure`. Source: Harish-Chandra 1966, §1, p. 3 (one
  positive system and the sign `ε`), and §41, Theorem 16, p. 96, and its proof,
  pp. 96–100; Knapp 1986, Theorem 12.7 (a)–(b), p. 436, Chapter IX, p. 310 (`W_K` and
  the Weyl group of the roots), and §VIII.5, pp. 218–221 (the Harish-Chandra
  homomorphism).
- S2.8 `TemperedLpXiStatement` (scope *inner type*): for irreducible admissible unitary
  `π`, `IsTempered` (all `L^{2+ε}`) iff `IsTemperedXi`. Inputs: D7.1, S2.3. Source:
  Knapp 1986, §VII.11, p. 198, property (1), and Theorem 8.53, §VIII.14, pp. 258–266.
- S6.5 `CompactCentreTemperedStatement` (scope *inner type*): the restriction of S1.5
  preserves `IsTempered` and `IsDiscreteSeries` in both directions. *Proof.* All
  conditions of D7.1 concern `⁰G`: unitarity on `⁰G`, the `K`-finite vectors
  (`K ⊆ ⁰G`), and the coefficients as functions on `⁰G`. The restriction of S1.5 does
  not change the representation of `⁰G`. Inputs: S1.5, D7.1. *Relation to the classical
  definition.* Borel–Wallach 2000, 0.2.8, p. 4, define the discrete series of `G` as
  the irreducible representations, unitary on all of `G`, whose coefficients have
  absolute values square integrable on `G/C(G)`, `C(G)` the centre of `G`. For `π`
  irreducible and unitary on all of `G` this agrees with `IsDiscreteSeries` (D7.1);
  irreducibility is part of the classical definition and is not implied by D7.1, which
  holds for instance for the sum of two trivial characters of `U(1)`. In this section and
  below, *a discrete series of `G` modulo `A_G`* means an irreducible Hilbert
  representation of `G` satisfying `IsDiscreteSeries` (D7.1) on which `A_G` acts by a
  continuous scalar character `A_G → ℂˣ`. By S1.4 (i), `G = ⁰G × A_G`. Every closed
  `⁰G`-invariant subspace is then `G`-invariant, so the restriction to `⁰G` is
  irreducible. Conversely, an irreducible discrete series on `⁰G` extends to one on `G`
  by letting `A_G` act by the trivial character. We have `A_G ⊆ C(G)`,
  so `C(G) = (C(G) ∩ ⁰G) × A_G` and `G/C(G) = ⁰G/(C(G) ∩ ⁰G)`. Here `C(G) ∩ ⁰G` is the
  centre of `⁰G`, which is compact by S1.4 (ii). The central character is unitary, so
  the absolute values of the coefficients are functions on `G/C(G)`. Square
  integrability on `G/C(G)` is therefore square integrability on `⁰G` of the same
  coefficients, integrating over the compact group `C(G) ∩ ⁰G` with compatible Haar
  measures. D7.1 asks this only for the coefficients of `K`-finite vectors, while the
  classical definition asks it for all coefficients. For irreducible unitary `π` the two
  agree: one non-zero square-integrable coefficient makes every coefficient square
  integrable (Wallach 1988, 1.3.2, Lemma, p. 23, and its analogue modulo the centre
  with central character, 1.8.2, p. 39), and non-zero `K`-finite vectors exist because
  they are dense. Without unitarity
  on `G`, the character of `A_G` may have modulus `≠ 1`, in which case taking
  absolute values retains dependence on the split coordinate. The D7.1 integrability
  condition still uses `⁰G` (§6 item 3). Source: Borel–Wallach 2000, 0.2.8,
  p. 4 (the classical definition modulo the full centre); Kottwitz 1992, (4.1),
  p. 660.
- S6.1 `DiscreteSeriesExistenceStatement` (scope *inner type*): `G` has discrete series
  modulo `A_G` (irreducible, with `IsDiscreteSeries` and a continuous scalar
  `A_G`-character, S6.5) iff `⁰G` has a compact Cartan subgroup. Every such discrete
  series has an infinitesimal character (S2.4). The restriction to `⁰G` is unitary
  and irreducible by D7.1 and S6.5. Harish-Chandra's admissibility and infinitesimal
  irreducibility theorems apply on `⁰G` (Wallach 1988, Theorems 3.4.10–11, pp. 85–86).
  The scalar differential of the `A_G`-character extends the infinitesimal
  character to `𝔤`. For finitely many components the criterion passes from `(⁰G)⁰`.
  The restriction of an irreducible unitary representation of `⁰G` to `(⁰G)⁰` is a
  finite sum of irreducibles, all conjugate under `K` (Borel–Wallach 2000, II.5.5,
  p. 42), and their coefficients inherit the integrability condition. Conversely, a
  discrete series of `(⁰G)⁰` occurs in the restriction of an irreducible summand of
  its finite-index induction to `⁰G`. The summand extends to `G` by the trivial
  `A_G`-character. Inputs: D7.1, S1.4, D1.8, S2.4. Source: Borel–Wallach 2000,
  II.5.1, p. 40 (Harish-Chandra's criterion), II.5.4–5.5, pp. 41–42.
- S6.1′ `DiscreteSeriesParametrizationStatement` (scope *inner type*, with the
  additional hypothesis that `⁰G` is connected): the discrete series of `⁰G`
  correspond bijectively to the `W_K`-orbits of regular Harish-Chandra parameters, and
  the discrete series with parameter `λ` has the infinitesimal character of parameter
  `λ`. The parameters are the regular elements of the *shifted* lattice
  `ρ + dX^*(T) ⊆ i𝔱^*`, `T` a compact Cartan subgroup (connected, a maximal torus of
  `K⁰`), `X^*(T)` its character group and `ρ` half the sum of the roots of a positive
  system. Equivalently, `λ` is regular and `λ − ρ` is the differential of a character of
  `T` for the positive system making `λ` dominant. The set does not depend on the
  positive system, since `ρ − wρ` is a sum of roots and the roots lie in `dX^*(T)`. The
  unshifted lattice `dX^*(T)` is wrong: for the compact group `U(2)` the trivial
  representation is a discrete series with parameter `ρ = (1/2, −1/2)` up to Weyl
  conjugacy, which does not lie in `dX^*(T) = ℤ²`, and its infinitesimal character is
  that of `ρ`. In general the discrete series with parameter `λ` of a compact group is
  the irreducible representation of highest weight `λ − ρ` (Borel–Wallach 2000, II.5.1,
  p. 40: the infinitesimal character `χ_λ` is that of the finite-dimensional
  representation of highest weight `λ − ρ`). *Objects.* `T` is the compact Cartan
  subgroup `B` of D7.1′ for `⁰G` (through D1.8; a compact Cartan subalgebra `𝔱 ⊆ 𝔨` of
  `⁰𝔤`, and `T` its centralizer in the connected `⁰G`). By D7.1′ it is also the Cartan
  subgroup of D14.1 of the elliptic Cartan subalgebra `𝔱 ⊕ 𝔞_G` of `𝔤`. The parameters are those of
  `IsHarishChandraParameter` and `IsRegularParameter` (D7.1″). The discrete series with
  parameter `λ` is `IsDiscreteSeriesOfParameter`, Harish-Chandra's character on the
  regular elements of `T`, for a Haar measure of `⁰G`. The infinitesimal character of parameter `λ` is
  `IsInfinitesimalCharacterOfParameter` (D7.1‴) for `⁰G` (`zeroReductive`, D1.8), with
  `ν = 0` and the positive system making `λ` dominant. D7.1‴ records what this choice
  leaves to the statement. *Clauses.* For `⁰G` connected, the statement asserts:
  (i) every discrete series of `⁰G` is a discrete series of some regular parameter `λ`;
  two regular parameters of one discrete series are `IsWeylConjugate` (D7.1″, the action
  of `N_{⁰G}(T)` on `𝔱` by `Ad`, `W(T : ⁰G) = W_K`); every regular parameter has a
  discrete series; and two discrete series of the same parameter are equivalent. The
  equivalence is bounded equivalence: a continuous linear isomorphism of the Hilbert
  spaces intertwining the actions, which `IsDiscreteSeriesOfParameter` respects (D7.1‴).
  Equivalently, the classes correspond bijectively to `RegularParameterOrbit` (D7.1″).
  (ii) A discrete series of parameter `λ` has the infinitesimal character of parameter
  `λ`. (iii) The centre `Z` of `⁰G` lies in `T` and acts in a discrete series of
  parameter `λ` by `ξ_{λ−ρ}`, the character of `T` with differential `λ − ρ` (unique,
  as `T` is connected). For (iii): `Ad(z) = 1` for `z ∈ Z`, so `z` lies in `T`, the
  centralizer of `𝔱` in the connected `⁰G` (D7.1′), `ξ_α(z) = 1` for every root, and
  `ξ_{wλ−ρ}(z) = ξ_{λ−ρ}(z)` for `w ∈ W(T : ⁰G)`. By Schur's lemma `z` acts by a scalar
  `ω(z)`, so `Θ(zb) = ω(z)Θ(b)` almost everywhere, hence on the regular set by
  continuity (as in D7.1‴). The formula of D7.1‴ is not identically `0` on the regular
  elements of `T` (the characters `ξ_{wλ−ρ}` are distinct for regular `λ`), and
  comparing gives `ω = ξ_{λ−ρ}` on `Z`. The clause saves the consumers this argument. Inputs: S6.1,
  S1.4, D1.8, D7.1′–D7.1‴.
  Source: Harish-Chandra 1966, §1, pp. 3–4, and Theorem 16, p. 96 (connected semisimple
  groups); Borel–Wallach 2000, II.5.1, p. 40 (the same parametrization, computed on the
  real form of the simply connected complex group, where `ρ` is integral), and the proof
  of II.5.4, p. 41 (a connected group with compact centre is `M'S`, `M'` semisimple and
  `S` a central torus, and a discrete series is a character of `S` times a discrete
  series of `M'`). The hypothesis cannot be dropped: for the group `S₃` of
  permutation matrices (§4, S10.2; of inner type, `𝔤 = 0`), all three irreducible
  representations are discrete series, while `𝔱 = 0` gives one parameter. A
  parametrization of the broader class would need, besides a parameter of `(⁰G)⁰`, the
  `K`-orbit of the summands of the restriction to `(⁰G)⁰` together with an irreducible
  *projective* representation of the stabilizer of a summand in `K/K⁰` on its
  multiplicity space, whose multiplier is fixed by the chosen intertwiners between the
  summand and its conjugates (the component data). It need not be an ordinary
  representation. For the compact group `H = U(1)Q₈ ⊂ U(2)` (scalar `U(1)`, `Q₈` the unit
  quaternions in `SU(2)`; of inner type, `⁰H = K = H`), `H⁰` is the scalar circle and
  `K/K⁰` is the Klein four group. The defining representation restricts to two copies of
  the weight-one character of `H⁰`, which the whole quotient fixes, and the quaternion
  generators anticommute on that multiplicity space, so no rescaling makes their actions
  commute. For `G` modulo `A_G` the `A_G`-character is needed too (the split-character
  data, S1.5). The Harris existence criterion uses S6.1, and the distinguished-place
  lowest `K`-type and packet count use the connected parametrization of S6.1′; the
  packet count `HarrisDiscreteSeriesPacketCountStatement` uses it for the instance
  `U(n-1,1)` through B12.9 (§5.13).
- S6.6 `DiscreteSeriesLowestKTypeStatement` (scope *inner type*, with the additional
  hypothesis that `⁰G` is connected, as in S6.1′). Let `π` be a discrete series of `⁰G`
  (irreducible, with `IsDiscreteSeries`, S6.5) with Harish-Chandra parameter `λ`
  (S6.1′), `T` the compact Cartan subgroup of S6.1′ (a maximal torus of the connected
  group `K`), `Φ` the roots of `(𝔤_ℂ, 𝔱_ℂ)`, `Φ⁺ = {α ∈ Φ : ⟨λ, α⟩ > 0}` the positive
  system of `λ`, `Φ_k⁺` its compact roots, `ρ` and `ρ_k` the half sums of `Φ⁺` and
  `Φ_k⁺`, and `ρ_n = ρ − ρ_k`. Then (a) the irreducible representation of `K` of
  `Φ_k⁺`-highest weight `λ + ρ − 2ρ_k` occurs in `π|_K` with multiplicity one, and (b)
  every irreducible representation of `K` occurring in `π|_K` has highest weight
  `λ + ρ − 2ρ_k + Q` with `Q` a sum of elements of `Φ⁺`. The multiplicity of the
  `K`-type of highest weight `μ` is the dimension of the space of vectors of the
  Harish-Chandra module annihilated by the root vectors of `Φ_k⁺` on which `𝔱_ℂ` acts by
  `μ`. If `π` has the infinitesimal character of an irreducible finite-dimensional `F`
  (the case of S10.2 (ii), with `F = ξ^∨`) and `ν` is the `Φ⁺`-highest weight of `F`,
  then `λ = ν + ρ`, and the lowest weight `ν + 2ρ_n` is the weight of
  `Λ^{q₀}𝔭_ℂ ⊗ F` that Borel–Wallach match against it in the proof of II.5.3 (b).
  *Reduction to the source.* For connected `⁰G` with compact centre, the proof of
  II.5.4, p. 41, writes `⁰G = M'S` with `M'` semisimple and `S` a central torus.
  The connected linear group `M'` has finite centre and a compact Cartan subgroup.
  As in II.5.1–5.2, take the finite central cover `G₀ → M'` from the real form
  of the simply connected complex group. On the compact Cartan of `G₀`, `ρ` is
  integral because it is the sum of the fundamental weights of the complex root
  system. Pullback along `G₀ × S → ⁰G` preserves irreducibility by surjectivity
  and square integrability because Haar measure pushes forward to a constant
  multiple of Haar measure under this finite cover. The pullback is `π₀ ⊗ χ_S`,
  where `χ_S` is the scalar character of `S` and `π₀` is an irreducible discrete
  series of `G₀`. Square integrability of `π₀` follows by integrating the squared
  coefficients over the compact factor `S`, on which `|χ_S| = 1`.
  Inputs: D4.1, D4.3, D7.1, S1.4, D1.8, S6.5, S6.1′. Borel–Wallach 2000, II.5.1–5.2,
  printed p. 40, state both clauses and credit Schmid 1975 and Wallach 1976. They also
  cite Hecht–Schmid's proof of Blattner's formula.
  *Proof in the literature.* Let `λ₀` be the restriction of `λ` to the
  semisimple compact Cartan on the cover. The finite central cover identifies
  the root systems and compact Weyl groups. In the discrete-series character
  formula on the regular compact Cartan, the numerator has exponents `wλ`
  for `w` in the compact Weyl group. Pullback and removal of the scalar
  character `χ_S` give the exponents `wλ₀` for `π₀`. Thus the Harish-Chandra
  parameter of `π₀` is `λ₀` up to the compact Weyl group, with the positive
  system `Φ⁺` determined by that representative. This identifies the
  parameter of the representation in Wallach 1976, Theorem 4.1, p. 98.

  The shifted lattice gives torus integrality of `λ₀ − ρ`. Since `ρ` is
  integral on `G₀`, `λ₀` satisfies Wallach's coroot integrality condition,
  and it is regular. Theorems 1.1 and 4.5, pp. 82 and 100, identify the
  compact-finite module of `π₀` with the Enright–Varadarajan quotient
  `D_{Φ⁺, λ₀ + ρ_n − ρ_k}` for every such parameter.
  Its indexing weight `λ₀ + ρ_n − ρ_k = (λ₀ − ρ) + 2ρ_n` is torus
  integral, since `2ρ_n` is a sum of roots. It is compact dominant because
  `λ₀` and `ρ` each pair to at least one on the compact simple coroots,
  and `ρ_k` pairs to one. The quotient inherits the compact multiplicity
  properties (2)–(3) of the introduction, p. 81. Its indexing compact type
  occurs once, and each occurring highest weight is the indexing weight
  plus a sum of roots in `Φ⁺`. These are (a) and (b) on `G₀`, since
  `ρ_n − ρ_k = ρ − 2ρ_k`.

  Let `K₀` be the maximal compact of `G₀` over `K ∩ M'`. Tensor each occurring
  compact type of `π₀` with `χ_S`. These types descend along `K₀ × S → K`
  because the finite central kernel acts trivially on the pulled-back
  representation. Surjectivity identifies the intertwining spaces before and
  after descent, so the multiplicities agree. The differential of `χ_S`
  restores the central part of each highest weight and of `λ`. The roots
  vanish on `Lie(S)`, so the multiplicity-one and root-sum formulas give (a)
  and (b) for `⁰G`.
  The source is `wallach-1976-enright-varadarajan-modules` in the shared literature.
  [Wallach 1976](https://www.numdam.org/articles/10.24033/asens.1304/).

  *Proof using Blattner's formula.* Wallach 1988, Proposition 6.5.4, printed pp. 192–193, and
  §6.7.6, pp. 200–201, prove the lowest type's multiplicity and compute the other
  multiplicities for the constructed discrete series. In the notation of S6.6, a
  nonzero multiplicity at highest weight `γ` requires a nonzero summand in the
  Blattner formula. Thus `w(γ + ρ_k) = λ + ρ_n + Q_n` for some `w ∈ W_K` and sum
  `Q_n` of positive noncompact roots. Compact dominance and integrality of
  `γ + ρ_k` give `γ + ρ_k − w(γ + ρ_k)` as a sum of positive compact roots.
  Adding these sums gives (b). Wallach's completeness theorem (§§8.7.1–8.7.4,
  pp. 323–325) exhausts the irreducible square-integrable representations of `⁰G`,
  so this proves (a) and (b) for every regular Harish-Chandra parameter in S6.1′.
  The source is `wallach-1988-real-reductive-groups-i` in the shared literature.
  Specializations: `U`; `GU` through its multiplier-one group, as below.

  *Harris matrix specialization.* The Library's `HarrisPacketSummandCohomologyStatement` (module
  `Langlands.Shimura.PEL.HarrisPacketCohomologyReduction`) is the Harris summand
  calculation of S10.2 (i)–(ii) behind §5.3: the cohomology of a summand vanishes
  outside the middle degree and is one-dimensional in it. Its lowest `K`-type input is
  `HarrisDiscreteSeriesLowestKTypeStatement` —
  `Bridge.HarrisDiscreteSeriesLowestKTypeStatement`. Its hypotheses are those of
  `HarrisPacketSummandCohomologyStatement`: an irreducible coefficient `ξ`, a packet
  member `P` (`IsPacketMember`) and a subspace `S` of its `K_∞`-finite vectors, stable
  under `K_∞` and `𝔤` and irreducible as a `(𝔤, K_∞)`-module. Through
  `harrisPacketUnitaryPairInclusion` the compact Lie algebra is
  `harrisUnitaryCompactLie`, the block-diagonal part of `∏ 𝔤𝔩_n(ℂ)`, and the diagonal
  is `𝔱_ℂ`. The statement asserts an integral diagonal grading `c`, injective at every
  place (a regular element of the chamber of `λ`), such that for every `c`-highest
  weight vector of `ξ^∨` (`Langlands.Archimedean.Kostant.IsProductHighestWeightVectorFor`)
  of weight `ν`, with `2ρ_n(c)` the sum of the noncompact roots positive on `c`:
  (a) the vectors of `S` of weight `ν + 2ρ_n(c)` annihilated by the compact root vectors
  positive on `c` form a line; and (b) for every diagonal weight `μ`, every nonzero
  vector of `S` of weight `μ` annihilated by the compact root vectors positive on `c`
  has `μ − ν − 2ρ_n(c)` in `ℕΦ⁺(c)`, the monoid of sums of roots positive on `c`.

  The one-place proposition between S6.6 and the product statement is
  `Bridge.HarrisDistinguishedDiscreteSeriesLowestKTypeStatement` (module
  `Langlands.Representation.RealReductive.Bridge.HarrisDistinguishedDiscreteSeriesLowestKTypeStatement`)
  for the `(𝔤𝔩_n(ℂ), U(n − 1) × U(1))`-factor of `S` at the distinguished place. Take a
  continuous irreducible admissible unitary representation of `U(n − 1, 1)`
  (`HarrisMatrixRealRepresentation n Unit ()`) with square-integrable compact-finite
  matrix coefficients for a Haar measure (`IsHarrisMatrixDiscreteSeries`), and a nonzero
  finite-dimensional Lie module `F` of `𝔤𝔩_n(ℂ)` with the same scalar infinitesimal
  character as its Harish-Chandra module (`HasCommonInfinitesimalCharacter`). Its
  conclusion uses the diagonal weights and the matrix
  units `E_ab` of the product statement, with compact Lie algebra the diagonal
  blocks of sizes `n − 1` and `1`. There is an injective integral grading `c` such
  that, for the corresponding highest weight `ν` of `F`, the compact highest weight
  space of weight `ν + 2ρ_n(c)` has dimension one. Every compact highest weight
  differs from this weight by a sum of the roots `e_a − e_b` with `c a > c b`. In the
  bridge from S6.6, choose `c` with the strict order of the coordinates of the
  regular Harish-Chandra parameter `λ`. Then `λ = ν + ρ`, where `ρ` is half the sum
  of these positive roots. The bridge uses D4.1 and D4.3 for admissibility and the
  Harish-Chandra module, S6.1′ for `λ`, and the `U(p,q)` instance of §4
  for the diagonal Cartan and its compact root spaces. In the passage from
  the packet to the product representation, `memLp_harrisSummandAction`
  transfers square integrability along the open subgroup inclusion
  `harrisMultiplierOneInclusion` into the norm-one group, with its Haar
  measure pulled back to the multiplier-one group.

  The product reduction uses the realization `harrisSummandAction` on the Hilbert
  closure of `S`. It factors this representation of the multiplier-one group into
  the distinguished factor and irreducible finite-dimensional representations of
  the compact `U(n)` factors. The packet hypotheses give the local infinitesimal
  characters of the factors of `ξ^∨`. Square integrability descends to the
  distinguished factor by factoring a matrix coefficient and integrating over
  the compact factors. At a compact place the full Lie algebra is compact, so
  `ρ_n = 0`, and highest weight theory gives the highest weight `ν` corresponding
  to the infinitesimal character and a one-dimensional highest weight space.
  Tensoring the local highest weight spaces gives the product line, and the
  local root-sum formulas give the product root-sum formula place by place.

  The Library proves this chain as three implications and their composite, in
  modules under `Langlands.Representation.RealReductive.Bridge`. The module
  `HarrisMatrixUnitaryLowestKType` proves
  `harrisDistinguishedDiscreteSeriesLowestKType_of_general`: S6.6 and S6.1′ for
  `clozelNoncompactUnitary n` (the instance `U(n − 1, 1)`) imply the one-place
  statement. The module `HarrisMatrixLowestKTypeFromDistinguished` proves
  `harrisMatrixDiscreteSeriesLowestKType_of_distinguished`: the one-place statement
  implies the matrix statement `HarrisMatrixDiscreteSeriesLowestKTypeStatement n d`,
  with any finite type `I` of places and distinguished place `d`. The module
  `HarrisPacketLowestKTypeMatrixReduction` proves
  `harrisDiscreteSeriesLowestKType_of_matrix`: the matrix statement implies
  `HarrisDiscreteSeriesLowestKTypeStatement D C coeff`. The module
  `HarrisDiscreteSeriesLowestKTypeFromGeneral` composes the three in
  `harrisDiscreteSeriesLowestKType_of_general`: S6.6 and S6.1′ for
  `clozelNoncompactUnitary n` imply `HarrisDiscreteSeriesLowestKTypeStatement D C coeff`.
  In turn, `discreteSeriesLowestKTypeReduction` (module
  `Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeReductionProof`)
  derives S6.6 for `R` from S6.1′, `SemisimpleDiscreteSeriesLowestKTypeStatement`
  for every linear structure on the derived group of `⁰G`, and, when `R` is of inner
  type, `CompactCentreDerivedProductStatement` for `⁰G` with its structure
  `R.zeroReductive`. These modules do not prove S6.1′ or those two statements, so
  they prove the Harris statement from them, not unconditionally.
- S6.7 `DiscreteSeriesCoefficientDecayStatement` (scope *inner type*): let `π` be a
  discrete series of `G` modulo `A_G` with a continuous scalar `A_G`-character
  as in S6.5, and let `v, w` be `K`-finite vectors. For every `r ≥ 0`
  there is `c_r` with `|⟨π(g)v, w⟩| ≤ c_r Ξ(g) (1 + σ(g))^{-r}` for all `g ∈ ⁰G`. Here
  `Ξ` is the spherical function of D7.1 and `σ(k exp X) = |X|` for the Cartan
  decomposition `⁰G = K exp(𝔭 ∩ ⁰𝔤)` of S1.2 and a `K`-invariant norm on `𝔭`. In the
  Library's terms, the coefficient restricted to `⁰G` has finite seminorms
  `Langlands.HarishChandraSchwartz.nu Ξ σ r` for every `r` (`nu` already contains the
  factor `(1 + σ)^r`): it satisfies the order-zero estimates of `𝒞(⁰G)` (§3.5). Only
  these estimates are stated. The routes of S13.2 (a), S13.3 and S13.4 need the
  coefficient in the full space `𝒞(⁰G)`. That follows from S6.7 itself: a left or right
  derivative by `U(𝔤_ℂ)` of a `K`-finite coefficient `g ↦ ⟨π(g)v, w⟩` is again a
  `K`-finite coefficient of `π` (`π(X)` preserves the `K`-finite vectors), so S6.7
  bounds every derivative seminorm. Harish-Chandra 1966, Lemma 65, Corollary 1, p. 77,
  also gives it directly. *Proof.* For a connected semisimple Lie group, a `K`-finite and
  `𝔷`-finite function in `L²` lies in `𝒞(G)` (Harish-Chandra 1966, Lemma 65 and its
  Corollary 1, p. 77). A `K`-finite coefficient of a discrete series is such a
  function: it is `Z(𝔤_ℂ)`-finite because `π` has an infinitesimal character (S6.1),
  and it lies in `L²(⁰G)` by D7.1. The passage to `⁰G` is that of the introduction of
  this work package (on each coset `k(⁰G)⁰` the coefficient is a `K⁰`-finite
  coefficient of `π|_{(⁰G)⁰}`), followed by the compact centre `Z` of `(⁰G)⁰` (S1.4
  (ii)): a `K`-finite vector is a finite sum of vectors on which `Z⁰` acts by a
  character, so on `Z⁰ · (⁰G)⁰_{der}` the coefficient is a finite sum of a character of
  `Z⁰` times coefficients on the derived group, a connected linear semisimple group.
  Inputs: D7.1, S1.2, S1.4, S6.1, S6.5,
  `Langlands.HarishChandraSchwartz.nu`. Source: Harish-Chandra 1966, §33, Lemma 65 and
  its Corollary 1, p. 77 (for a connected semisimple `G`, §1, p. 2);
  Knapp 1986, §VII.11, p. 198 (`Ξ`).
- S6.3 `DiscreteSeriesTemperedStatement` (scope *inner type*): discrete series are
  tempered (generalizes `RealRepresentation.isTempered_of_isDiscreteSeries`). Inputs:
  D7.1. Source: Knapp 1986, §VII.11, p. 198 (`L²` coefficients are `L^{2+ε}` for the
  `K`-finite coefficients of an admissible representation, by property (1)).
- S6.4 `UnitaryInductionTemperedStatement` (scope *inner type*): unitary induction from
  tempered is tempered. Inputs: D6.2, D7.1, S5.2. Source: Knapp 1986, §VII.11, p. 198,
  property (2).
- S5.4 `TemperedInductionDecompositionStatement` (scope *connected real points*): for
  irreducible tempered `σ` and imaginary `ν`, `normalizedInduction P σ ν` is a finite
  orthogonal direct sum of irreducible tempered representations with the same central
  and infinitesimal characters. *Proof outline.* The Harish-Chandra module `X` of
  `normalizedInduction P σ ν` is admissible (S5.2), and `Z(𝔤_ℂ)` acts on it by one
  character (S5.5), so `X` has finite length by S2.4′. Admissibility alone would not
  give a finite sum (the regular representation of `U(1)`, S2.4′). The representation
  is unitary (S5.2), so the orthogonal complement of a closed invariant subspace is
  invariant. Closed invariant subspaces `W` correspond to submodules by `W ↦ W_K` and
  closure, the `K`-finite vectors being analytic (`Z(𝔤_ℂ)` acts by scalars). A closed
  invariant subspace is irreducible exactly when its Harish-Chandra module is. An
  induction on the length of `X` then gives a finite orthogonal sum of irreducible
  summands. Inputs: D6.2, D7.1, S5.2, S5.5, S6.4, S2.5, S2.4′. Source: Knapp 1986,
  §VII.11, p. 198, property (2) (temperedness of the summands); Wallach 1988, 3.4.9,
  p. 85 (`K`-finite vectors on which the Casimir operator acts finitely are analytic),
  the proof of 3.4.10, p. 85 (the closure of a `(𝔤, K)`-submodule of analytic vectors
  is `G`-invariant, by 1.6.6), and 3.4.12, p. 86 (an admissible Hilbert representation
  is irreducible exactly when it is infinitesimally irreducible); Clozel–Delorme 1990,
  §2.1, p. 198 (the decomposition of the induced representations of `𝐆(ℝ)`, after
  Knapp–Zuckerman 1982). Specializations: for `GL_n(ℝ)` and `GL_n(ℂ)` the sum has one
  term, but S5.4 does not show this. The single term is a GL-specific input: the
  Library's theorems `Langlands.Archimedean.realTemperedStandardIrreducible : RealTemperedStandardIrreducibleStatement`
  (module `Langlands.Representation.Archimedean.RealTemperedIrreducibleProof`) and
  `complexTemperedStandardIrreducible : ComplexTemperedStandardIrreducibleStatement`
  (module `Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof`). They state the
  irreducibility of the standard module of a list of blocks of equal real exponent, and
  S7.2 uses them.
- D7.2 `IsLimitOfDiscreteSeries`, `IsNondegenerateLimit`, `IsBasicData P δ ν`,
  `IsFineLimit`, `IsFineBasicData P δ ν`,
  `basicRepresentation P δ ν` — `IsLimitOfDiscreteSeries`, `IsNondegenerateLimit` and
  `IsFineLimit` in `LimitOfDiscreteSeries`, which does not need the zero Levi group; the
  predicates `IsBasicData` and `IsFineBasicData` in `BasicRepresentation`, which imports
  `LeviGroup` (D6.1′) for `M`; `basicRepresentation` in `InducedBasicRepresentation`, which
  imports `BasicRepresentation` and `InducedRepresentation` (D6.2) for
  `normalizedInduction`. Let
  `H` be a real reductive group
  with structure `R_H` (used for `H = M`, the zero Levi group of a cuspidal pair) whose
  identity component `H⁰` (`R_H.identityComponent`, D7.1′) has a compact Cartan
  subalgebra `𝔥 = 𝔟 ⊆ 𝔨`, with compact Cartan subgroup `B = exp 𝔟 ⊆ H⁰` (D7.1′). Then `H⁰` has no split centre, and
  the group that is translated is the connected group `H⁰`, Knapp's setting (a linear
  connected reductive group with `rank = rank K`); the limits of `H` are assembled from
  those of `H⁰` below. A *limit of discrete series* of `H⁰` is
  `π(λ, Δ⁺) = ψ_{λ+μ}^{λ}(π_{λ+μ})` (Knapp writes `ψ_λ^{λ+μ}`), Zuckerman's tensoring
  functor (D4.3′) applied to the discrete series with regular parameter `λ + μ` (D7.1‴).
  Here `λ` is a possibly singular Harish-Chandra parameter (D7.1″, the set
  `ρ + dX^*(B)` of S6.1′), `Δ⁺` is a positive system making `λ` dominant, and
  `μ ∈ dX^*(B)` is `Δ⁺`-dominant with `λ + μ` regular. As in Knapp, `π(λ, Δ⁺)` is
  defined up to infinitesimal equivalence, and the choice of `μ` does not matter
  ((12.59), p. 460). *Lean form.* For a Hilbert representation `δ` of `H⁰`,
  `IsLimitOfDiscreteSeries 𝔥 λ Δ⁺ δ` (for `R_H.identityComponent`) says that there are such a
  `μ`, a discrete series `π` of parameter `λ + μ` (`IsDiscreteSeriesOfParameter` for a
  Haar measure, D7.1‴), a finite-dimensional irreducible Hilbert representation `F` of
  `H⁰` with lowest weight `−μ` for `Δ⁺`, and the `χ` with
  `IsInfinitesimalCharacterOfParameter 𝔥 ((· ∘ₗ compactPartInclusion 𝔥) '' Δ⁺)
  (λ ∘ₗ compactPartInclusion 𝔥) 0 χ` (D7.1‴: `λ` and `Δ⁺` restricted to `𝔥 ⊓ 𝔨 = 𝔥`,
  with this `Δ⁺`, the given positive system making `λ` dominant, also for singular `λ`;
  `ν = 0`, the only form, as `H⁰` has no split centre), such that the Harish-Chandra modules of `δ`, `π` and `F`
  satisfy `IsTensoringImage` (D4.3′): `HC(δ) ≅ p_λ(HC(π) ⊗ HC(F))`. For each
  representation `τ` among `δ`, `π` and `F`, the space of `HC(τ)` is
  `harishChandraSpace R τ.toFrechet` for `R = R_H.identityComponent`. Its actions `ρ`
  and `dτ` satisfy `IsHarishChandraModuleOf R τ.toFrechet ρ dτ` (D4.3), so `K` acts
  by restriction of `τ` and `𝔤_ℂ` by differentiation on its smooth `K`-finite vectors.
  Lowest weight `−μ` means a non-zero vector of `HC(F)`
  on which `X ∈ 𝔟` acts by `−μ(X)` and the root spaces of `−α`, `α ∈ Δ⁺`, act by `0`.
  Knapp's `F_{−μ}` is this representation (p. 378). The data are *nondegenerate* when
  `⟨λ, α⟩ ≠ 0` for every `Δ⁺`-simple compact root `α`. Then `HC(δ)` is non-zero and
  irreducible (Theorem 12.26 (a), (b)), and the infinitesimal-equivalence class of `δ`
  contains an irreducible tempered unitary representation of `H⁰` (Corollary 12.27,
  p. 461, from Theorems 12.26 and 8.53). `δ` itself need not be unitary in its given
  norm: for a compact connected `H⁰`, `μ = 0` and `F` trivial, an irreducible
  representation with an equivalent but non-invariant inner product has the
  Harish-Chandra module of the unitary discrete series of its parameter and fails the
  unitarity of D7.1. So `IsLimitOfDiscreteSeries` constrains only the infinitesimal
  class, and `IsBasicData` below requires the given norm to be unitary. This test is
  weaker than Knapp–Zuckerman's nondegenerate data (`IsFineLimit` below), and S6.2 (a)
  shows that it does not make the data of a tempered representation unique. For regular
  `λ`, `δ` is infinitesimally equivalent to the discrete series of parameter `λ` (Knapp,
  p. 460). A representation `δ` of `H` is a nondegenerate limit of discrete series
  (`IsNondegenerateLimit`) if it is irreducible and its restriction to `H⁰` is a finite
  sum of nondegenerate limits of discrete series of `H⁰`: its space is the internal
  direct sum of finitely many closed `H⁰`-invariant subspaces, each of which, as a
  representation of `H⁰`, satisfies `IsLimitOfDiscreteSeries` (for
  `R_H.identityComponent`) with nondegenerate data
  (Borel–Wallach 2000, II.5.5, for the finite sum).
  `IsBasicData P δ ν` holds when `P` is cuspidal (D6.1′), `ν ∈ 𝔞_ℂ^*` is arbitrary,
  and `δ` is one of the following:
  - an *irreducible* discrete series representation of `M`: a Hilbert representation
    of `M` (D4.1) that is irreducible (`IsIrreducible`, D4.1), admissible for `K ∩ M`
    (`IsAdmissibleLC`, D4.1) and satisfies `IsDiscreteSeries` (D7.1) for a Haar measure
    of `M` (two Haar measures are proportional, so the choice does not matter). Since `M` has
    compact centre, `⁰M = M`, so this is the classical discrete series of `M` (S6.5).
    In Lean this branch is `RealReductiveGroup.IsIrreducibleDiscreteSeries` for
    `P.zeroLevi`, which asks for `IsDiscreteSeries` for a Haar measure of
    `⁰M = P.zeroLevi.zeroGroup`;
  - a nondegenerate limit of discrete series of `M`, which is irreducible by
    definition, and which is moreover *unitary on all of `M`* in its given Hilbert
    norm (`IsUnitary`, D4.1).

  In both branches `δ` is therefore an irreducible representation of `M` that is
  unitary in its given norm. In the first branch this is part of `IsDiscreteSeries`,
  which asks for unitarity on `⁰M = M`. Unitarity of the given norm is required in the
  second branch. The definition of a nondegenerate limit constrains only `δ|_{M⁰}`,
  and an irreducible representation of `M` whose restriction to `M⁰` is isometric to a
  sum of unitary limits need not be unitary for `M`. For example, take
  `M = SL₂(ℝ) × {g ∈ GL₂(ℝ) : (det g)² = 1}` and
  `δ = D₁⁺ ⊗ Ind(D₂⁺)` (Knapp 1986, §II.5, p. 36, for `D₁⁺` and `D₂^±`), where the
  induction is across the index-two inclusion of `SL₂(ℝ)`. Its restriction to `M⁰` is
  the orthogonal sum of `D₁⁺ ⊗ D₂⁺` and `D₁⁺ ⊗ D₂⁻`, which `(1, diag(1, −1))`
  exchanges. Doubling the squared norm on the first summand gives an equivalent norm
  in which `δ` is still continuous and irreducible, and its restriction to `M⁰` is
  still an orthogonal sum of unitary nondegenerate limits. But `(1, diag(1, −1))` no
  longer preserves the norm. This `δ` also passes the fineness test below: the singular
  root lies in the first factor, and its reflection is not in the real Weyl group of
  `SO(2)` in `SL₂(ℝ)`. The source family of Clozel–Delorme 1990, p. 194, consists of
  irreducible unitary representations of `M`. S5.2 and S9.1 use the unitarity of the
  given inducing action, and in S9.1 `π_0` is unitary because of it. So every datum of
  `IsBasicData`, and hence of `IsFineBasicData`, carries a unitary realization of `δ`
  on all of `M`. No change of norm is left to the consumers.

  Irreducibility is required, because D7.1 alone admits reducible Hilbert
  representations. For `G = U(1)`, with `P = G`, `A = {1}` and `M = G`, the left
  regular representation on `L²(U(1))` is admissible and satisfies D7.1, since its
  coefficients are bounded and the Haar measure is finite. It is an infinite sum of
  distinct characters, so it would contradict the finite decomposition of S8.3. The
  doubled trivial character would contradict S10.4: its trace is `2` where S10.4 needs
  `0`. With irreducibility, these data are those of the family of Clozel–Delorme
  1990, p. 194, which uses irreducible unitary representations of `M`. For such data
  `basicRepresentation P δ ν = normalizedInduction P δ ν`, also written `π_{δ,ν}`. The
  Lean definition `basicRepresentation` is this induced representation for every Hilbert
  representation `δ` of `M` and every `ν`, without the hypothesis `IsBasicData`, which
  consumers state separately; `basicRepresentation_eq` records the equality, which holds
  by definition. *Fine data.* A nondegenerate limit `δ` of `H` is *fine*
  (`IsFineLimit δ`) when, for one constituent `π(λ, Δ⁺)` of `δ|_{H⁰}`, every root `α` of
  `𝔟` (D7.1″) with `⟨λ, α⟩ = 0` has its reflection `s_α` outside
  `W(B : H) = N_H(B)/Z_H(B)` (`ambientWeylGroup`, D7.1″): `IsRealizedReflection R_H 𝔥 α`
  fails, the reflection being tested in the full group `H`, not only in `H⁰`. The
  constituents are `H`-conjugate, so the choice does not matter. A compact root `α` has
  `s_α ∈ W(B : H⁰) ⊆ W(B : H)` (D7.1″), so a fine limit passes the test above, and every
  discrete series is fine (no root is orthogonal to a regular `λ`).
  `IsFineBasicData P δ ν` is `IsBasicData P δ ν` with `δ` fine; in Lean, `δ` is an
  irreducible discrete series of `M` (`IsIrreducibleDiscreteSeries`) or a fine limit
  (`IsFineLimit`), so discrete series enter directly. The fine data at the
  parabolic subgroups `P_i` containing a fixed minimal one are the family `(M_i)^_L` of
  Clozel–Delorme 1990, p. 194, over which their Theorem 1, p. 195, quantifies. Every
  parabolic subgroup is `K`-conjugate to such a `P_i` (`G = K P₀`), and the trace of
  `π_{δ,ν}` depends only on the Levi data (Clozel–Delorme 1990, p. 194). S6.2′ passes
  from `IsBasicData` to `IsFineBasicData`. Inputs: D4.1, D4.3, D4.3′, D6.1′, D6.2, D7.1,
  D7.1′–D7.1‴ (for `H⁰`, the discrete series of parameter `λ + μ`). A definition
  does not take a statement as input; S6.1′ is not one, since the discrete series of
  parameter `λ + μ` is the predicate of D7.1‴. Source: Knapp 1986, §XII.7, p. 460,
  with Theorem 12.26 there (limits of discrete series, for linear connected groups with
  simply connected complexification, whose integral forms are these parameters),
  Corollary 12.27, p. 461 (the unitary tempered realization), Chapter IX, p. 310
  (`W(B : H⁰) = W_K`), and the tensoring functor of §X.9; Clozel–Delorme 1990, introduction, p. 194 (basic
  representations, and the family `(M_i)^_L` of irreducible unitary nondegenerate limits
  "cf. [17], §12"); Knapp–Zuckerman 1982, Part II, §12, p. 473 (nondegenerate data: for
  each root `α` of `(𝔪_ℂ, 𝔟_ℂ)` with `⟨λ, α⟩ = 0`, `p_α ∉ W(B : M)`), with Part I, §1,
  p. 394 (the groups `M`, `W(B : G) = N_G(B)/Z_G(B)`); Shelstad 1983, §3.6, (3.6.2)–(3.6.3)
  and Lemma 3.6.4, p. 3.12, and p. 3.13 (for `G = 𝐆(ℝ)`, in terms of the `L`-group:
  under (3.6.3) the reflection in a noncompact root of `R_μ^∨` is not realized in
  `G(ℝ)`).
- S6.2 `TemperedEmbeddingStatement` (scope *connected real points*). (a) *Globally
  unitary form; existence only.* Let `π` be an irreducible tempered representation that
  is unitary on all of `G`, not only on `⁰G`. Then there are a cuspidal parabolic
  subgroup `P` with Levi group `MA`, a discrete series or *fine* nondegenerate limit of
  discrete series `δ` of `M` (`IsFineBasicData`, D7.2) and an *imaginary* `ν ∈ i𝔞^*`
  with `π ≅ normalizedInduction P δ ν`. Fine data are in particular data of
  `IsBasicData`. No uniqueness of the data is stated: for the data of `IsBasicData` it
  fails, and the programme does not use it for fine data. For `GL₂(ℝ)`, the odd principal series
  `π = Ind_B^G(sgn ⊗ 1)` at exponent zero is irreducible and unitary (Badulescu–Renard
  2010, §9.2, Remark 9.3 and (9.4), p. 1133; it is the weight-zero block of S5.6 (c)).
  So `B`, with its diagonal Levi group of dimension 2, gives one presentation. The
  positive scalars act trivially on `π`, so `δ = π|_{⁰G}`, `⁰G = {|det| = 1}`, is
  irreducible (S1.4). Its restriction to `SL₂(ℝ)` is the odd principal series of
  `SL₂(ℝ)` at zero, because `SL₂(ℝ)B = GL₂(ℝ)`, and that series is `D₁⁺ ⊕ D₁⁻`
  (Knapp 1986, Proposition 2.7, p. 36). These are the two limits of discrete series with
  `λ = 0`. They pass the test of D7.2, since the compact Cartan subgroup `SO(2)` of
  `SL₂(ℝ)` has one noncompact root and no compact root. So `δ` is a nondegenerate limit
  of `M = ⁰G` in the sense of `IsBasicData`, `P = G` is cuspidal (D6.1′), and
  `π = normalizedInduction G δ 0` is a second presentation. Its Levi group `G` has
  dimension 4, so no element of `K` conjugates it to the first. It is not fine:
  `diag(1, −1) ∈ ⁰G` normalizes `SO(2)` and acts on it by `s_α` for the root `α`
  orthogonal to `λ = 0`, so only the presentation from `B` is fine. The uniqueness in
  Clozel–Delorme 1990, §2.1, p. 198, is for data "de même nature", the fine data of
  their p. 194, after their references: Knapp–Zuckerman 1982, Part II, Theorem 14.2,
  p. 483, for connected linear semisimple groups (Part I, p. 389), and, for
  `G = 𝐆(ℝ)`, Shelstad 1983, §3.6, pp. 3.12–3.13 (for data minimal under (3.6.2)–(3.6.3)
  the non-zero characters are irreducible and the data are unique up to
  `G(ℝ)`-conjugacy, taken for granted there until §3.7); at the end of §3.7, p. 3.22,
  Shelstad refers the "essential uniqueness" of the data to Knapp–Zuckerman or to
  parallel arguments with parameters in the `L`-group, without giving them. No
  item of the programme uses a uniqueness statement. §2.8, S6.2′, S8.0 (c), S8.1 and the
  consumers of §5 use only the existence in (a). The uniqueness theorem for fine data is
  outside this design.
  (b) *Slice-tempered form.* D7.1
  asks for unitarity only on `⁰G`, and (a) fails for that class without a correction:
  for `GL₁(ℝ)`, `π(x) = |x|` is trivial on `⁰G = {±1}`, hence tempered in the sense of
  D7.1, but the only parabolic is `G` and every basic representation at an imaginary
  exponent is unitary on `G`. Let `π` be irreducible and tempered in the sense of D7.1,
  with central character `ω` on `A_G` (S2.4). Then `χ₊ = |ω|`, extended to `G` through
  `G = ⁰G × A_G` trivially on `⁰G` (S1.4), is a positive character of `G`, and
  `π ⊗ χ₊⁻¹` is unitary on `G`: on `⁰G` it is `π`, and `A_G` acts by the unitary
  character `ω/|ω|` (S1.5). Applying (a) to `π ⊗ χ₊⁻¹` gives
  `π ≅ normalizedInduction P δ ν` with `ν = iy + λ`, where `λ` is the real exponent
  of `χ₊` on `A_G ⊆ A` extended by zero on `𝔞 ∩ 𝔞_G^⊥`. The perpendicular is taken
  for `traceForm`, given by the trace of left multiplication by `XY` on `𝔸`.
  Thus `Re ν(H) = log ‖ω(exp H)‖` for `H ∈ 𝔞_G`, and `Re ν` vanishes on
  `𝔞 ∩ 𝔞_G^⊥`.
  Inputs: D6.2, D7.1, D7.2, S1.4, S1.5, S2.4, S6.1, S5.4.
  Source: Clozel–Delorme 1990, §2.1, pp. 198–199 (for an irreducible *unitary* tempered
  representation of `𝐆(ℝ)` there are a cuspidal `P = MAN`, a nondegenerate limit of
  discrete series `δ ∈ M^_L`, fine in the sense of their p. 194, and `ν ∈ i𝔞^*` with
  `π ≅ π_{δ,ν}`; they cite their reference [17], Knapp–Zuckerman 1982, and, for
  non-connected groups, their reference [34], Shelstad 1983, §§3.6–3.7; their uniqueness
  assertion for data of the same kind is the one discussed in (a) and is not used);
  Knapp–Zuckerman 1982, Part II, Theorem 14.2, p. 483 (every irreducible tempered
  character is basic and can be written with nondegenerate data), for connected linear
  semisimple groups; Shelstad 1983, §3.6, pp. 3.12–3.13, for `G = 𝐆(ℝ)` (the
  presentation of `L`-packets with nondegenerate data); Clozel–Delorme 1990, introduction, p. 194, and Theorem 1 (b)(iii), p. 195
  (the basic representations depend on the Levi data); Knapp 1986, Theorem 8.53,
  §VIII.14, for connected groups. (b) is the factorization of S1.5 and needs no further
  source.
- S6.2′ `FineBasicTransportStatement` (scope *connected real points*): for every
  `IsBasicData P δ ν` (so `δ` is irreducible, D7.2), at an arbitrary complex
  `ν ∈ 𝔞_ℂ^*`, there are `IsFineBasicData P' δ' ν'` with `π_{δ,ν} ≅ π_{δ',ν'}`; here `A' ⊇ A`, and `ν'`
  restricts to `ν` on `𝔞` and is imaginary on `𝔞' ∩ 𝔪`. Hence the traces agree:
  `tr π_{δ,ν}(f) = tr π_{δ',ν'}(f)` for `f ∈ C_c^∞(G)`, and after `K`-conjugation `P'`
  contains the fixed minimal parabolic subgroup (D7.2). Route, as in S8.0 (c): the Levi
  group `L = MA` has connected real points and `L = M × A` (S1.4 for `L`, `M = ⁰L`,
  `A = A_L`). `δ ⊗ 1`, `δ` extended across `A` by the trivial character, is irreducible
  (as `δ` is, by D7.2) and tempered, and it is unitary on `L` in its given norm,
  because `δ` is unitary on `M` (D7.2) and `A` acts trivially. By S6.2 (a) for `L`,
  `δ ⊗ 1 ≅ Ind_{P'_L}^L(δ' ⊗ e^{iy'} ⊗ 1)` with fine data of `L`; `iy'` vanishes on
  `𝔞 = 𝔞_L`, because `A` acts trivially. Twisting by the character `e^ν` of `L`, which
  is trivial on `M`, and induction in stages (S5.2) through `P' = M'A'(N'_L N)` give
  `π_{δ,ν} ≅ π_{δ', ν'}` with `ν' = iy' + ν`. `M'` is the zero Levi group of
  `Z_L(A') = Z_G(A')`, so the fineness of `δ'` is the same in `L` and in `G`. For
  `GL₂(ℝ)` it turns the presentation from `P = G` in S6.2 (a) into the one from `B`.
  Inputs: D6.1′, D6.2, D7.1, D7.2, S1.4, S5.2, S6.2. Source: S6.2 (a) for `L` and
  induction in stages, as in S8.0 (c); Clozel–Delorme 1990, p. 194 (the trace depends
  only on the Levi data).

### WP7A. Constructing and recognizing the discrete series

This package goes inside WP7, before S6.1, S6.1′ and S6.6. Take the definitions
of WP13 and the regularity part S13.1 first. In particular S13.1′ and the
occurrence and separation arguments of WP14 cannot be inputs. The letters
A1–A10 below denote proposed statements in the modules of their own names.
All are for the linear class of §1. A route or a proposed item here records a
proof obligation, with no assertion that the indicated proof has been formalized.

#### Choice of proof

Use Wallach's fundamental series for construction, including its **whole**
compact multiplicity formula. That extra calculation pays twice. It gives the
lowest type directly, and on the regular compact Cartan it gives the trace by
restriction to `K`. To exhaust the discrete series use Wallach's cusp form
argument. The derivative at one sees only regular Fourier modes. A coefficient
with nonzero value at one must see some such mode, and the constructed member
for that mode must be equivalent to the original representation by Schur
orthogonality. This also proves necessity of a compact Cartan, independently
of the construction. Use the parameter `ρ` for sufficiency.

Here is the comparison behind the choice. Library names refer to the inventory
at `33b876f0bf0da97fff8b44240c7721daaad6aa9d`. A gap in this comparison means
that the indicated theorem was not found there in the required generality.

* Harish-Chandra I (1965), Theorem 3, p. 289, constructs the unique invariant
  eigendistribution with prescribed infinitesimal character, bounded
  `|D|^{1/2} Θ` and the compact alternant. II (1966), pp. 90, 96, 99–100,
  Theorems 13 and 16, uses square-integrable projections, expansion in these
  distributions, the count at fixed infinitesimal character and positivity of
  formal degrees. These are gaps, including the passage from bounded
  eigendistributions to characters. In particular `globalCharacter` proves a
  trace-distribution theorem for representations. The converse construction
  and the formal-degree calculation do not follow from it. This route would
  still need a separate lowest-type theorem.
* Knapp (1986), Theorem 9.20 and proof, pp. 310–311, gives precisely the two
  compact-type conclusions along with the infinitesimal character. It uses
  duality and descent. Theorem 12.7 and Lemma 12.8, pp. 436–438, use the
  bounded-numerator and uniqueness theorems for eigendistributions and the
  comparison of global and compact characters. The duality construction,
  the global uniqueness theorem and this restriction theorem are gaps. Retain
  the descent argument and the restriction theorem. Only an elliptic trace
  comparison is needed with the full multiplicities in hand.
* Flensted-Jensen (1980), Theorem 1.1 and introduction, pp. 253–255, treats
  positive equal ranks for symmetric spaces and explains the group case
  `(G × G)/diag G`. The duality isomorphism, eigenfunction integrals and
  square-integrability estimates for sufficiently regular parameters are gaps.
  This is attractive for sufficiency alone. It leaves the other parameters,
  character calculation and exhaustion. Likewise `exists_isPacketMember_of_rank`
  in `HarrisDiscreteSeriesPositiveMultiplier` uses the holomorphic ball model
  for the Harris setting. The factor `ballFactor_mul` there belongs to the
  geometry of the negative-line ball. Knapp p. 311 even gives groups with
  discrete series and no holomorphic ones.
* Wallach (1976), pp. 81–82, properties (1)–(5) and Theorem 1.1, uses the
  Enright–Varadarajan module and its simple quotient. Its construction and
  identification with the representation of the specified character are gaps.
  The identification as stated uses Harish-Chandra's series. Schmid (1975),
  pp. 535–537, Theorems (1.3)–(1.4), would suffice after character classification
  via occurrence and the Blattner upper bound. Both results are gaps. Excluding
  weights strictly below the bottom in (1.3) alone leaves incomparable weights.
* Knapp–Vogan (1995), pp. 730–732, (11.174)–(11.177), uses cohomological
  induction from a stable Borel, irreducibility, unitarity and the minimal
  type theorem. These are gaps. Their Theorem 11.178 there omits the proof of
  square integrability and exhaustion. The `tensorCohomology` of WP10 computes
  relative Lie algebra cohomology with coefficients and does not construct
  that induced module. Wallach (1988), pp. 192–193, 200–203, supplies the
  multiplicities, positivity and translation argument needed here. There are
  still substantial gaps in derived functors, signature calculations and
  translation of Jacquet characters. The advantage is the point at which the
  algebraic argument can hand its output to `unitaryGlobalization`.

More precisely the Library proves `irreducibleUnitaryMultiplicity`,
`irreducibleAdmissibleCharacters`, `analyticMatrixCoefficient`,
`harishChandraSpace_eq_kFiniteVectors`, `unitaryGlobalization` and
`jacquetModuleExactness`. `jacquetModuleFiniteLengthReduction` takes
`CasselmanNilradicalQuotientStatement`, `SplitCartanOfReductiveStatement`,
`HarishChandraIsomorphismStatement`, `RootReflectionGroupFiniteStatement` and
`InvariantEvaluationStatement`. `casselmanNilradicalQuotientReduction` takes
`osborneFiniteGeneration`, `AlgebraicSubquotientTheoremStatement`,
`subquotientGlobalization`, `chamberExpansionVanishing` and
`CoefficientAsymptoticsStatement`. The last is the chamber and face expansion
problem for centre-finite bifinite functions. For quotient **finiteness** use
`finiteDimensional_nilradicalCoinvariants_of_stable_generators` directly.
Neither the subquotient theorem (`realPrincipalSeriesSubquotient` in the
archimedean setting) nor WP8's Langlands quotients give strict inequalities
for the specific modules constructed here. `temperedLpXi` only addresses
temperedness. A4 below can use the differential estimate of Wallach §4.3
without a classification or the converse square-integrability criterion.

On the analytic side `discreteSeriesRegularCharacterReduction` takes just
`Langlands.Archimedean.HarishChandraRegularCharacterStatement` for S13.1.
`normOneRegularCharacter` gives uniqueness on the regular set.
`discreteSeriesCoefficientDecayReduction` takes S6.1 and
`SquareIntegrableCoefficientDecayStatement`. Use only the latter estimate
and obtain centre finiteness directly from `irreducibleAdmissibleCharacters`
via `discreteSeriesInfinitesimalCharacterReduction`. The mixed derivative
argument in `schwartzSpace_normalizedInverseCoefficient` then applies with
`Langlands.HarishChandraSchwartz.nu`. The proof of
`harrisNormOneDiscreteSeriesCoefficientReduction` illustrates the choice of
vector and formal degree. Its integrability, vanishing, convergence and
density premises for the Harris group do not supply A9–A10.
`compactCartanInvariantIntegralOfParametric` takes
`ParametricCompactCartanInvariantIntegralStatement`, with connected-real-points
scope, and `cartanFourierUniqueness` gives Fourier uniqueness. Neither gives
the cusp limit at one or eliminates the singular frequencies. The general
cusp limit and elliptic pairing below are gaps. In particular avoid using
`DiscreteSeriesCoefficientOrbitalStatement` through its reduction, which
takes S6.1, S6.7, `RegularOrbitalWeightIntegrableStatement`,
`EllipticOrbitalWeightStatement` and `SquareIntegrableCoefficientSelbergStatement`.

#### Objects and construction

In the following, *connected* means `ConnectedSpace G`, hence inner by
`isInnerType_of_connectedSpace`. *Full* means `R.zeroGroup = ⊤`. A connected
group with a compact Cartan is full by `zeroGroup_eq_top_of_isCompactCartan`.
Every Haar measure below uses arbitrary Borel measurable structures. The
ambient algebra, group and representation universes `u,v,w` are independent.
Use D7.1′–D7.1‴. For each compact `𝔱`, write `T` for its subgroup, `W` for
`compactWeylGroup` and take `λ` satisfying both `IsHarishChandraParameter`
and `IsRegularParameter`. Write `P = positiveRootsOfForm 𝔱 λ`, `C` for its
compact roots, `N = P ∖ C`, `ρ,ρₖ` for the two half sums, `ρₙ = ρ − ρₖ`.
These conventions apply to every occurrence of a regular shifted parameter.

* D7A.1 — `BlattnerModel`. `RealReductiveGroup.blattnerPartitions N β` counts
  multisets in `N` summing to `β` (`Nat.card`, finite by a strictly positive
  height). `HasBlattnerSpectrum 𝔱 λ d` for any complex Lie action `d` requires
  finite-dimensional `compactCartanHighestWeightSpace C d ν` at **every**
  form `ν`, zero off the compact dominant integral weights and, on them,
  complex dimension given in `ℤ` by

  `Σ_{s∈W} det(s) p_N(s(ν + ρₖ) − (λ + ρₙ))`.

  Specify the action and integral signs through all normalizer representatives
  as in D7.1‴. `GKModule.HasStrictCoinvariants` says for every minimal pair
  `P₀`, every nonzero linear functional killing `𝔫_ℂ X` and transforming under
  `d(H)` by `η(H)` for all `H ∈ 𝔞₀`, one has `Re η(H) > ρ₀(H)` on the
  **closed** positive chamber minus zero (`ρ₀ = P₀.rho`). These are unnormalized
  quotient weights. `RealReductiveGroup.IsBlattnerModel 𝔱 λ X` asks that the
  `GKModule` be irreducible, admissible, unitarizable, have those strict
  coinvariants and that spectrum, and have scalar action of the enveloping
  centre by an algebra character of parameter `λ` in D7.1‴ with split form
  zero. Internal definitions after Wallach §§4.3.5, 5.1.1, 6.7.6, pp. 116,
  138, 200–201. Inputs also D4.3, `nilradicalPower`, `ParabolicPair.IsMinimal`
  and `IsCompactCartanDominantIntegralWeight`. Used by A1, A3–A6.
* **A1 `IntegralBlattnerConstructionStatement`** (connected). For every
  compact `𝔱` and regular shifted `λ` with `ρ` analytically integral there
  exists a Blattner model in `Type w`. Use Wallach §§6.7.6–6.8.2, pp. 200–203.
  Construct the derived module there, including its invariant positive form.
  `isCompactCartanDominantIntegralWeight_lowestKTypeWeight` checks the
  integrality and dominance hypothesis. For strictness translate by dominant
  weights, use unitarity along the ray to get weak inequalities, tensor far
  out with the twisted endomorphism representation to get square integrability,
  and transfer strict inequalities back by constancy of Jacquet character
  coefficients. The auxiliary finite-dimensional representations can be used
  on a further cover. The simultaneous D7A.1 conclusion is derived here,
  including descent to an arbitrary carrier universe by countable dimension
  (finite generation over an enveloping algebra on finitely many generators).
  Inputs D7A.1, S2.11 and the algebraic estimates above. Consumer A3 and the
  two assemblies using models.
* D7A.2 — `CompactCartanIntegralCover`. `IsCompactCartanCover R S 𝔱 𝔰 p e`
  means `p : H →* G` is an `IsFiniteCentralCover` between the two linear
  groups (`S` on `H`), `p⁻¹ K = K_H` and the real linear equivalence
  `e : 𝔰 ≃ 𝔱` intertwines exponentiation under `p`. Internal definition from
  Knapp p. 311 and D7.1′. Used by A2–A3.
* **A2 `CompactCartanIntegralCoverStatement`** (connected). For each compact
  `𝔱` there exist a connected linear `S` in the same ambient and group
  universes, compact `𝔰` and D7A.2 data. For **every** regular shifted `λ`
  its pullback `λ ∘ e` is regular shifted with integral half sum upstairs.
  Knapp pp. 310–311 and Borel–Wallach (2000), II.5.1, p. 40, give the
  semisimple route. Use the real form in the simply connected complex group
  and, for compact centre, multiply by the connected central torus as on
  Borel–Wallach p. 41 (`CompactCentreDerivedProductStatement`). This yields
  an acceptable cover in the semisimple case. Only integrality on this
  Cartan enters A1. The linear realization, compatibility of maximal compacts
  and the uniform formulation are derived obligations. Take matrix models
  with Cartan involution given by adjoint inverse, using invariant metrics
  on a compact real form. Pull back `λ − ρ` and use the unchanged roots.
  Consumer A3. This is a cover of groups, distinct from D14.2.
* **A5 `BlattnerBottomWeightStatement`** (general). For every compact `𝔱`,
  regular shifted `λ` and Lie action with D7A.1 spectrum, the highest space
  at `b = λ + ρ − 2ρₖ` has dimension one. Each nonzero highest space is at
  `ν = b + Σ L` for a list `L` in `P`. Wallach pp. 192–193, 201 and
  Borel–Wallach p. 40. Compact dominance makes `ν + ρₖ − s(ν + ρₖ)` a sum
  in `C`. Add the partition in a nonzero summand. At `b` both sums vanish
  and only the identity and the empty partition contribute. The version
  for an arbitrary action is a derived root calculation. Consumers A3 and
  the lowest-type reduction.
* **A3 `BlattnerModelDescentStatement`** (connected on both sides). Given
  D7A.2 for compact Cartans, a regular shifted `λ` downstairs with regular
  shifted pullback and **any** model for the latter, there is a model below
  and a complex linear equivalence from the upper model intertwining the
  compact actions via `p`. Integral `ρ` is unnecessary for this implication.
  Derived from Knapp p. 311. The kernel lies in the upper torus and kills
  the type in A5 since `b = (λ − ρ) + 2ρₙ` pulls back from below. Irreducibility
  gives trivial kernel action throughout. Transport the Lie action by `dp`.
  It identifies the nilradicals and the compact and noncompact roots, and
  coroot tests preserve the chambers even if the ambient trace forms differ.
  Transport the witness of D7.1‴ by the complexified isomorphism. Inputs
  D7A.1–2 and A5. Consumers are the two assemblies using models.
* **A4 `StrictCoinvariantSquareIntegrabilityStatement`** (inner type, full).
  For every irreducible unitary Hilbert representation, every Harish-Chandra
  action on it satisfying `HasStrictCoinvariants` and every Haar measure on
  `⁰G`, `IsDiscreteSeries` holds. Derived from Wallach pp. 116, 138–139,
  154–155. On a unitary module the contragredient is the complex conjugate.
  Thus the maximum of **negative** real parts in §4.3.5 on each fundamental
  ray is strictly below `−ρ₀`. Polynomial losses are absorbed by the strict
  margin on finitely many rays. Cartan integration gives `L²`. Inputs D7A.1,
  WP2 integration and S2.11 for the application. Consumers are both model
  assemblies.

#### Traces and exhaustion

* **A6 `BlattnerCartanTraceStatement`** (connected). For each compact `𝔱`,
  regular shifted `λ`, Haar measure on `⁰G`, irreducible unitary Hilbert `π`,
  Harish-Chandra action with `HasBlattnerSpectrum 𝔱 λ` and regular character
  `Θ` of `π` with trivial split character, `IsDiscreteSeriesCharacterFormula
  𝔱 λ Θ` holds. Derived from Wallach pp. 295, 323–325, §§8.2.2, 8.7.2–3,
  Knapp pp. 436–438. Compute the distribution on `K` by Weyl integration.
  Multiply the partition expansion by the finite product cancelling its
  geometric series before restricting to the regular torus. This calculation
  uses distributions, since the original series need not converge pointwise.
  Each factor `1 − e^α` for a positive noncompact root contributes `−e^α`
  relative to `1 − e^{−α}`. Thus the sign is `(-1)^q`, `q = dim 𝔭 / 2`,
  and cancellation of the half sums gives the integral `sλ − ρ`. The compact
  character agrees with the global one on this regular set by Lemma 12.8
  (or test the trace locally as in §8.2.2). Inputs D7A.1, WP5, D13.1′.
  Consumers are both model assemblies.
* **A7 `CompactCartanFormulaOrbitStatement`** (general). For any compact
  `𝔱` and two regular shifted parameters, any two functions on `⁰G` satisfying
  their D7.1‴ formulas agree on its regular points in `T` iff the parameters
  are `IsWeylConjugate`. This derived comparison uses no representation.
  Use the fixed positive system computation in D7.1‴ for the forward
  implication. Conversely the sign change of the denominator cancels the
  determinant in reindexing the alternant. Inputs `compactCartanCharacterData`,
  `compactCartanExponential`, `finite_compactWeylGroup` and the root
  character calculation of D7.1‴. Compare Harish-Chandra II pp. 96, 99
  and Knapp pp. 310, 436. Consumers are both model assemblies.
* D7A.3 — `CuspidalCartanMoment`. `RealReductiveGroup.IsFullGroupCuspForm f`
  for `f : G → ℂ` requires fullness, Schwartz membership on `⁰G` for some
  Iwasawa coordinates and, for every parabolic pair with nonzero nilradical,
  all `x,y ∈ G` and every Haar measure on its `N`, integrability and vanishing
  integral of `n ↦ f(xny)`. For `h : ⁰G = G`, compact `𝔱`, Haar `μ` on `⁰G`
  and probability Haar `τ` on `T`, `cartanMoment h 𝔱 μ τ f Θ` is

  `M(f,Θ) = ∫_{T reg} |weylDiscriminant(t)| Θ(t) (∫_{⁰G} f(x⁻¹tx) dμ(x)) dτ(t)`.

  Identify `t` with its lift by `fullSliceEquiv h`. There is no conjugation
  of `Θ` and no Weyl order divisor. These internal definitions use D13.1,
  `schwartzSpace`, WP6 and Wallach pp. 233, 322–325. Used by A8–A10.
* **A8 `DiscreteCoefficientCuspidalityStatement`** (inner type, full).
  For each Haar `μ` on `⁰G`, irreducible `π` with `IsDiscreteSeries R π μ`
  and all `K`-finite `x,y`, the function `g ↦ ⟪x,π(g⁻¹)y⟫` is a D7A.3 cusp
  form. Inputs are the independent decay and infinitesimal character
  arguments above. Apply Wallach §§7.2.2 and 7.7.1, pp. 233, 259, to the
  conjugate coefficient. Consumers A9 in the existence and parametrization
  reductions.
* **A9 `CuspidalRegularMomentStatement`** (inner type, full). For every
  D7A.3 cusp form `f` with `f(1) ≠ 0` there is a compact Cartan subalgebra.
  If `G` is connected, for **each** compact `𝔱` and `μ,τ` as in D7A.3 there
  are a regular shifted `λ` and a function `Θ` satisfying its D7.1‴ formula
  with `M(f,Θ) ≠ 0`. No character or representation is required. Derived
  from Wallach §§7.6.1, 7.7.2, 8.7.3, pp. 254–255, 259–260, 325. For the
  first assertion use the zero cusp space in the absence of compact Cartans.
  For the second, on the torus cover multiply the orbital integral by the
  Weyl denominator `D`. Its smooth extension for cusp forms and the identity
  limit express `f(1)` as a nonzero constant times the Fourier sum weighted
  by the product of the root derivatives. Thus some regular coefficient is
  nonzero. On the cover `D O_f` is genuine, so only genuine frequencies,
  precisely the shifted lattice, contribute. Since `|weylDiscriminant| = |D|²`,
  the moment pairs `conj(D) O_f` with the alternant. Choose the frequency
  with the corresponding sign. All Weyl translates contribute equally after
  their determinants. Changing positive system only changes the denominator
  sign on the common cover. Extend the quotient by zero off the regular
  torus. The precise D7A.3 formulation is internal, including the shifted
  version of the limit argument. Consumers are the existence and
  parametrization reductions.
* **A10 `DiscreteEllipticOrthogonalityStatement`** (connected, full).
  For every compact `𝔱`, `μ,τ` as in D7A.3, irreducible discrete series
  `π,σ` at `μ`, nonzero `K`-finite `x` of `π` and regular character `Θ` of
  `σ` with trivial split character, take `f(g) = ⟪x,π(g⁻¹)x⟫`. Then
  `M(f,Θ) ≠ 0 ↔ π.IsEquivalent σ`. Derived from Wallach §§1.3.3, 8.6.4 and
  8.7.3–4, pp. 23–24, 322–325. Apply the elliptic integration formula for
  the tempered trace on the cusp form of A8. For probability torus measure
  the full conjugation integral absorbs the quotient normalization, and
  division by `|W|` gives the trace. Schur orthogonality makes it zero for
  inequivalent representations and `‖x‖² / d_π` otherwise, where `d_π > 0`
  is the formal degree for `μ`. The statement needs no formal degree choice.
  Inputs D7A.3, A8, WP5, D13.1′. Consumers are both model assemblies.

#### Assemblies and order of proof

The three named reduction statements below are internal implications. No
source states them with these premises. All the premises are on `R` except
A1, which ranges over **all** linear groups in universes `u,v` with the same
representation universe `w`. A3 quantifies over upper groups in those
universes. Take S13.1 for each Borel structure on `R.zeroGroup`.

* `SemisimpleDiscreteSeriesParametrizationReductionStatement` takes A1–A4,
  A6–A10 and S13.1. Use A2, A1, A3 to obtain a model for each parameter.
  Globalize by S2.11. Irreducibility follows by taking compact-finite vectors
  of a closed invariant subspace and its orthogonal complement. A4 gives
  discrete series, S13.1 supplies `Θ` (central scalars by Schur), and A6 gives
  the label. For any discrete series use a nonzero compact-finite vector,
  A8 and A9. A7 identifies the moment with that of the constructed member
  at the detected parameter, so A10 gives equivalence. Transfer the trace by
  `hasTraceOn_of_continuousLinearEquiv`. Two labelled members with conjugate
  parameters give equal torus traces by A7, hence are equivalent by A10
  applied also to the self pairing. Conversely equivalent members give the
  same regular trace by `normOneRegularCharacter` and hence conjugate labels
  by A7. Transfer the scalar centre of the enveloping algebra from the
  model of the given parameter by differentiating an intertwiner. Use
  `discreteSeriesParameterCentreAction` with `compactCartanExponential` for
  the group centre. Compare Wallach pp. 323–325 and Harish-Chandra II p. 96.
* `SemisimpleDiscreteSeriesExistenceReductionStatement` takes the semisimple
  parametrization, A8 and A9. Semisimplicity kills `lieSplitComponent`, hence
  fullness by `connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot`.
  Use `discreteSeriesHilbertCoefficients` with the comapped Haar measure.
  A8 and A9 applied to the inverse diagonal coefficient give necessity. For
  sufficiency choose a positive system (`exists_isDominant_positiveRootsOf`
  at zero). Its half sum is regular by `isStrictlyDominant_two_rho` and
  shifted by the trivial character, also for the empty root system.
  Compare Harish-Chandra II p. 90 and Wallach p. 259.
* `SemisimpleDiscreteSeriesLowestKTypeReductionStatement` takes A1–A7, A10
  and S13.1. Construct at the given label as above and identify by the self
  pairing and A7, A10. Transport the compact highest spaces under the
  intertwiner on smooth compact-finite vectors for every Harish-Chandra
  action. Apply A5. Compare Borel–Wallach p. 40 and Knapp pp. 310–311.

The final items are the unchanged statements, all on connected linear groups
with trivial Lie radical and finite centre.

* `SemisimpleDiscreteSeriesParametrizationStatement` is `parametrizationOnSlice`
  for every Borel structure, Haar measure and compact Cartan, with all five
  clauses of S6.1′. Its input is the first assembly. It feeds the second and
  `discreteSeriesParametrizationReduction` together with the central product
  and compact Cartan exponentials.
* `SemisimpleDiscreteSeriesExistenceStatement` gives the equivalence for all
  Haar measures on `G` and all Hilbert coefficients from the second assembly.
  It feeds `discreteSeriesConnectedReduction` with `CompactCentreTemperedStatement`
  and `CompactCentreDerivedProductStatement`.
* `SemisimpleDiscreteSeriesLowestKTypeStatement` takes the parameter predicate
  (which includes Haar) to `hasLowestKType` from the third assembly. It feeds
  `discreteSeriesLowestKTypeReduction` together with S6.1′ and the central
  product. Sources for these endpoints are those of the corresponding
  assemblies.

Organize proofs in parallel by subject. Start A2 (group structure), A5 and
A7 (compact roots), A1 (algebraic construction and translation), A4 (chamber
estimate), A6 (compact character comparison), A8 (cusp coefficients) and A9
(cusp limit and Fourier calculation) independently. Follow A5 with A3 and
A8 with A10. Prove the two model assemblies together to share globalization,
trace and equivalence transport. The existence assembly is independent once
its three inputs are treated as hypotheses. Apply the reductions in the
order parametrization, existence, with lowest type independent of those two.
The connected compact-centre arguments include `U(p,q)` and the relevant
connected norm-one groups. The final items apply to their semisimple derived
groups. For general linear and similitude groups use the WP7 reductions with
their stated slice and component hypotheses.

### WP8. The Langlands classification

- D8.1 `IsLanglandsData P σ ν` (`P` a parabolic pair, `σ` irreducible tempered on `M`,
  `Re ν` in the open positive chamber) and the predicate `IsLanglandsQuotient P σ ν π`
  (`π` is an irreducible quotient of `normalizedInduction P σ ν`) — `LanglandsClassification`.
  No quotient is chosen here. Inputs: D6.1′, D6.2, D7.1. Source: Knapp 1986, §VIII.15,
  pp. 266–267; Borel–Wallach 2000, IV.3–IV.4, pp. 81–86.
- S7.1 `LanglandsQuotientUniqueStatement`, `LanglandsQuotientInjectiveStatement`,
  `LanglandsQuotientExhaustiveStatement`, `LanglandsClassificationStatement` (scope
  *inner type*). For Langlands data, the Harish-Chandra module of
  `normalizedInduction P σ ν` has a largest proper `(𝔤, K)`-submodule, a proper
  submodule that contains every proper submodule. It is the kernel of the Langlands
  intertwining operator `j(ν)`. The quotient by it is an `IsLanglandsQuotient`, and
  every `IsLanglandsQuotient` is equivalent to it. `LanglandsQuotientUniqueStatement`
  states this kernel form, which is stronger than uniqueness of the irreducible
  quotient up to equivalence (S7.2 (d) uses it). Inequivalent data give inequivalent
  quotients, and every irreducible admissible representation is one. Inputs: D8.1,
  S5.2, S5.3, S5.5. Source: Knapp 1986, Theorem 8.54, p. 267; Langlands 1973, p. 52
  (the quotient `J(V) = I₀(V)/I₁(V)`, `I₁(V)` the common kernel of the matrix
  coefficients `M(·, ψ, g)`, and Lemma 3.13: `J_ρ` is irreducible), Lemma 3.14,
  pp. 52–53 (disjointness), Lemma 4.2, p. 58 (exhaustion); Borel–Wallach 2000,
  IV.4.5–4.6, p. 85 (Miličić: every vector outside `Ker j(ν)` is cyclic, so every
  proper invariant subspace lies in `Ker j(ν)`, and `j(ν)` maps onto the unique
  irreducible quotient), and IV.3–IV.4, pp. 81–86. The GL statements
  `RealStandardLanglandsQuotientStatement` (`ℝ`) and
  `ComplexStandardLanglandsQuotientStatement` (`ℂ`) are reached through S7.2, not as
  literal instances.
- S7.2 `GeneralLinearLanglandsComparisonStatement` — `Bridge.GeneralLinear` (scope
  *general*; instances `ℝ`, `ℂ`): for `glReal n`, resp. `glComplex n`, and a list `ds`
  of blocks, resp. characters, in the weak Langlands order (`IsRealLanglandsOrdered`,
  resp. `IsComplexLanglandsOrdered`). The real statement quantifies over all such lists
  of the right rank, including induction blocks of weight zero (for example a single
  block `.induced d` with `d.weight = 0`, whose standard module is the irreducible
  principal series of `sgn |·|^t`, `|·|^t`; Badulescu–Renard 2010, §9.2, Remark 9.3 and
  (9.4), p. 1133).
  (a₀) *expansion* (`ℝ` only): replace every induction block of weight zero by its two
  character blocks with `realBlockExpand` (S5.6 (c)). The standard module and its
  `(𝔤, K)`-actions are unchanged (`realStandardModule_append_expand`, identity of
  functions), and so are the rank (`realRank_realBlockExpand`) and the real exponents
  (`realBlockExponent_of_mem_expand`), hence the weak order. Steps (a)–(d) are applied
  to the expanded list, whose blocks S5.6 (b) covers. A largest proper submodule of the
  expanded list is one of `ds`, because the two modules are the same space with the
  same actions.
  (a) *tie classes*: `ds` is the concatenation of classes with constant real exponent
  `Re t_i`, strictly decreasing from class to class. This is the Library's
  `Langlands.Archimedean.RealTieClasses.exists_tieData` (module
  `…Archimedean.RealTieClasses`), resp.
  `Langlands.Archimedean.ComplexBlockLanglandsQuotient.exists_blockOrdered` (module
  `…Archimedean.ComplexBlockLanglandsQuotient`).
  (b) *induction in stages*: let `Q = M_Q A_Q N_Q` be the block-upper-triangular
  parabolic of the class sizes `n_1, …, n_c`. Its Levi group is `∏_i GL_{n_i}`, `M_Q` is
  `∏_i ⁰GL_{n_i}` (`|det| = 1` on each factor) and `A_Q` is the product of the positive
  scalars of the factors. Let `τ_i` be the standard module of the `i`-th class, a
  representation of `GL_{n_i}`. Write `F = ℝ`, resp. `ℂ`, and `|·|_F` for the
  normalized absolute value of S5.6 (a) (`|z|_ℂ = ‖z‖²`). A block of rank `m_j` and
  complex exponent `t_j` contributes `|det_j|_F^{t_j}` (S5.6 (a), (b); over `ℂ` every
  block is a character, `m_j = 1`). So the scalar matrix `a · 1_{n_i}`, with real entry
  `a > 0`, acts on `τ_i` by `a^{[F:ℝ] ∑_j m_j t_j}`, since `|a|_F = a^{[F:ℝ]}`. In the
  coordinate `log |det|_F`, where `|det(a · 1_{n_i})|_F = a^{[F:ℝ] n_i}`, `τ_i` has the
  `A_Q`-character `|det|_F^{s_i}` with `s_i = (∑_j m_j t_j)/n_i`, the rank-weighted mean
  of the complex exponents of the class, and `Re s_i = Re t_i`. Put
  `σ_i = τ_i|_{⁰GL_{n_i}}` and `ν = (s_1, …, s_c)`. Since
  `GL_{n_i} = ⁰GL_{n_i} × A_{GL_{n_i}}` (S1.4), `τ_i = σ_i ⊗ |det|_F^{s_i}`. Induction
  in stages (S5.2) then identifies the standard module of `ds` (for the finer block
  parabolic, identified with `normalizedInduction` by S5.6) with
  `normalizedInduction Q (σ_1 ⊗ ⋯ ⊗ σ_c) ν`. Two one-block checks. (1) The imaginary
  parts of the `s_i` cannot be dropped. Take the single block `|·|^i` of `GL₁(ℝ)`, so
  `Q = G`, `M_Q = {±1}`, `A_Q = ℝ_{>0}` and `N_Q = 1`. Then `σ_1` is trivial, `ν = i`,
  and the induced representation is `|x|^i`, the standard module. The real parts alone,
  `ν = 0`, would give the trivial character. (2) The normalized absolute value cannot be
  replaced by the Euclidean norm. Take the single block of `GL₁(ℂ)` with weight `0` and
  exponent `t = i`, the character `z ↦ ‖z‖^{2i} = |z|_ℂ^i`. Here `M_Q = U(1)`,
  `A_Q = ℝ_{>0}`, `σ_1` is trivial and `s_1 = i`. The scalar `a = e^{π/2}` acts by
  `a^{2i} = e^{iπ} = −1`, which is `|a|_ℂ^{s_1}`; the Euclidean reading `a^{i} = i` would
  be wrong.
  (c) *irreducible tempered data*: each `τ_i` is the standard module of a list of equal
  real exponent, irreducible by `realTemperedStandardIrreducible`, resp.
  `complexTemperedStandardIrreducible` (the GL-specific input; S5.4 alone gives only a
  finite sum). `τ_i ⊗ |det|_F^{-Re t_i}` is unitarily induced from unitary blocks, hence
  tempered by S6.4. Its restriction to `⁰GL_{n_i}` is `σ_i`, which is therefore
  tempered (D7.1 is a condition on `⁰GL_{n_i}`), and irreducible, because `A_Q` acts on
  `τ_i` by scalars.
  (d) *open chamber*: `Re ν = (Re t_1, …, Re t_c)` is strictly decreasing, so `ν` lies in
  the open positive chamber of `Q`, and `(Q, σ_1 ⊗ ⋯ ⊗ σ_c, ν)` satisfies
  `IsLanglandsData` (D8.1). S7.1 gives a largest
  proper `(𝔤, K)`-submodule of `normalizedInduction Q (σ_1 ⊗ ⋯ ⊗ σ_c) ν`, the kernel
  of the Langlands intertwining operator. The identifications of (b) and S5.6 are
  `(𝔤, K)`-isomorphisms, and (a₀) is the identity of functions. They carry this
  submodule to a proper submodule `R` of the standard module of `ds` that contains
  every proper `(𝔤, K)`-submodule. This is the conclusion of
  `RealStandardLanglandsQuotientStatement`, resp.
  `ComplexStandardLanglandsQuotientStatement`. Uniqueness of the irreducible quotient
  up to equivalence alone would not suffice: a module with two maximal submodules, such
  as the sum of two copies of a simple module, has a single simple quotient up to
  isomorphism but no largest proper submodule.
  The Library proves both GL statements without S7.1, and along the same tie classes.
  For `ℝ`, `realLeviLanglandsQuotient` (module `…Archimedean.RealLeviLanglandsQuotient`)
  is applied to `realTemperedStandardIrreducible` inside
  `realLargeLanglandsQuotientInjective` (module
  `…Archimedean.RealLargeLanglandsQuotientInjectiveProof`). For `ℂ`,
  `complexStandardLanglandsQuotient` (module
  `…Archimedean.ComplexStandardLanglandsQuotientProof`) applies
  `complexBlockLanglandsQuotient` to `complexTemperedStandardIrreducible`. So S7.2 is a
  comparison of the general classification with these theorems, and no consumer needs
  it. Inputs: D3.1, D7.1, D8.1, S1.4, S5.2, S5.6, S6.3, S6.4, S7.1,
  `IsRealLanglandsOrdered`, `IsComplexLanglandsOrdered`, `realBlockExpand`,
  `realStandardModule_append_expand`, `realRank_realBlockExpand`,
  `realBlockExponent_of_mem_expand`, `RealTieClasses.exists_tieData`,
  `ComplexBlockLanglandsQuotient.exists_blockOrdered`,
  `realTemperedStandardIrreducible`, `complexTemperedStandardIrreducible`,
  `RealStandardLanglandsQuotientStatement`, `ComplexStandardLanglandsQuotientStatement`.
  Source: Knapp 1986, §VII.1, (7.2), p. 168 (`σ` on `M`, the complex exponent on `A`),
  and §VII.2, (7.5), p. 171 (induction in stages, keeping the full exponent on each
  split factor, (b)), and Theorem 8.54, p. 267 (the open chamber); Borel–Wallach 2000,
  IV.4.5–4.6, p. 85 (the largest proper submodule used in (d)); Badulescu–Renard 2010,
  §9.2, Remark 9.3 and (9.4), p. 1133 (blocks of weight zero, (a₀)); given the Library
  theorems named, the regrouping (a₀)–(d) is elementary.
- D8.2 `langlandsQuotient hR P σ ν h` — `LanglandsClassification`: the chosen quotient,
  defined from the existence part of S7.1 (its inputs include `hR : R.IsInnerType` and
  `h : IsLanglandsData P σ ν`); by the uniqueness part every `IsLanglandsQuotient` is
  equivalent to it. Inputs: D8.1, S7.1.

### WP9. Standard modules, the character expansion, holomorphy

- D9.1 `standardModule`, `grothendieckGroup` — `StandardModules` (the basic
  representations are D7.2). `standardModule P σ ν` asks for `Re ν` in the closed
  positive chamber. No quotient is attached to it here: `langlandsQuotient` (D8.2) needs
  `IsLanglandsData`, the open chamber, and on a wall a standard module can have several
  irreducible quotients (§2.8). Inputs: D6.2, D7.2, D8.1. Source: Vogan 1981, Definitions
  6.6.1–6.6.4, pp. 409–413; Clozel–Delorme 1990, introduction, p. 194.
- S8.0 `RefinedStandardInductionStatement` (scope *connected real points*), in the
  conventions of Vogan 1981, which are those of D6.2: his induced representations
  (Definition 4.1.3, p. 138) consist of functions with
  `f(gman) = a^{-(ν+ρ)} δ(m)⁻¹ f(g)`. Let `(MA, δ, ν)` be cuspidal data (`δ` a discrete
  series of `M`, `ν ∈ 𝔞_ℂ^*` an arbitrary complex exponent; Definition 6.6.11, p. 418).
  Let `P^ℓ = M^ℓA^ℓN^ℓ` be *the parabolic defined by `−Re ν`* (Definition 6.6.13,
  p. 419): `MA ⊆ M^ℓA^ℓ`, and the roots of `𝔞` in `𝔫^ℓ` are the `α` with
  `Re⟨α, ν⟩ < 0`. Let `P̃ = M(A ∩ M^ℓ)Ñ` be a parabolic subgroup of `M^ℓ` with Levi factor
  `M(A ∩ M^ℓ)`. `Re ν` vanishes on `𝔞 ∩ 𝔪^ℓ`, so
  `δ^ℓ = Ind_{P̃}^{M^ℓ}(δ ⊗ ν|_{A∩M^ℓ} ⊗ 1)` is unitary. It is a finite orthogonal sum
  `⊕_i δ^ℓ_i` of irreducible tempered representations of `M^ℓ`. This decomposition is
  obtained on the Levi group `L = M^ℓA^ℓ`, which has connected real points (S5.1′), and
  not on `M^ℓ`, to which S5.4 need not apply (the slice `{±1}` of `GL₁(ℝ)` fails the
  density condition of `IsConnectedRealPoints`). `A^ℓ ⊆ A` and `A = (A ∩ M^ℓ) × A^ℓ`,
  so adjoining `A^ℓ` to `P̃` gives the parabolic subgroup `P̃A^ℓ = MAÑ` of
  `L = M^ℓ × A^ℓ` (S1.4 for `L`). Its exponent `ν₀`, equal to `ν` on `𝔞 ∩ 𝔪^ℓ` and to
  `0` on `𝔞^ℓ`, is imaginary. By S5.4 for `L`,
  `Ind_{P̃A^ℓ}^L(δ ⊗ e^{ν₀} ⊗ 1)` is a finite orthogonal sum of irreducible tempered
  representations of `L`, on which `A^ℓ` acts trivially. Its restriction to `M^ℓ` is
  `δ^ℓ`. The restrictions `δ^ℓ_i` of the summands are irreducible, because `A^ℓ` acts
  by scalars, and tempered, because D7.1 for `L` is a condition on `⁰L = M^ℓ`. Put
  `ν^ℓ = ν|_{A^ℓ}`, so that `Re ν^ℓ` is strictly negative on the roots of `𝔞^ℓ` in `𝔫^ℓ`.
  (a) `normalizedInduction P^ℓ δ^ℓ_i ν^ℓ` has a unique irreducible *subrepresentation*,
  the Langlands subrepresentation, and cuspidal data for which it is a Langlands
  subrepresentation are `K`-conjugate to `(MA, δ, ν)` (Theorem 6.6.14 (a), (b),
  pp. 419–420). (b) By induction in stages,
  `normalizedInduction P^ℓ δ^ℓ ν^ℓ = normalizedInduction P δ ν` with `P = MA(ÑN^ℓ)`.
  For character data `γ` with cuspidal data `(MA, δ, ν)`, the decompositions
  `X(δ ⊗ ν) = ⊕_i X(δ^ℓ_i ⊗ ν^ℓ)` and `X(γ) = ⊕_{π ∈ A(γ)/R^⊥(γ)} X(γ)(π)` coincide
  (Theorem 6.6.15, pp. 420–421). So each refined standard representation `X(γ)(π)` of
  Definition 6.6.4 is the Harish-Chandra module of some
  `normalizedInduction P^ℓ δ^ℓ_i ν^ℓ`. In the convention of D6.2 the Langlands
  subrepresentation thus occurs for `Re ν^ℓ` in the open *negative* chamber of `P^ℓ`.
  The open positive chamber gives the Langlands quotient of S7.1 instead, and (a) has no
  positive-chamber form. For `SL₂(ℝ)`, the spherical principal series at
  `ν = −ρ_P` contains the constant functions, a trivial subrepresentation, and is
  infinite dimensional. For `Re ν` in the closed positive chamber of a proper `P`, a
  `G`-fixed vector is constant and its covariance forces `ν + ρ_P = 0`, which is
  impossible there. (c) *Passage to basic representations, at arbitrary complex
  exponents.* As for the decomposition, S6.2 is applied to `L` and not to the zero slice
  `M^ℓ = ⁰L`. The summand `δ^ℓ_i ⊗ 1` of the decomposition above, `δ^ℓ_i` extended
  across `A^ℓ` by the trivial character through `L = M^ℓ × A^ℓ`, is an irreducible
  representation of `L`, unitary on all of `L` and tempered. By S6.2 (a) for `L`,
  `δ^ℓ_i ⊗ 1 ≅ Ind_{P'_L}^L(δ' ⊗ e^{iy'} ⊗ 1)`, with `P'_L = M'A'N'_L` a cuspidal parabolic
  subgroup of `L`, `δ'` a discrete series or fine nondegenerate limit of discrete
  series of `M'` (D7.2) and `iy' ∈ i𝔞'^*`. The split component `A'` contains the central subgroup
  `A^ℓ = A_L`, so `𝔞' = (𝔞' ∩ 𝔪^ℓ) ⊕ 𝔞^ℓ`, and `iy'` vanishes on `𝔞^ℓ` because `A^ℓ`
  acts trivially on `δ^ℓ_i ⊗ 1`. The restriction step:
  `normalizedInduction P^ℓ δ^ℓ_i ν^ℓ` is the induction from `P^ℓ = LN^ℓ` of the
  representation `(δ^ℓ_i ⊗ 1) ⊗ e^{ν^ℓ}` of `L`, whose restriction to `M^ℓ` is `δ^ℓ_i`.
  The character `e^{ν^ℓ}` of `L` is trivial on `M^ℓ`, so twisting the basic
  representation of `L` by it gives `Ind_{P'_L}^L(δ' ⊗ e^{λ} ⊗ 1)` with `λ = iy' + ν^ℓ`,
  `ν^ℓ` extended to `𝔞'` by `0` on `𝔞' ∩ 𝔪^ℓ`. Induction in stages (S5.2) through
  `P' = M'A'(N'_LN^ℓ) ⊆ P^ℓ` then gives `X(γ)(π) = π_{δ', λ}`. Here `P'` is a cuspidal
  parabolic subgroup of `G` with Levi group `Z_L(A') = Z_G(A')` (as `A^ℓ ⊆ A'` and
  `L = Z_G(A^ℓ)`), and the complex exponent `λ` is imaginary on `𝔞' ∩ 𝔪^ℓ` and equal to
  `ν^ℓ` on `𝔞^ℓ`. The data `(P', δ', λ)` are fine (`IsFineBasicData`), since `M'` is the
  same zero Levi group in `L` and in `G`. Inputs: D9.1, D6.2, D7.1, D7.2, S1.4, S5.1′, S5.2,
  S5.4 (for `L`), S6.2 (for `L`). Source: Vogan 1981, Definition 4.1.3, p. 138, Definitions 6.6.11
  and 6.6.13 and Theorems 6.6.14–6.6.15, pp. 418–421; Clozel–Delorme 1990, §2.1,
  p. 198, for S6.2. Overlap: for `GL_n(ℝ)` and blocks of size one and two, through S5.6
  (b), `normalizedInduction P^ℓ δ^ℓ_i ν^ℓ` with block-upper-triangular `P^ℓ` is
  `realStandardModule n ds` with non-decreasing real parts of the exponents (blocks of
  equal real part in the order of `Ñ`, the groups in increasing order). That is the
  reverse of
  `IsRealLanglandsOrdered` (non-increasing real parts, the closed positive chamber), for
  which the Library's `RealStandardLanglandsQuotientStatement` gives a unique
  irreducible quotient. S8.0 (a) is the submodule form for the reversed order and is a
  different statement.
- S8.1 `CharacterGenerationStatement` (scope *connected real points*): the classes of
  basic representations generate `grothendieckGroup R` over `ℤ`, and every irreducible
  Harish-Chandra module `π` is an integral combination `∑ n(δ,ν) π_{δ,ν}` of basic
  representations having the infinitesimal character of `π`. The basic representations
  can be taken with fine data (`IsFineBasicData`, D7.2), because S8.0 (c) produces fine
  data. S10.5 combines this form of generation with the trace realization in S10.3′.
  No triangularity and no independence is stated (the family satisfies the relations
  (*) of Clozel–Delorme 1990, p. 194, §2.8). Inputs: D9.1, S8.0, S5.3, S5.5, S6.2, S7.1. Source: Clozel–Delorme
  1990, §5.2, p. 212 (generation over `ℤ`, compact centre, equal infinitesimal
  characters; their reference, Vogan's unpublished notes, is **missing**); Vogan 1981,
  Definition 6.6.4, p. 413, Lemma 6.6.6 (a), p. 414, and Proposition 6.6.7 (c),
  pp. 415–416 (unitriangular formulas in the refined standard characters `Θ(γ)(π)`), and
  S8.0, which identifies each `X(γ)(π)` with a basic representation, so that generation
  by basic representations follows as explained in §2.8.
- S8.4 `BasicCentralCharacterStatement` (scope *inner type*): `Z(G) ⊆ MA` for every
  parabolic pair. Write `z = m(z) a(z)` with `m(z) ∈ M` and `a(z) ∈ A` (unique, since
  `MA = M × A`). Then `m(z) = z a(z)⁻¹` lies in `Z(M)`, because `z` is central in `G` and
  `A` commutes with `M`; and `a(z) ∈ A_G(ℝ)⁰`, because `z = k exp X` with `k ∈ K ∩ Z(G)`
  and `X ∈ 𝔭 ∩ 𝔷(𝔤) = 𝔞_G` (S1.4), and `k ∈ K ∩ MA ⊆ M`. If `δ` has central character
  `ω_δ` on `Z(M)`, then `normalizedInduction P δ ν` has the central character
  `z ↦ ω_δ(m(z)) exp(ν(log a(z)))` on `Z(G)`, and so has each of its composition factors.
  The modulus shift `ρ_P` does not enter, because it vanishes on `𝔞_G`. The character
  `ω_δ` is defined only on `Z(M)`: for `G = GL₁(ℝ)`, `P = G`, `M = {±1}` and `z = 2`, the
  expression `ω_δ(z)` has no meaning, while `m(2) = 1` and `a(2) = 2` give `exp(ν(log 2))`.
  Inputs: D6.2, S1.4, S2.4, S5.1′. Source: Knapp 1986, §VII.1, (7.2), p. 168 (for
  central `z`, `F(xz) = F(zx)`, and the right covariance under `M` and `A` gives the
  scalar from the two components separately); Borel–Wallach 2000, 0.2.7, p. 4.
- S8.5 `TraceAdditivityStatement` (scope *inner type*): for an admissible Hilbert
  representation `V` with trace-class `π(f)` (S2.5) and a closed `G`-invariant subspace
  `W`, `tr π_V(f) = tr π_W(f) + tr π_{V/W}(f)`; infinitesimally equivalent admissible
  representations have equal traces; hence for representations of finite length the
  trace at `f` depends only on the class of the Harish-Chandra module in
  `grothendieckGroup R` and is additive there. Inputs: D5.1, S2.3, S2.5, D9.1. Source:
  Knapp 1986, Proposition 10.5 and its proof, p. 336 (`tr π(f) = ∑_τ ∫ f(x) tr(E_τ π(x)
  E_τ) dx`, a sum of integrals of `K`-finite matrix coefficients, which is additive along
  `W ⊆ V` because `E_τ π(x) E_τ` is block triangular), and §VIII.3, from p. 209 (closed
  invariant subspaces of an admissible representation correspond to the submodules of its
  `K`-finite vectors). Knapp's `G` is connected; the formula and the correspondence use
  only `K` and the `K`-finite matrix coefficients, and `K` meets every component (S1.2).
- S8.6 `KTypeMultiplicityStatement` (scope *general*): for an irreducible
  representation `τ` of `K` and an admissible `(𝔤, K)`-module `X`, let
  `n_τ(X) = dim Hom_K(τ, X)`, which is finite. (a) `n_τ` is additive on short exact
  sequences of admissible `(𝔤, K)`-modules, so it defines a homomorphism
  `n_τ : grothendieckGroup R → ℤ` with `n_τ([X]) = n_τ(X)` for every Harish-Chandra module
  `X` of finite length. (b) Two admissible `(𝔤, K)`-modules `X` and `Y` with
  `n_τ(X) = n_τ(Y)` for every `τ` are equivalent as representations of `K`: there is a
  `K`-equivariant linear bijection `X → Y`. (c) Hence, for finitely many admissible
  `(𝔤, K)`-modules `X_i` and integers `c_i` with `∑ c_i n_τ(X_i) = 0` for every `τ`, the
  sums `⊕_{c_i > 0} X_i^{c_i}` and `⊕_{c_i < 0} X_i^{−c_i}` are equivalent as
  representations of `K`; by (a) this holds whenever the `X_i` have finite length and
  `∑ c_i [X_i] = 0` in `grothendieckGroup R`. For an admissible Hilbert representation
  the statement applies to its Harish-Chandra module (D4.3), which is all of `V_K`
  (S2.3). Proof: an admissible `(𝔤, K)`-module is, as a `K`-module, the algebraic direct
  sum of its isotypic components `X(γ)`, and `X(γ)` is the direct sum of `n_γ(X)` copies of
  `γ`, finite-dimensional representations of the compact group `K` being completely
  reducible. A `K`-map sends `X(γ)` into `Y(γ)`, so an exact sequence
  `0 → X' → X → X'' → 0` gives exact sequences `0 → X'(γ) → X(γ) → X''(γ) → 0` of
  finite-dimensional spaces, and dimensions add: this is (a). In (b) both modules are
  `⊕_γ γ^{n_γ}`. In (c) the two sums are admissible with equal multiplicities.
  Inputs: D4.3, D9.1, S2.3. Source: Wallach 1988, 3.3.1–3.3.4, printed pp. 80–81 (the
  isotypic decomposition `V = ⊕_γ V(γ)` of a `(𝔤, K)`-module as an algebraic direct sum,
  admissibility as `dim V(γ) < ∞`, equivalently `dim Hom_K(W, V) < ∞` for every
  finite-dimensional `W`), for any real Lie group with a compact subgroup `K`, so no
  connectedness and no inner type enter; Lemmas 1.4.7–1.4.8, printed p. 28 (the
  isotypic components of a representation of a compact group, which split into
  irreducible subspaces of the class `γ`, and the invariant inner product); Knapp 1986,
  §VIII.2, printed p. 205 (the multiplicities `n_τ`).
- S8.2 `CharacterExpansionTraceStatement` (scope *connected real points*): let `χ` be a
  character of `A_G` and `π` an irreducible admissible Hilbert representation with
  central character `ω` on all of `Z(G)`, `ω|_{A_G} = χ⁻¹`. There are finitely many basic
  representations `π_j = π_{δ_j, ν_j}` and integers `a_j`, *one choice for all of the
  following*: (a) `[π] = ∑ a_j [π_j]` in `grothendieckGroup R` (classes of the
  Harish-Chandra modules, D4.3); (b) each `π_j` has the central character `ω` on `Z(G)`
  and the infinitesimal character of `π`; (c) for every `f ∈ C_c^∞(G, χ)` (traces over
  `⁰G`) and every `f ∈ C_c^∞(G)` (traces over `G`), `π(f)` and all `π_j(f)` are trace
  class and `tr π(f) = ∑ a_j tr π_j(f)`. These are the witnesses of S8.1 restricted to
  the block of `ω`. The trace form, basic representations `π_j` with central character
  `ω` on `Z(G)` and integers `a_j` chosen from `π` alone such that (c) holds, is the
  consequence obtained by forgetting (a) and the infinitesimal characters in (b); the
  items that cite S8.2 for the trace identity alone (§5.2, B12.2) use this consequence.
  Proof:
  S8.1 gives `[π] = ∑ n(δ,ν) [π_{δ,ν}]` with every term of the infinitesimal character of
  `π`. By S2.4 and S8.4 every irreducible and every basic representation has a central
  character on `Z(G)`, and all composition factors of a basic representation have its
  central character, so `R(G)` is the direct sum of its blocks `R(G)_ω` and each
  `[π_{δ,ν}]` lies in one block. The component of the identity in the block of `ω`
  keeps `[π]` and the terms with central character `ω`; these are the `π_j` and `a_j` of
  (a) and (b). (c) follows from (a) by S8.5. Inputs: S8.1; S2.4 and S8.4 (the blocks);
  S8.5 (traces are additive on `R(G)`); S5.3′ (`π(f)` is trace class, `π` being an
  arbitrary irreducible admissible Hilbert representation); S5.2 with S2.5 (the `π_j(f)`
  are trace class, the `π_j` being induced from irreducible unitary `δ_j`, for every
  complex `ν_j`); S1.5′ (from `C_c^∞(G)` to `C_c^∞(G, χ)`). Source: Clozel–Delorme 1990,
  §5.2, p. 212 (integral generation with equal infinitesimal characters, and traces of
  finite-length modules as `ℤ`-linear forms on `R(G)`); Kottwitz 1992, p. 657 (an
  expansion in standard characters with integer coefficients, for a regular
  infinitesimal character, used for the similitude group).
- S8.3 `BasicImaginaryTemperedStatement` (scope *connected real points*): for
  `IsBasicData P δ ν` (with `δ` irreducible, D7.2) and `ν` whose component in
  `𝔞^* ∩ 𝔞_G^⊥` is imaginary, `π_{δ,ν}` is the twist of a unitary basic representation by a positive character of `G` trivial on `⁰G`; it is unitary on
  `⁰G`, a finite orthogonal direct sum of irreducible representations tempered in the
  sense of D7.1 (on `⁰G`), each with the central character of `π_{δ,ν}` (S8.4), and for
  every `f` in `C_c^∞(G)` or `C_c^∞(G, χ)` its trace is the sum of the traces of the
  summands (a trace-class operator preserving each summand of a finite orthogonal
  decomposition has trace the sum of the traces of its restrictions). The summands
  depend only on `(δ, ν)`, not on `f`. Inputs: S1.4, S5.2, S5.4, S6.4, S8.4, S2.5.
  Source: Clozel–Delorme 1990, introduction, p. 194 (unitarity at imaginary `ν`) and
  §2.1, p. 198.
- S9.1 `InducedTraceHolomorphyStatement` (scope *inner type*): for every smooth
  `f ∈ C_c^∞(G)` (resp. `f ∈ C_c^∞(G, χ)`, with `ν` in the affine subspace of `𝔞_ℂ^*` on
  which `e^ν|_{A_G}` is the `A_G`-part of `χ⁻¹`, parametrized by `𝔞_ℂ^* ∩ 𝔞_G^⊥`), and
  every *irreducible unitary* Hilbert representation `σ` of `M`,
  `ν ↦ tr normalizedInduction P σ ν (f)` is entire. These are the inducing data of the
  basic representations (discrete series and nondegenerate limits of discrete series
  of `M`, irreducible and unitary on `M` in their given norms by D7.2), and of nothing
  else that the consumers use. No `K`-finiteness is assumed. No
  statement is made for other `σ`. *Proof (compact picture, no character of `M`).*
  Write `π_ν = normalizedInduction P σ ν`, induced from `P_A = MAN` (§2.5), which is
  `P` under inner type (S5.1′). (i) *Compact picture.* `P` contains a minimal parabolic
  subgroup, which is `kP_{min}k⁻¹` for some `k ∈ K` with `P_min ⊇ A₁N₁` (minimal
  parabolic subgroups are conjugate, and `G = K P_min`). So
  `G = K A₁N₁ k⁻¹ ⊆ K · kP_{min}k⁻¹ ⊆ K M A N` by S1.3. (On the actual real points
  of a connected reductive group scheme, the Library has `𝐏(ℝ) K' = 𝐆(ℝ)` and
  `𝐏(ℝ) ∩ K' = 𝐌(ℝ) ∩ K'` for the parabolic subgroup `𝐏` and the centralizer `𝐌` of a
  cocharacter and a chosen maximal compact `K'`:
  `IsConnectedReductive.hasLeviCompatibleDecomposition`. Using it here needs
  comparisons 1–3 of §3.4, paragraph *Levi-compatible decomposition on actual real
  points*: the topology, the cocharacter of `P`, and the prescribed `K`.) Every `g ∈ G` is
  `g = κ(g) μ(g) exp H_P(g) n` with `κ(g) ∈ K`, `μ(g) ∈ M`, `H_P(g) ∈ 𝔞`, `n ∈ N`. Here `H_P(g)` is unique and continuous
  in `g`, while `κ(g)` and `μ(g)` are unique up to `K ∩ M` (S5.1). All `π_ν` act on one
  Hilbert space `H`, the restrictions to `K` of the induced functions: `F : K → V^σ`
  with `F(km) = σ(m)⁻¹ F(k)` for `m ∈ K ∩ M`, with the norm of `L²(K, V^σ)` (S5.2). The
  action is
  `(π_ν(g)F)(k) = e^{-(ν+ρ_P)(H_P(g⁻¹k))} σ(μ(g⁻¹k))⁻¹ F(κ(g⁻¹k))`,
  independent of the choice of `κ` and `μ` by the `K ∩ M`-covariance of `F`. The factor
  `σ(μ(g⁻¹k))⁻¹` is the inducing representation on the `M`-component: for
  `G = SL₂(ℝ)` and `P = G` (`A = N = 1`, `M = G`), `κ(g⁻¹) = 1` and `μ(g⁻¹) = g⁻¹` give `(π_ν(g)F)(1) = σ(g)F(1)`.
  So `π_ν(g) = m_{ν,g} ∘ π_0(g)`, where `m_{ν,g}` is multiplication by the function
  `k ↦ e^{-ν(H_P(g⁻¹k))}` on `K`, and `π_0(g)` is unitary (S5.2: `σ` is unitary and
  `0` is imaginary). Hence `‖π_ν(g)‖ ≤ sup_{k ∈ K} e^{-Re ν(H_P(g⁻¹k))}`, which is
  bounded for `g` and `ν` in compact sets (`K` is compact and `H_P` continuous), and
  `⟨π_ν(g)F, F'⟩ = ∫_K e^{-ν(H_P(g⁻¹k))} ⟨(π_0(g)F)(k), F'(k)⟩ dk` is an entire function
  of `ν`. Integrating against `f`, `ν ↦ ⟨π_ν(f)F, F'⟩` is entire, and
  `‖π_ν(f)‖ ≤ ‖f‖_{L¹} sup_{g ∈ supp f} ‖π_ν(g)‖` is locally bounded in `ν`. (ii)
  *`K⁰`-types.* For `λ` in the unitary dual of the compact connected group `K⁰`, of
  degree `d_λ`, let `E_λ` be the `λ`-isotypic projection of `H` for `K⁰`. It does not
  depend on `ν`, since the `K`-action does not. By S5.2, `π_ν` is admissible with
  `n_τ ≤ C dim τ` for the `K`-types `τ`, and by the Frobenius reciprocity step of S2.5 the
  multiplicity of `λ` is at most `C [K : K⁰] d_λ`. So `dim E_λ H ≤ C [K : K⁰] d_λ²`,
  for every `ν`. (iii) *Trace class.* For `K⁰`, Knapp's Lemma 10.4 gives `z₁ ∈ Z(𝔨_ℂ)`
  acting on the `λ`-isotypic part by `d_λ²(1 + ‖λ_𝔷‖²) ≥ 1`. With Lemma 10.3, a power
  `z` of `z₁` acts on `E_λ H` by a scalar `χ_λ(z) ≥ 1` with
  `∑_λ d_λ⁴ χ_λ(z)⁻¹ < ∞`, which is (10.2). The operator `T_z = ∑_λ χ_λ(z)⁻¹ E_λ` is
  then trace class, with trace norm at most `C [K : K⁰] ∑_λ d_λ² χ_λ(z)⁻¹`, and it does
  not depend on `ν`. Let `zf` be obtained from `f` by right-invariant differentiation,
  again in `C_c^∞(G)`, resp. `C_c^∞(G, χ)` (`A_G` is central). Then
  `π_ν(z) π_ν(f) = π_ν(zf)` on `H`, the vectors `π_ν(f)F` being smooth. On smooth
  vectors `E_λ` commutes with the action of `𝔨`, so
  `E_λ π_ν(zf) = χ_λ(z) E_λ π_ν(f)`, the computation behind Knapp's (10.1). Summing over
  `λ`, `π_ν(f) = T_z π_ν(zf)`. So `π_ν(f)` is trace class for every `ν`, with
  `‖π_ν(f)‖₁ ≤ ‖T_z‖₁ ‖π_ν(zf)‖`. Trace class at each `ν` is also given by S5.2 with
  S2.5. The factorization adds that one `z` and one `T_z` serve for all `ν`. Knapp's
  (10.1) bounds the matrix entries of `π(f)` with both indices in one `E_λ H`; it
  controls the diagonal blocks `E_λ π(f) E_λ` and is used here only for them. (iv)
  *Holomorphy.* Computing the trace in an orthonormal basis adapted to the `E_λ`,
  `tr π_ν(f) = ∑_λ χ_λ(z)⁻¹ tr(E_λ π_ν(zf) E_λ)`. The `λ`-term is a finite sum of
  matrix coefficients of `π_ν(zf)` in a basis of `E_λ H` that does not depend on `ν`,
  hence entire by (i) applied to `zf`. It is bounded by
  `C [K : K⁰] d_λ² χ_λ(z)⁻¹ ‖π_ν(zf)‖`. These bounds are summable, uniformly for `ν` in a
  compact set, since `‖π_ν(zf)‖` is locally bounded by (i). So the series converges
  locally uniformly, and its sum is entire (Weierstrass). No distribution character of
  `σ` is used, so neither local integrability of characters on `M` nor any hypothesis on
  `M` beyond S5.2 is needed, and the full smooth test-function space of the Harris
  premise is covered. The covariant case is the same computation with the integrals
  over `G/A_G` and `ν` in the affine subspace above (S1.5′). Inputs: S1.3, S5.1, S5.1′,
  S5.2, S2.5, S1.5′. Source: Knapp 1986, §VII.1, (7.3a) and the action displayed after
  it, p. 169 (the compact picture: the space does not depend on `ν`, and the action
  contains `σ(μ(g⁻¹k))⁻¹`); proof of Theorem 10.2, (10.1)–(10.2), and Lemmas 10.3–10.4,
  pp. 334–335 (the element of `Z(𝔨_ℂ)` and the summability (10.2), for a compact
  connected group, here `K⁰`); Clozel–Delorme 1990, §1.3, p. 198 (the compact models
  `I_M^G(δ)^∞` and `I_M^G(δ)^2`). Knapp's induced character formula, §X.3, (10.20)–(10.23), pp. 347–349, is
  not the route: it assumes that the character of the inducing representation is a
  locally integrable function, for connected linear semisimple groups (§X.3, p. 347).
  Clozel–Delorme 1990, Theorem 1, p. 195, and §5.1, pp. 211–212, are not inputs: they
  concern `C_c^∞(G, K)` only.

### WP10. `(𝔤, K)`-cohomology, invariant Paley–Wiener theorem, pseudo-coefficients, Euler–Poincaré functions

- D10.1 `cohomologyWithCoefficients R π ξ q` (the Library's `tensorCohomology` of
  `R.harishChandraPair`), `eulerPoincare` — `Cohomology`. Inputs: D1.5, D4.3,
  `Langlands.Archimedean.HarishChandraPair.tensorCohomology`. Source: Borel–Wallach 2000,
  I.5, pp. 16–18. For a non-compact centre the cohomology used is that of
  `(⁰𝔤_ℂ, K')` on `⁰G` (§5), for closed `K'` with `K⁰ ⊆ K' ⊆ K`.
- S1.9′ `HarrisCohomologyBridgeStatement` — `Bridge.HarrisSimilitude`: for the
  similitude group, `P` with central character `χ⁻¹` and `ξ` with central character
  `χ`, the Library's `relativeCohomology D C ρ P i` is isomorphic to the cohomology of
  D10.1 of `(⁰𝔤_ℂ, K_∞ ∩ K)` with coefficients in `P|_{⁰G} ⊗ ξ|_{⁰G}` (§5). Inputs:
  D10.1, S1.4, S1.9. Source: Borel–Wallach 2000, I.5.1, p. 16 (relative cohomology for
  pairs with disconnected `K`); Clozel–Delorme 1985, remark on p. 387.
- S10.1 `WignerLemmaStatement` (scope *inner type*): let `π` have an infinitesimal
  character and a central character `ω_π`, `ξ` be irreducible finite-dimensional with
  central character `ω_ξ`, and `K'` be closed with `K⁰ ⊆ K' ⊆ K`. Then
  `H^*(𝔤, K'; π ⊗ ξ) = 0` unless (i) `π` has the infinitesimal character of `ξ^∨` and
  (ii) `ω_π ω_ξ = 1` on `Z(G) ∩ K'`, the central elements in the compact group of the
  pair. On the slice, `H^*(⁰𝔤, K'; π|_{⁰G} ⊗ ξ|_{⁰G}) = 0` unless (i) holds for `⁰𝔤` and
  `ω_π ω_ξ = 1` on `Z(⁰G) ∩ K'`. No condition on central elements outside `K'` follows.
  For `GL₁(ℝ)`, `⁰G = K = {±1}`, `K' = {1}`, `π = sgn` and `ξ = 1`: the slice Lie algebra
  is `0` and `H⁰(0, {1}; sgn) = ℂ`, although the central characters differ at `-1`; for
  `K' = {±1}` condition (ii) applies at `-1`, and the cohomology vanishes. Inputs:
  D10.1, S2.4. Source: Borel–Wallach 2000, 0.2.7, p. 4 (the central character on the
  subgroup of the compact group that is central and acts trivially on the Lie algebra),
  I.4.1–4.2, p. 15, and I.5.3, p. 17 (which uses that subgroup); for `K'`, the
  invariants of I.5.1 (4), p. 16, of the cohomology for `K⁰`.
- S10.2 `DiscreteSeriesCohomologyStatement` (scope *inner type*). The statement is made
  on the compact-centre slice: let `π` be a discrete series of `G` modulo `A_G`
  (irreducible, with `IsDiscreteSeries`, S6.5) with `A_G`-character `χ⁻¹` (so `π|_{⁰G}` is a discrete series of `⁰G`, S6.5), `ξ`
  irreducible finite-dimensional with `A_G`-character `χ`, and `K⁰ ⊆ K' ⊆ K` closed; write
  `V = π|_{⁰G} ⊗ ξ|_{⁰G}` and `q₀ = dim(⁰G/K)/2`. (i) *Concentration*:
  `H^q(⁰𝔤, K'; V) = 0` for `q ≠ q₀`. This is for the pair of `⁰G`, whose identity
  component has compact centre, as Borel–Wallach 2000, II.5.4, p. 41, requires; the full
  pair `(𝔤, K')` of `G` does not satisfy it: for `GL₁(ℂ)`, `π = ξ = 1`,
  `(Lie(GL₁(ℂ))_ℂ, U(1))` has one-dimensional cohomology in degrees `0` and `1` from the
  radial direction, the factor `Λ(𝔞_G^*)` of §5. (ii) For connected `⁰G` and `π` with the
  infinitesimal character of `ξ^∨`, `H^{q₀}(⁰𝔤, K⁰; V)` is one-dimensional
  (Borel–Wallach 2000, II.5.3–5.4, p. 41; the proof of II.5.3 (b) uses the lowest
  `K`-type of II.5.2, p. 40, S6.6). (iii) *Component invariants*, in general:
  `H^q(⁰𝔤, K'; V) = H^q(⁰𝔤, K⁰; V)^{K'/K⁰}`, with `k ∈ K'` acting on the standard complex
  `Hom_{K⁰}(Λ^q(⁰𝔤/𝔨)_ℂ, V)` by `c ↦ (π(k) ⊗ ξ(k)) ∘ c ∘ Λ^q Ad(k)⁻¹` (Borel–Wallach
  2000, I.5.1 (4), p. 16). (iv) *Orbit count, under hypotheses*: if `ξ` stays irreducible
  on the identity component `⁰G⁰` and `π|_{⁰G⁰} = ⊕_j π_j` is a sum of pairwise
  non-isomorphic discrete series, then each `H^{q₀}(⁰𝔤, K⁰; π_j ⊗ ξ)` has dimension at
  most one (Borel–Wallach 2000, II.5.5–5.7, p. 42; 5.7 assumes `ξ` irreducible on the
  identity component). The action of (iii) permutes these lines as `K'` permutes the
  `π_j`, and the dimension of `H^{q₀}(⁰𝔤, K'; V)` is the number of orbits of lines on
  which the stabilizer acts trivially. Without the hypotheses there is no such count:
  for the group `S₃` of permutation matrices (with transpose, `K = S₃`, Lie algebra `0`,
  of inner type), `π` the two-dimensional irreducible representation and `ξ = π^∨`,
  `π|_{G⁰}` is two copies of the trivial representation, and each `H⁰(𝔤, K⁰; π_j ⊗ ξ) = ξ`
  is two-dimensional. Inputs: D10.1, D7.1, S1.4, D1.8, S6.1, S1.5, S6.5, S6.6, S10.1.
  Source: as stated in (i)–(iv).
- S10.2′ `HarrisPacketCohomologyCountStatement` — `Bridge.HarrisSimilitude`: for the
  similitude group and a member of the packet of `ξ`, the dimension in degree `n - 1` of
  the cohomology of `(⁰𝔤_ℂ, K_∞ ∩ K)` (S1.9′) is
  `Langlands.Shimura.KottwitzReal.componentCount σ`. This is a separate instance
  calculation, not a consequence of a general orbit count: Kottwitz 1992, §3, Lemma 3.2
  and its proof, pp. 658–659, computes it through `K_∞ / Z(ℝ)` and the decomposition of
  the restriction to the identity component into pairwise non-isomorphic summands, and
  this is the computation behind the Library's `HarrisPacketCohomologyStatement`. The
  bridge uses S10.2 (i) and (iii) for the general shape and Kottwitz's calculation for
  the number. Inputs: S10.2, S1.9, S1.9′. Source: Kottwitz 1992, §3, Lemma 3.2 and the
  count `N`, pp. 658–659.
- S10.3 `TemperedCohomologyVanishingStatement` (scope *inner type*), on the
  compact-centre slice and for every closed `K'` with `K⁰ ⊆ K' ⊆ K`: let `π` be an
  irreducible admissible representation of `G`, tempered in the sense of D7.1, with
  `A_G`-character `χ⁻¹`, and `ξ` an irreducible *finite-dimensional* representation with
  `A_G`-character `χ`. Write `V = π|_{⁰G} ⊗ ξ|_{⁰G}`, `L = (⁰G)⁰` (connected, compact
  centre, maximal compact subgroup `K⁰`), `q₀ = q₀(L)` and `l₀ = l₀(L)`. Then
  `H^q(⁰𝔤, K'; V) = 0` for `q ∉ [q₀, q₀ + l₀]`, and `H^*(⁰𝔤, K'; V) = 0` unless some
  irreducible summand of `π|_L` is a fundamental principal series of `L`. Route.
  (1) `π|_{⁰G}` is irreducible (S1.4: `A_G` acts by scalars), and its restriction to `L`
  is a finite direct sum `⊕_j π_j` of irreducible admissible `(⁰𝔤, K⁰)`-modules
  (Borel–Wallach 2000, II.5.5–5.6, p. 42, for the open normal subgroup `L` of `⁰G`), each
  tempered for `L` (the coefficients of `π` on the cosets of `L`, introduction to WP7).
  `ξ|_L` is a finite direct sum `⊕_k ξ_k` of irreducible finite-dimensional
  representations (`L` is connected reductive with compact centre). (2) For the maximal
  compact pair `(⁰𝔤, K⁰)` of the connected group `L`, Borel–Wallach 2000, III.5.2 (iii),
  p. 69 (from III.5.1 and the setting of III.1.1, p. 59), gives
  `H^q(⁰𝔤, K⁰; π_j ⊗ ξ_k) = 0` for `q ∉ [q₀, q₀ + l₀]`, and for all `q` unless `π_j` is a
  fundamental principal series; so `H^q(⁰𝔤, K⁰; V) = ⊕_{j,k} H^q(⁰𝔤, K⁰; π_j ⊗ ξ_k)`
  vanishes in the same degrees. (3) `H^q(⁰𝔤, K'; V) = H^q(⁰𝔤, K⁰; V)^{K'/K⁰}` for the
  action of S10.2 (iii) (Borel–Wallach 2000, I.5.1 (4), p. 16), a subspace of the group
  in (2). Vanishing for the pair with `K` alone gives nothing for a smaller `K'`, since
  each cohomology is recovered from its own component-group invariants; the route
  therefore goes through `K⁰`. Inputs: D10.1, D7.1, S1.4, D1.8, S10.1, S10.2. Source: as
  stated in (1)–(3).
- S10.3′ `InvariantPaleyWienerStatement` (scope *connected real points*) —
  `InvariantPaleyWienerStatement`. Fix `K = R.maximalCompact`, a minimal parabolic
  `P_m = M_m A_m N_m` and the standard cuspidal parabolics `P_i = M_i A_i N_i`
  containing `P_m`, with their Langlands decompositions for the chosen Cartan
  involution `θ`. Put `𝔞_i = Lie(A_i)` and `𝔞_m = Lie(A_m)`. Fix a symmetric
  `Ad(G)`-invariant, `θ`-invariant real bilinear form `B` on `𝔤`, positive definite
  on `𝔭` and negative definite on `𝔨`. The scalar product
  `⟨X,Y⟩ = −B(X, θY)` gives the norm on `𝔤` and its restrictions to `𝔞_m` and
  each `𝔞_i`. For `r > 0`, let `B_r(𝔞)` denote the closed ball about zero of
  radius `r` in the indicated subspace. The scalar space `PW_r(𝔞_i)` consists
  of the Fourier–Laplace transforms
  `ν ↦ ∫_{𝔞_i} u(X) exp(ν(X)) dX` of complex smooth `u` supported in `B_r(𝔞_i)`,
  where `dX` is Lebesgue measure and `ν ∈ (𝔞_i)_ℂ^*`. Equivalently, its members
  are the entire `F` for which
  `sup_ν (1 + ‖ν‖)^N exp(−r‖Re ν‖) |F(ν)| < ∞` for every `N ∈ ℕ`, with the dual
  norms.

  For each `P_i`, the spectral variables are the equivalence classes of fine
  inducing representations `δ` of `M_i` and the arbitrary complex exponents
  `ν ∈ (𝔞_i)_ℂ^*`. These are `IsFineBasicData` (D7.2), the family indexed by
  `(M_i)^L` in Clozel–Delorme 1990, p. 194. The D6.2 right covariance by
  `δ(m)⁻¹ exp(−(ν + ρ_{P_i})(log a))` and left translation give the normalized
  induction `π_{δ,ν}` of their §1.3, p. 198.

  For a family `F_i(δ, ν) ∈ ℂ` on these variables and the same fixed `r > 0`, the
  following are equivalent.

  (a) There exists a bi-`K`-finite `f ∈ C_c^∞(G)` supported in
  `K exp(B_r(𝔞_m)) K` such that `F_i(δ, ν) = tr π_{δ,ν}(f)` for all `i`, `δ` and `ν`.
  The traces are of the ordinary integrated operators (D5.1 with `H = G`),
  for a fixed Haar measure on `G`.

  (b) The family has all four of the following properties.

  1. For each `i`, only finitely many classes `δ` have `F_i(δ, ·)` nonzero.
  2. For every `i` and `δ`, `F_i(δ, ·) ∈ PW_r(𝔞_i)`.
  3. If an element of `K` transports `(M_i, A_i, δ, ν)` to
     `(M_j, A_j, δ', ν')`, then `F_i(δ, ν) = F_j(δ', ν')`. Transport of the
     representation is up to equivalence, and that of the form is dual to
     conjugation on the split Lie algebra. In particular, `F_i(wδ, wν) =
     F_i(δ, ν)` for `w ∈ N_K(A_i)/Z_K(A_i)`.
  4. For `P_i ⊆ P_j`, set `A_i^j = A_i ∩ M_j`, so that
     `A_i = A_j × A_i^j` and `𝔞_i = 𝔞_j ⊕ Lie(A_i^j)`. Let `δ_i` and
     `δ_j^1, …, δ_j^T` be fine inducing data satisfying the decomposition (★).

     `Ind_{P_i∩M_j}^{M_j}(δ_i ⊗ e^0 ⊗ 1) ≅ ⊕_{l=1}^T δ_j^l`.

     Here the induction is normalized inside `M_j`, with
     `P_i ∩ M_j = M_i A_i^j (N_i ∩ M_j)`, and the finite sum counts
     multiplicities. For every `ν ∈ (𝔞_j)_ℂ^*`, let `ν̃ ∈ (𝔞_i)_ℂ^*` extend `ν`
     by zero on `Lie(A_i^j)`. Then `F_i(δ_i, ν̃) = ∑_{l=1}^T F_j(δ_j^l, ν)`.
     The decomposition in `M_j` gives the corresponding relation in `G` by
     induction in stages.

  The hypothesis is `G = 𝐆(ℝ)` for a connected reductive algebraic group `𝐆`
  over `ℝ`, as in §1.7. The centre may be noncompact. Clozel–Delorme also
  explain passage to connected linear reductive Lie groups by finite central
  quotients (p. 195).

  In (a) ⇒ (b), the compact picture in S5.2 gives the finitely many `K`-types
  that enter a trace of a bi-`K`-finite `f`. Finiteness in `δ` uses
  Harish-Chandra's finiteness of discrete series containing a given compact
  type and the affiliation of fine limits to discrete series. S9.1 gives
  entire dependence even for general smooth compactly supported `f`. For
  the radius bound, Clozel–Delorme 1984, §2.1, p. 432, use Casselman's
  embedding of the inducing Harish-Chandra module into a single minimal
  principal series of `M_i`. The stronger embedding input follows from
  Wallach 1988, Proposition 4.2.3, p. 113, and the filtration of the induced
  module described in the route to S5.3. The first filtration term with
  nonzero intersection with the irreducible image contains the image.
  Since the preceding term has zero intersection with it, the image embeds
  into the principal series quotient.
  Induction in stages and the compact picture (S5.2) then realize the trace
  coefficients inside the minimal principal series of `G`. In the
  decomposition `𝔞_m = 𝔞_i ⊕ Lie(A_m ∩ M_i)`, the exponent in that series is
  `ν_1 + ν`, with `ν_1` fixed on `Lie(A_m ∩ M_i)` and both forms extended by
  zero on the other summand. Lemma 3 of Clozel–Delorme 1984, p. 433, restricts
  the scalar Paley–Wiener coefficients along this translated inclusion
  and preserves `r`.
  Transport gives (b)(iii), and induction in stages and trace additivity
  (S8.5) give (b)(iv).
  For (b) ⇒ (a), the tempered classification supplies the fine data (S6.2)
  and finite tempered decomposition (S5.4). Clozel–Delorme 1990, §2.1–2.2,
  pp. 198–203, use the Knapp–Zuckerman and Shelstad classifications, affiliation
  to discrete series and the associated `R`-groups, and §2.3, p. 203, uses the
  orbits of minimal `K`-types. Section 3, pp. 203–206, glues scalar
  Paley–Wiener functions along the corresponding subspaces using Appendix C,
  pp. 217–224. It lifts functions on the minimal `K`-types using Clozel–Delorme
  1984, Proposition 1, p. 429, and inducts on their length as in 1984, §2.3,
  p. 435. Appendix D, pp. 224–226, corrects the lemma from Part I used in
  the lifting argument. The exact support radius uses Cowling 1986,
  pp. 403–404, as cited in Clozel–Delorme 1990, p. 206.
  The statement uses D1.1–D1.2, D5.1, D6.1, D6.1′, D6.2 and D7.2.
  The proof uses S5.2, S5.4, S6.2, S8.5 and S9.1 from the design, together with
  the minimal principal series embedding above.
  Clozel–Delorme 1990, pp. 193–195, specify the scope, spaces and relation (★)
  and state Theorem 1. Clozel–Delorme 1984, §1.5–1.6, p. 431, specify the scalar
  space and norm. Theorem 1′ of Clozel–Delorme 1990, §5.1, pp. 211–212, gives
  a formulation on tempered characters with a saturated finite set of
  `K`-types.
- S10.4 `PseudoCoefficientStatement` (scope *connected real points*): for a discrete
  series `δ₀` of `G` modulo `A_G` (an irreducible Hilbert representation of `G` with
  `IsDiscreteSeries`, S6.5), with `A_G`-character `χ⁻¹`, there is a bi-`K`-finite
  `f ∈ C_c^∞(G, χ)` with `tr δ₀(f) = 1` and `tr π_{δ,ν}(f) = 0` for every basic
  `π_{δ,ν}` (`IsBasicData`, D7.2, so `δ` is irreducible) with `A_G`-character `χ⁻¹`
  not equivalent to `δ₀`.
  Inputs: D7.2, D9.1, S10.3′, S9.1, S6.2′, S8.1, S1.5′. Route.
  (1) *The fine family for S10.3′.* `F_G(δ, ν) = φ(ν)` for `δ` in the `K`-orbit of
  `δ₀|_{⁰G}`, with `φ` a Paley–Wiener function on `𝔞_{G,ℂ}^*` equal to `1` at the
  exponent of `χ⁻¹`, and `F_i = 0` at every other fine datum, in particular at every
  `P_i ≠ G`. Conditions (b)(i)–(iii) are clear. The relations (b)(iv) hold because a
  discrete series never occurs on the right of (★) for a proper inclusion
  (Langlands' disjointness theorem, as in the proof of the Corollary, p. 213).
  S10.3′ gives a bi-`K`-finite `f₀ ∈ C_c^∞(G)` with `tr π_{δ,ν}(f₀) = F_i(δ, ν)`
  for every fine datum.
  (2) *Averaging.* `f = f₀^χ ∈ C_c^∞(G, χ)` (S1.5′) has `tr π(f) = Θ_π(f₀)` for every
  `π` with `A_G`-character `χ⁻¹`. A fine basic `π_{δ,ν}` with that character and
  `F ≠ 0` is `δ₀` itself, and `tr δ₀(f) = φ` at the exponent of `χ⁻¹`, which is `1`.
  (3) *Transfer to all basic data.* For `IsBasicData P δ ν`, S6.2′ gives fine data with
  `π_{δ,ν} ≅ π_{δ',ν'}` and equal traces. If `π_{δ,ν}` is not equivalent to `δ₀`, neither
  is `π_{δ',ν'}`, so `tr π_{δ,ν}(f) = 0`. Overlap: the Library's
  `Langlands.Shimura.KottwitzReal.HarrisDiscreteSeriesPseudoCoefficientStatement`
  (module `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`) is the Harris instance.
  It fixes a character `χ` of the whole centre `Z(G)` and a discrete series `P₀` with
  central character `χ⁻¹`. It asks for `f : TestFunction σ χ`, covariant only under the
  positive real scalars, which is left `K_∞`-finite (`IsLeftCompactFinite`) and has
  trace `1` on `P₀` and `0` on every other tempered `RealRepresentation` with central
  character `χ⁻¹`. Such a representation is irreducible (its field `irreducible`) and
  tempered in the slice sense of D7.1. Through S1.9 (`TestFunction σ χ` is
  `C_c^∞(G, χ|_{A_G})`, `HasTrace` is the slice trace), S10.4 for the `A_G`-character
  `χ⁻¹|_{A_G}` gives `f`. By S6.2 (b) every such tempered representation is a basic
  representation, so (3) gives trace `0` unless it is equivalent to `P₀`. Fixing the
  character on all of `Z(G)` only shrinks the family on which vanishing is asked.
  Bi-`K`-finiteness gives left `K_∞`-finiteness: `K_∞ = A_G(ℝ)⁰ · (K_∞ ∩ K)` (S1.9),
  the left translates of `f` by `K_∞ ∩ K ⊆ K` span a finite-dimensional space, and
  `A_G(ℝ)⁰` multiplies `f` by scalars. The Library also has a conditional route to the
  same statement: `Langlands.Shimura.KottwitzReal.harrisDiscreteSeriesPseudoCoefficientReduction`
  (module `Langlands.Shimura.PEL.HarrisDiscreteSeriesPseudoCoefficientReduction`,
  checked at `48659691…`) derives it from `HarrisDiscreteSeriesTraceIsolationStatement`
  (a trace `c` of a left `K_∞`-finite function on `P₀` is also the trace of one that
  vanishes on every inequivalent tempered representation) and
  `HarrisCharacterNonvanishingStatement` (every representation with central character
  `χ⁻¹` has a left `K_∞`-finite function with non-zero trace), by rescaling. S10.4 gives
  the statement directly, so the design does not need that reduction or its two inputs.
  Source: Clozel–Delorme 1990, p. 194 (the family
  `(M_i)^L`) and the Corollary of §5.2 with its proof, p. 213;
  Clozel–Delorme 1985, Proposition 1.1, p. 385.
- S10.5 `EulerPoincareFunctionStatement` (scope *connected real points*): for an
  irreducible finite-dimensional `ξ` with central character `ω_ξ` on `Z(G)`,
  `χ = ω_ξ|_{A_G}`, and closed `K'` with `K⁰ ⊆ K' ⊆ K`, there is a bi-`K`-finite
  `f_ξ ∈ C_c^∞(G, χ)` with `tr π(f_ξ) = ep(⁰𝔤_ℂ, K'; π ⊗ ξ)` for every admissible `π` of
  finite length with `A_G`-character `χ⁻¹`. Inputs: D7.2, D10.1, S10.1, S10.3′, S10.4, S6.2′,
  S8.1, S8.5, S5.2, S5.5, S2.4, S2.4′, S1.5′. Route, for `L(π) = ep(⁰𝔤_ℂ, K'; π ⊗ ξ)` on finite-length modules with
  `A_G`-character `χ⁻¹`; this is the proof of Clozel–Delorme 1990, Theorem 3, p. 214,
  with `K'` in place of `𝔨`:
  (1) *Standard complex and component action.* `H^*(⁰𝔤, K'; V)` is the cohomology of
  `C^q = Hom_{K'}(Λ^q(⁰𝔤/𝔨)_ℂ, V)`, and `H^*(⁰𝔤, K'; V) = H^*(⁰𝔤, K⁰; V)^{K'/K⁰}` for
  the action of S10.2 (Borel–Wallach 2000, I.5.1 and (4), p. 16). For admissible `V` the
  `C^q` are finite-dimensional, so
  `L(π) = ∑_q (-1)^q dim Hom_{K'}(Λ^q(⁰𝔤/𝔨)_ℂ ⊗ ξ^∨, π)` depends only on the `K'`-types
  of `π`. `L` is *not* a function of `ep(⁰𝔤, 𝔨; π ⊗ ξ)`: for the compact-centre slice
  `{±1}` of `GL₁(ℝ)`, trivial `ξ` and `K' = {±1}`, the trivial and the sign
  representation both have `ep(⁰𝔤, 𝔨; ·) = 1` but `L = 1`, resp. `0`.
  (2) *Additivity* on `R(G)`, from the long exact sequence of `(⁰𝔤, K')`-cohomology (as
  on p. 214 for `(𝔤, 𝔨)`).
  (3) *Wigner's lemma* (S10.1; Borel–Wallach 2000, I.4.1–4.2, p. 15, for `K⁰`, passing
  to `K'/K⁰`-invariants by (1)), for modules *with an infinitesimal character*, in
  particular irreducible ones (S2.4): if `π` has an infinitesimal character other than
  that of `ξ^∨`, then `L(π) = 0`. The hypothesis is needed. For `G = K' = U(1)`, trivial
  `ξ` and `π = 1 ⊕ (z ↦ z)`, the two summands have different infinitesimal characters
  and `L(π) = dim π^{U(1)} = 1`. For an arbitrary `π` of finite length, (2) gives
  `L(π) = ∑_i L(π_i)` over its irreducible composition factors `π_i`, and (3) applies to
  each `π_i`.
  (4) *Discreteness, on the fixed-character slice.* `L` is defined only on
  representations with `A_G`-character `χ⁻¹`. Since `A_G ⊆ A` is central and acts
  trivially on `δ`, `π_{δ,ν}` has `A_G`-character `e^{ν|_{𝔞_G}}`. So `ν` varies in the
  affine slice `S_χ = {ν ∈ 𝔞_ℂ^* : ν|_{𝔞_G} = ν_χ}`, where `e^{ν_χ} = χ⁻¹` on `A_G`.
  On all of `Z(G)` the central character is `z ↦ ω_δ(m(z)) exp(ν(log a(z)))` (S8.4),
  with `a(z) ∈ A_G(ℝ)⁰`, so it is the same at every `ν ∈ S_χ`.
  For a proper cuspidal parabolic, `𝔞 ⊋ 𝔞_G`, so `S_χ` has positive dimension
  `dim 𝔞 − dim 𝔞_G`. The `K'`-types of `π_{δ,ν}` do not depend on `ν` (S5.2: those of
  `ind_{K∩M}^K δ`, restricted to `K'`), so by (1) `L(π_{δ,ν})` is constant on `S_χ`.
  `π_{δ,ν}` has the infinitesimal character `Λ_δ + ν` (S5.5), which equals that of
  `ξ^∨` only if `Λ_δ + ν ∈ W Λ_{ξ^∨}`. By S5.5 that happens for at most `|W|` values of
  `ν`, a proper subset of `S_χ`. At every other `ν ∈ S_χ`, `L(π_{δ,ν}) = 0` by (3),
  hence on all of `S_χ`. For `GL₂(ℝ)`, `χ = 1` and the minimal parabolic, `S_χ` is the
  line of exponents `(s, −s)`. Adding the exponent of `|det|` leaves `S_χ`, which is why
  the slice is needed.
  (5) *Finiteness*, by (3) and S2.4′ for `G` itself: only finitely many irreducible
  `(𝔤, K)`-modules of `G` have the infinitesimal character of `ξ^∨`. Restricted to the
  data at `P = G`, where `δ ↦ δ ⊗ e^{ν_χ}` is injective, only finitely many `δ` have
  `L(δ ⊗ e^{ν_χ}) ≠ 0`. Clozel–Delorme 1990, Lemma 6 (1), p. 212, is the same
  finiteness for a compact centre and is not used.
  (6) *The fine family for S10.3′.* Clozel–Delorme 1990, Proposition 4, p. 212, gives
  `f` for a compact centre. For `G = 𝐆(ℝ)` with non-compact centre, S10.3′
  is applied to the fine family of D7.2. Take `F_i = 0` for `P_i ≠ G` and
  `F_G(δ, ν) = φ(ν) L(δ ⊗ e^{ν_χ})`, with `e^{ν_χ} = χ⁻¹` on `A_G` and `φ` the
  Paley–Wiener factor of S10.4 (`φ(ν_χ) = 1`). (b)(i) holds by (3) and (5): only
  finitely many `δ` have an infinitesimal character matching `ξ^∨`. (b)(ii) holds since
  `F_G` is `φ` times a constant in `ν`. (b)(iii) holds because `L` depends only on the
  equivalence class, and `K`-conjugate data give equivalent representations. For
  (b)(iv), a relation (★) between `P_i ⊂ P_j` has `F_i = 0` on the left. Its right side
  is `0` if `P_j ≠ G`. If `P_j = G` it is `∑_l L(δ^l ⊗ e^{ν_χ}) = L(π_{δ_i, ν_χ})`, by
  (2) applied to (★), and this vanishes by (4). S10.3′ gives a bi-`K`-finite
  `f₀ ∈ C_c^∞(G)` with `tr π_{δ,ν}(f₀) = F_i(δ, ν)` on the fine family. Averaging
  gives `f_ξ = f₀^χ ∈ C_c^∞(G, χ)` (S1.5′; Clozel–Delorme 1985, remark on p. 387), with
  `tr π(f_ξ) = Θ_π(f₀)` for `π` with `A_G`-character `χ⁻¹`.
  (7) *Transfer of the identity.* For fine `π_{δ,ν}` with `A_G`-character `χ⁻¹`,
  `tr π_{δ,ν}(f_ξ) = L(π_{δ,ν})`: both sides are `0` for `P ≠ G` by (4), and equal
  `L(δ ⊗ e^{ν_χ})` for `P = G`. For `IsBasicData` the same holds through S6.2′, since
  equivalent representations have equal traces and equal `L`. For an admissible `π` of
  finite length with `A_G`-character `χ⁻¹`, every composition factor `π_k` is
  irreducible, with that character and an infinitesimal character. S8.1 writes
  `[π_k] = ∑ n_j [π_{δ_j,ν_j}]` with fine basic representations of the same
  infinitesimal character, hence the same `A_G`-character (the infinitesimal character
  determines the differential of the character of the connected group `A_G`). Then
  `tr π(f_ξ) = ∑_k ∑_j n_j tr π_{δ_j,ν_j}(f_ξ) = ∑_k ∑_j n_j L(π_{δ_j,ν_j}) = ∑_k L(π_k) = L(π)`,
  by S8.5 (traces depend only on the class in `grothendieckGroup R`) and by (2).
  For `K' = K⁰` (cohomology relative to `𝔨`) the statement is Clozel–Delorme 1985,
  Theorem 1.2 (ii), p. 385, and Clozel–Delorme 1990, Theorem 3, p. 213; both are stated
  for `ep(𝔤, 𝔨; ·)` only.
  Source: as stated in (1)–(6).
- S10.5′ `EulerPoincareOrbitalStatement` (scope: `G = 𝐆(ℝ)` the real points of a connected
  reductive group, `R.IsConnectedRealPoints`, connected as a topological space, with
  `⁰G = G`; it contains `U(p,q)`): let `K = R.maximalCompact`, `𝔭 = 𝔤/𝔨`, `F` a
  finite-dimensional continuous representation of `G`, `μ` a Haar measure on `G` and `W`
  a neighbourhood of `K`. There is a bi-`K`-finite `f ∈ C_c^∞(G)`, with support in `W`,
  such that simultaneously:
  (i) `tr π(f) = ep(𝔤, K; π ⊗ F) = ∑_i (-1)^i dim H^i(𝔤, K; π ⊗ F)` for every admissible
  `π` of finite length;
  (ii) at every regular `γ` (D13.1) that is not elliptic regular (D13.2), the orbital
  integral `orbitalIntegralOn` (D13.3) of `f` is `0`, for all orbital measure data;
  (iii) at every elliptic regular `γ`, `m · O_γ(f) = tr F(γ)` for all orbital measure
  data whose centralizer measure has total mass `m`; so the value is `tr F(γ)` for the
  measure of mass one.
  For `K' = K` and connected real points with compact centre, (i) is S10.5, which is
  proved by another route (Clozel–Delorme); S10.5′ adds the support condition and the
  orbital integrals, which S11.7 uses for `U(p,q)`. For compact `G` the function
  `tr F / μ(G)` has (i)–(iii) (Schur orthogonality; S11.7, route of (a)). Clauses (ii) and
  (iii) are also the instance `φ = tr F · det(1 − Ad | 𝔭)` of S10.5″. Inputs: D10.1,
  D13.1, D13.2, D13.3, S11.0. Route, with `μ_F = tr F(k) · det(1 − Ad(k) | 𝔭) dk` on `K`
  (`dk` of mass one) and `f = (μ_F)_α` (S11.0), `α̂(χ_{F^∨}) = 1`:
  (i) is Labesse 1991, Proposition 12 and its proof, pp. 615–616, for the identity
  automorphism (groups of Harish-Chandra's class, not necessarily connected, cohomology
  relative to `K`; real points of connected groups are of inner type,
  `connectedRealPointsInnerType`), with Labesse's coefficient `E = F^∨`; Proposition 4,
  p. 611, is the regularization. The support condition is (M3).
  (ii), (iii) are Clozel–Labesse 2011 (Clay Math. Proc. 13, pp. 107–115), Lemma 3.2 and
  Proposition 3.3, pp. 111–112, with `θ = 1`, for the real points of a connected reductive
  group over `ℝ` and irreducible `F`, with no connectedness of centralizers;
  Clozel–Labesse 1999, Théorème A.1.1, p. 121, is the earlier form, for trivial
  coefficients and connected stable centralizers. Derived steps. Reduction to irreducible
  `F`: (i)–(iii) are additive in `F` by the long exact cohomology sequence of finite-dimensional
  spaces and the identity `tr F(γ) = tr F₁(γ) + tr F₂(γ)`. For each composition factor `F_i`,
  choose the multiplier for `f_i` with `α̂(χ_{F_i^∨}) = 1`. The sum `f = ∑_i f_i` is again
  bi-`K`-finite with support in `W` and satisfies (i)–(iii).
  For `G = 𝐆(ℝ)`, `D_ℓ(γ) ≠ 0` exactly when `γ` is regular semisimple in `𝐆`. In the Jordan
  decomposition `γ = s u`, the generalized `1`-eigenspace of `Ad(γ)` is the fixed space
  `𝔤^s` of `Ad(s)`. Since `s` lies in a maximal torus, `𝔤^s` contains a Cartan subalgebra.
  When `D_ℓ(γ) ≠ 0`, `𝔤^s` is itself a Cartan subalgebra and `u` lies in the identity component
  of the algebraic centralizer of `s`, a torus, so `u = 1`. The stable centralizer
  `I_γ = 𝐓(ℝ)` has finite index in `Z_G(γ)`, and
  `m · O_γ(f)` is the same for both groups. Assumption 2.1 (p. 108: every regular `δ ∈ K`
  has a compact stable centralizer in `K`) when `μ_F ≠ 0`: the printed proof of Lemma 3.1
  argues pointwise; with `G` connected, `K` is connected, every element of `K` is
  conjugate into a maximal torus `T_K`, `μ_F ≠ 0` forces `𝔭^{T_K} = 0`, so `𝔱_K` is a Cartan
  subalgebra of `𝔤` and the centralizer of a regular `t ∈ T_K` is `Z_K(t)`, compact in `K`.
  Under Assumption 2.1 a regular `γ` is conjugate into `K` exactly when it is elliptic
  regular, and with `vol(K) = 1`, `vol(I_γ) · O_γ(f) = tr F(γ)` there and `O_γ(f) = 0`
  otherwise. If `μ_F = 0`, then `f = 0`, the Euler–Poincaré numbers vanish, and so does
  `tr F` at elliptic regular points (`det(1 − Ad(t) | 𝔭) ≠ 0` there).
  The hypotheses are needed. For `G = SL₂(ℝ) × C`,
  `C = {(a, b) ∈ O(2)² : det a = det b}` (linear class, `⁰G = G`, not the real points of a
  connected group), and `γ = (1, r)` with `r` a pair of reflections, `D_3(γ) ≠ 0` while the
  centralizer `SL₂(ℝ) × Z_C(r)` is not compact; a function with (i) for trivial `F` has at
  `γ`, for suitable measures, the orbital integral `g(1)` of a function `g` on `SL₂(ℝ)`
  with the Euler–Poincaré traces of `SL₂(ℝ)`, and `g(1) ≠ 0` (Clozel–Labesse 2011, §4,
  p. 112). For the full group of real points of `SO(2, 1)` (two components, `⁰G = G`),
  `μ_F ≠ 0` for trivial `F`, but `diag(1, −1, −1) ∈ K` is regular with a split centralizer,
  so Assumption 2.1 fails and Proposition 3.3 does not apply there.
  Source: as stated in (i)–(iii).
- S10.5″ `RegularizedMeasureOrbitalStatement` (scope: `R.IsConnectedRealPoints`, `G`
  connected as a topological space, `⁰G = G`, and an elliptic regular element, that is, a
  compact Cartan subgroup): let `φ` be a continuous, `K`-finite class function on `K`, `dk` the Haar
  measure of `K` of mass one, `μ` a Haar measure on `G`, and `f` smooth, compactly
  supported and bi-`K`-finite with the traces of `φ dk` on all admissible representations
  of finite length. Then `O_γ(f) = 0` at every regular `γ` that is not elliptic regular,
  and `m · det(1 − Ad(k) | 𝔭) · O_k(f) = φ(k)` at every elliptic regular `k ∈ K`, for all
  orbital measure data with centralizer mass `m` (the determinant written as
  `det_𝔤(1 − Ad(k) ∘ P)`, `P` the projection onto `𝔭` along `𝔨`). The hypothesis on `f`
  is the trace consequence of a Casimir identity modulo commutators for the class of
  `φ dk` (step (1) of S11.1), which the Library cannot yet state. Instances:
  `φ = tr F · det(1 − Ad | 𝔭)` gives (ii), (iii) of S10.5′; for a group with a Hermitian
  grading `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻`, the index density
  `φ = ∑_i (−1)^i conj tr(Λ^i 𝔭⁻ ⊗ E)` (S10.5‴; Labesse 1991, §2, in Dirac form) gives
  `m · O_k(f) = conj tr E(k) / det(1 − Ad(k) | 𝔭⁻)`. Sources: Clozel–Labesse 2011,
  Theorem 2.2, p. 109 (printed for a general density `χ`), with Lemma 3.2 and
  Proposition 3.3 and their proofs; Labesse 1991, Proposition 4; Arthur 1983,
  Theorems III.4.1 (p. 85) and III.4.2 (pp. 86–88). Derived: Assumption 2.1 at every
  regular point of the connected group `K` from the compact Cartan subgroup;
  `J^G / J^K = det(1 − Ad | 𝔭)`; and the passage from `φ dk` to `f`, which does not use
  the orbital integrals of `φ dk`: for Arthur multipliers `α_ε → δ`, `f_{α_ε}` and
  `(φ dk)_{α_ε}` have the same traces, hence the same regular orbital integrals (density
  theorem, as in Lemma 3.2), and supports in a fixed compact set (Arthur 1983,
  Corollary 4.3, p. 88; the proof of Labesse's Proposition 4 with Theorem III.4.1). They
  are integrated against `ϕ₀ ψ`, with `ϕ₀` smooth, invariant and supported near a strongly
  regular orbit and `ψ` a cutoff, by the two integration formulas of the proof of
  Theorem 2.2 (pp. 109–110). Letting `ε → 0` (`f_{α_ε} → f` in `C_c^∞(G)` by
  Theorem III.4.1, `(φ dk)_{α_ε} → φ dk` as distributions by the argument of the proof of
  Lemma 3.2) gives `∫_V D^G(tδ) b(t) O_{tδ}(f) dt = ∫_K φ ϕ₀ ψ dk` for all `b`, with the
  Haar Jacobian `D^G(tδ) = |det(1 − Ad(tδ) | 𝔤 / 𝔦_δ)|` (positive at strongly regular
  points, and equal to `J^G(tδ)` on the compact locus), hence the values at strongly
  regular points (`O_δ(f) = 0` when `δ` has no conjugate in `K`), and at all regular
  points by continuity.
- S10.5‴ `IndexFunctionStatement`, the index functions (scope of S10.5′:
  `R.IsConnectedRealPoints`, `G` connected as a topological space, `⁰G = G`; together
  with a Hermitian grading, as for `U(p, q)`). It is the second instance of S10.5″, next to
  S10.5′. *Data.* (X1) The pair of `R` is the Library's `R.harishChandraPair`
  (`𝔤_ℂ = R.complexLieAlgebra`, `K = R.maximalCompact`, `𝔨_ℂ = R.kAlgebra`, `Ad =
  R.pairAdjoint`). The Harish-Chandra module `(ρ, dπ)` of a representation
  (`IsHarishChandraModuleOf`) is a module over this pair as it stands, so no new
  definition is needed. A Hermitian grading of `R` is a `HermitianGrading` of this pair
  (`Langlands/Representation/Archimedean/HermitianGrading.lean`). It consists of an
  `Ad(K)`-fixed `H ∈ 𝔤_ℂ` with `𝔨_ℂ = ker ad H` and `𝔤_ℂ = 𝔨_ℂ ⊕ 𝔭⁺ ⊕ 𝔭⁻`, where
  `𝔭^± = ker(ad H ∓ 1)`. Write `d = dim 𝔭⁻`. The coefficient `E` is a finite-dimensional
  representation `σ_K` of `K` together with a Lie algebra map `σ : 𝔨_ℂ → End E`
  (`R.IsKTypeDifferential σ_K σ`). This predicate says that the matrix coefficients
  `k ↦ ℓ(σ_K(k) e)` are continuous, and that along every curve `γ` of `K` tangent to
  `X ∈ 𝔨_ℂ` (`R.IsPairTangent`) the derivative of `t ↦ ℓ(σ_K(γ(t)) e)` at `0` is
  `ℓ(σ(X) e)`, so that `σ` is the differential of `σ_K`. `σ` enters through the
  `𝔨`-condition of the Dolbeault cochains
  `C^q(V; E) = Hom_K(Λ^q 𝔭⁻ ⊗ E, V)` (`HermitianGrading.dolbeaultCochains`), and
  `I(V; E) = ∑_{q ≤ d} (−1)^q dim C^q(V; E)` (`HermitianGrading.dolbeaultIndex`).
  (X2) The index density `R.indexDensity Hg σ_K : G → ℂ` is
  `φ_E(k) = ∑_{i ≤ d} (−1)^i tr(Λ^i Ad(k⁻¹)|_{𝔭⁻} ⊗ σ_K(k⁻¹))` on `K` and `0` off `K`.
  `IndexDensityStatement` states `φ_E(k) = tr σ_K(k⁻¹) · det(1 − Ad(k⁻¹) | 𝔭⁻)` (the
  complex determinant). It also states that for continuous `σ_K` the function `φ_E` is
  continuous on `K`, a class function and `K`-finite, which are the hypotheses of S10.5″
  on `φ`. The identity is `∑_i (−1)^i tr Λ^i A = det(1 − A)` together with
  `tr(A ⊗ B) = tr A · tr B`. Since `conj χ_τ(k) = χ_τ(k⁻¹)` for a continuous
  finite-dimensional representation `τ` of the compact group `K` (unitary for an averaged
  inner product), `φ_E = ∑_i (−1)^i conj χ_{Λ^i 𝔭⁻ ⊗ E}` when `σ_K` is continuous.
  (X3) `IndexMeasureTraceStatement` holds for every `R` and assumes no finite length. Let
  `π` be an admissible Hilbert representation with Harish-Chandra module `(ρ, dπ)`. Then
  every `C^q(V; E)` is finite-dimensional, and `∫_K φ_E(k) π(k) dk` (`dk` of mass one)
  has trace `I(V; E)` (`HasTraceOn`). Route: for a finite-dimensional representation `τ`
  of `K`, `∫_K conj χ_τ(k) π(k) dk` has finite rank and trace `dim Hom_K(τ, π)` (Schur
  orthogonality and admissibility). Take `τ = Λ^q 𝔭⁻ ⊗ E`. A `K`-map `τ → π` has image
  in the `K`-finite vectors and satisfies the `𝔨`-condition by differentiation
  (`IsHarishChandraModuleOf`, `IsKTypeDifferential`), so `Hom_K(τ, π) = C^q(V; E)`.
  This is the identity `I(π; P, γ) = tr π(conj ϕ_{P,γ}) = dim Hom_K(γ ⊗ S⁺, π) −
  dim Hom_K(γ ⊗ S⁻, π)` of Labesse 1991, §2, p. 609, in Dolbeault form.
  (X4) `IndexFunctionStatement`: for every Haar measure `μ` on `G` and every
  neighbourhood `W` of `K` there is a smooth, compactly supported, bi-`K`-finite `f` with
  support in `W` such that
  (i) `tr π(f) = I(V; E)` for every admissible `π` whose Harish-Chandra module has finite
  length;
  (ii) `O_γ(f) = 0` at every regular `γ` that is not elliptic regular, for all orbital
  measure data;
  (iii) `m · det(1 − Ad(k) | 𝔭⁻) · O_k(f) = tr σ_K(k⁻¹)` at every elliptic regular
  `k ∈ K`, for all orbital measure data with centralizer mass `m`. The factor is the
  complex determinant of `1 − Hg.minusAd k` on `𝔭⁻`.
  (X5) `IndexFunctionExistenceStatement` is X4 with clause (i) alone.
  `IndexFunctionReductionStatement` says that X3, X5 and S10.5″ imply X4 when a Hermitian
  grading of `R` yields an elliptic regular element. Route: apply S10.5″ to `φ = φ_E`
  (X2 gives its hypotheses) and to the `f` of X5, whose traces are those of `φ_E dk` by
  X3. Then (ii) is S10.5″ (ii). For (iii), `𝔭_ℂ = 𝔭⁺ ⊕ 𝔭⁻` gives
  `det_ℝ(1 − Ad(k) | 𝔭) = det(1 − Ad(k) | 𝔭⁺) · det(1 − Ad(k) | 𝔭⁻)`. Next, `H` is
  central in `𝔨_ℂ`. Write `H = A + iB` with `A, B` central in `𝔨₀`. Then `ad A` and
  `ad B` commute and have imaginary eigenvalues on `𝔭_ℂ`, while those of `ad H` are
  `±1`. So `ad A = 0` on `𝔭_ℂ`, and the conjugation of `𝔤_ℂ` along `𝔤` maps `H` to an
  element acting as `−ad H` on `𝔭_ℂ`. This conjugation commutes with `Ad(k)` and
  exchanges `𝔭⁺` and `𝔭⁻`, so the eigenvalues of `Ad(k)` on `𝔭⁻` are the conjugates
  `z̄_j` of its eigenvalues `z_j` on `𝔭⁺`, all of modulus one. Hence
  `det(1 − Ad(k⁻¹) | 𝔭⁻) = ∏_j (1 − z_j) = det(1 − Ad(k) | 𝔭⁺)`. With X2, S10.5″ (iii)
  reads `m · det(1 − Ad(k) | 𝔭⁺) · det(1 − Ad(k) | 𝔭⁻) · O_k(f) = tr σ_K(k⁻¹) ·
  det(1 − Ad(k) | 𝔭⁺)`, and `det(1 − Ad(k) | 𝔭⁺) ≠ 0`. Indeed, a nonzero `X ∈ 𝔭` fixed by
  `Ad(k)` would give the non-compact one-parameter group `exp(tX)` in the centralizer of
  `k` in `⁰G = G`. The elliptic regular element is a hypothesis of the reduction. Its
  derivation goes as follows: `H` lies in a Cartan subalgebra of `𝔨_ℂ`, which is one of
  `𝔤_ℂ` because `ker ad H = 𝔨_ℂ`, and the regular elements of the corresponding compact
  torus are elliptic regular. This needs Cartan subalgebras and the Weyl discriminant,
  which the Library does not have in this form.
  (X6) Where X5 comes from, as for S10.5′. Let `Ω = R.casimir Y s` be the Casimir element
  of the trace form, with `Y` orthonormal for `R.lieTraceForm` and adapted to `𝔨₀ ⊕ 𝔭`
  (`exists_adapted_orthonormal_basis`); this is the `Ω` of S11.0.
  `RegularizedMeasureExistenceStatement` (scope of S10.5′) takes `φ`, a continuous,
  `K`-finite class function on `K`, and `c ∈ ℂ`, and assumes that `∫_K φ(k) π(k) dk` has
  trace `0` for every admissible `π` whose Harish-Chandra module is irreducible and on
  which `dπ(Ω)` is a scalar different from `c`. It then gives, for every Haar measure `μ`
  and every neighbourhood `W` of `K`, a smooth, compactly supported, bi-`K`-finite `f`
  with support in `W` whose traces on the admissible representations of finite length are
  those of `φ dk`. `Ω` must be the Casimir element of a nondegenerate form. For `Ω = 0`
  and `c = 0` the hypothesis would be empty, while the trace of `φ dk` on a principal series
  `I(σ, λ)` does not depend on `λ` and so is not a Paley–Wiener function of `λ` unless it
  vanishes. Route: `f = (φ dk)_α` for a Casimir multiplier `α` of S11.0 with `α̂(χ) = 1`
  whenever `χ(Ω) = c` (M4), and with radius `r` such that `K · exp(𝔭_r) ⊆ W` (M3). Such
  an `r` exists because `K` is compact. By (M1), `tr π(f) = α̂(χ_π) tr π(φ dk)` for
  irreducible `π`, which equals `tr π(φ dk)` both when `χ_π(Ω) = c` and, by the
  hypothesis, when it does not. For finite length, both traces are additive along a
  composition series. X5 follows from X6, X3 and `DolbeaultCasimirVanishingStatement`
  (`Langlands/Representation/Archimedean`). Take the Casimir data
  `(a, b) = (s_j (1 ⊗ Y_j), 1 ⊗ Y_j)_j`. It is symmetric, invariant and `K`-invariant,
  and `casimirOperator a b dπ = dπ(Ω)`. For irreducible `E`, `σ(casimirKPart a b)`
  commutes with `σ_K` (by `K`-invariance), so it is a scalar `c_E` (Schur). On an
  irreducible `π` on which `dπ(Ω)` is a scalar `≠ c_E`, the operator `dπ(Ω) − c_E` is
  bijective, so `I(V; E) = 0`, and this is the trace of `φ_E dk` (X3). This is the place
  of Labesse's Proposition 2, which uses the whole infinitesimal character (Atiyah–Schmid).
  A reducible `E` is a direct sum of irreducible `E_j` because `K` is compact. Then
  `φ_E = ∑_j φ_{E_j}` and `I(V; E) = ∑_j I(V; E_j)` (the cochains are additive in `E`),
  so `f = ∑_j f_j`. The statement X6 needs no Lean form of S11.0, but its proof does.
  *Conventions.* For one-dimensional `E = χ`,
  `φ_E(k) = χ(k)⁻¹ ∑_i (−1)^i tr Λ^i Ad(k⁻¹)|_{𝔭⁻}`, and the trace of `φ_E dk` on `π` is
  `∑_i (−1)^i dim Hom_K(Λ^i 𝔭⁻ ⊗ χ, π)`. This is `I(V; χ)`, with no conjugation left over.
  For `U(1, 1)`, `K = {k = diag(a, b)}` and `H = diag(1/2, −1/2)`, so `𝔭⁺ = ℂ E₁₂` with
  eigenvalue `z = a b̄` of `Ad(k)`, and `𝔭⁻ = ℂ E₂₁` with eigenvalue `z̄`. The element `k` is
  elliptic regular when `a ≠ b`. For trivial `E`, `φ_E(k) = 1 − z` and
  `det_ℝ(1 − Ad(k) | 𝔭) = |1 − z|²`, so S10.5″ gives `m (1 − z̄) O_k(f) = 1`, which is (iii).
  As a check against the trivial representation (index `1 − 0 = 1`), the Weyl integration
  formula with `vol(T) = 1` gives `∫_G f = ∫_T |1 − z|² (1 − z̄)⁻¹ dt = ∫_T (1 − z) dt = 1`,
  the split Cartan subgroup contributing `0` by (ii).
  *Dictionary with Labesse 1991.* Labesse's `S⁺` and `S⁻` are the two half-spin
  representations of the spin double cover `K̃` attached to a set `P_n` of positive
  noncompact roots of a compact Cartan subgroup `T`. He first displays the spin module as an
  exterior algebra, `S = Λ𝔭⁺ = S⁺ ⊕ S⁻` (even and odd parts), and then prints, for
  `t̃ = exp_{K̃} H` in the inverse image `T̃` of `T`,
  `tr S⁺(t̃) − tr S⁻(t̃) = ∏_{α ∈ P_n} (e^{α(H)/2} − e^{−α(H)/2})` (p. 609, before
  Proposition 1), values of genuine characters of `K̃`. The dictionary uses the half-spin
  labels fixed by this printed product. Take `P_n` to be the roots of `T` in `𝔭⁺`, `ρ_n`
  half their sum and `d = dim 𝔭⁻`, and let `e^{ρ_n}` be the genuine character of `K̃` whose
  square is the pullback of `det(Ad | 𝔭⁺)`. The weights of `T` on `𝔭⁻` are the `−α`, so the
  product is `e^{ρ_n} ∏_{α ∈ P_n} (1 − e^{−α})`, and
  `[S⁺] − [S⁻] = e^{ρ_n} ∑_i (−1)^i [Λ^i 𝔭⁻]` as genuine virtual representations of `K̃`.
  With the genuine coefficient `γ = E ⊗ e^{−ρ_n}`, the product
  `γ ⊗ ([S⁺] − [S⁻]) = ∑_i (−1)^i [Λ^i 𝔭⁻ ⊗ E]` descends to `K`, so `conj χ_{P,γ} = φ_E`
  for continuous `σ_K` and `I(V; E) = I(π; P_n, E ⊗ e^{−ρ_n})`, with no sign. If instead the
  exterior algebra of the display is read as `Λ` of the grading's `𝔭⁺`, with
  `S^± = e^{−ρ_n} Λ^{ev/odd} 𝔭⁺`, the difference on `T̃` is
  `e^{−ρ_n} ∏_{α ∈ P_n} (1 − e^{α}) = (−1)^d ∏_{α ∈ P_n} (e^{α/2} − e^{−α/2})`
  (equivalently, `Λ^i 𝔭⁻ ≅ Λ^{d−i} 𝔭⁺ ⊗ Λ^d 𝔭⁻` by the `K`-invariant pairing of `𝔭⁺` and
  `𝔭⁻` by the trace form): for odd `d` these labels swap relative to the printed product,
  and with them the index carries the factor `(−1)^d`. The opposite chamber `−P_n` also
  changes the product by `(−1)^d`. For `U(1, 1)` (`d = 1`, `𝔭⁺` of weight `z`) the product
  is `z^{1/2} − z^{−1/2} = z^{1/2} (1 − z⁻¹)`; for trivial `E` and trivial `π`,
  `γ = z^{−1/2}` gives index `1` with the printed labels (the Dolbeault index `1 − 0`) and
  `−1` with the exterior labels of `Λ 𝔭⁺`. The Hermitian form keeps everything on `K`
  itself.
  Inputs: D13.1, D13.2, D13.3, S10.5″, S11.0. Sources: Labesse 1991, Math. Ann. 291:
  §2, p. 609 (the density `ϕ_{P,γ}` and `I(π; P, γ)` as a difference of `K`-multiplicities),
  p. 610 (Proposition 2, vanishing off one infinitesimal character, from Atiyah–Schmid
  (4.20); the formula `I(π; P, γ) = ∫_K Θ_π conj χ_{P,γ} dk` for finite length), p. 611
  (Proposition 4, the regularization by a multiplier that is the transform of a smooth,
  compactly supported, Weyl-invariant density on the Cartan space, after Arthur 1983;
  Proposition 5, `tr π(conj f_{P,γ}) = I(π; P, γ)` for admissible `π` of finite length,
  the *fonction-indice*). Labesse conjugates the measure in the trace, and the `f` of X4
  and X5 is already in the convention that integrates `f(g) π(g)`. Clauses (ii) and (iii) come
  through S10.5″ (Clozel–Labesse 2011, Theorem 2.2). Derived: the Dolbeault form of the
  density and the index, the passage to the complex determinant on `𝔭⁻` in (iii), the
  Casimir form of the vanishing, and the reducible `E`.
- S10.6 `DiscreteSeriesAtCoefficientStatement` (scope *inner type*): suppose `⁰G` has a
  compact Cartan subgroup, and let `ξ` be an irreducible finite-dimensional
  representation of `G` with central character `ω_ξ` on `Z(G)`. Then some discrete
  series `π` of `G` modulo `A_G` (irreducible, with `IsDiscreteSeries` of D7.1, S6.5)
  has central character `ω_ξ⁻¹` on all of `Z(G)`
  and the infinitesimal character of `ξ^∨`. S6.1 gives only some discrete series and
  S2.4′ only bounds their number, so neither prescribes these two characters. Route.
  (1) *Reduction to `⁰G`.* `G = ⁰G × A_G(ℝ)⁰` (S1.4), so `Z(G) = Z₀ × A_G(ℝ)⁰` with
  `Z₀ = Z(G) ∩ ⁰G`, and `Z₀ ⊆ K` (as in S8.4: `z = k exp X` with `X ∈ 𝔞_G`, and `X = 0`
  for `z ∈ ⁰G`). `A_G(ℝ)⁰` acts on `ξ` by scalars, so `ξ|_{⁰G}` is irreducible. If `π₁`
  is a discrete series of `⁰G` with central character `ω_ξ⁻¹` on `Z₀` and the
  infinitesimal character of `ξ^∨|_{⁰G}`, then `π = π₁ ⊗ ω_ξ⁻¹|_{A_G(ℝ)⁰}` has the
  required properties (S6.5).
  (2) *The identity component.* Let `L = (⁰G)⁰` (connected, with `⁰L = L`, its maximal
  compact subgroup `K ∩ L = K⁰`; through D1.8), `T_L` the centralizer in `L` of the Lie
  algebra `𝔱` of a compact Cartan subgroup of `⁰G` (a compact Cartan subgroup of `L`),
  and `F` an irreducible summand of `ξ^∨|_L`, which is completely reducible by Clifford's
  theorem (`L` is open, normal and of finite index in `⁰G`). Let `Λ` be the highest weight
  of `F` for a positive system of the roots of `𝔱_ℂ`. `T_L` acts on the one-dimensional
  `Λ`-weight space by a character with differential `Λ`, so `λ = Λ + ρ` is regular and
  `λ − ρ ∈ dX^*(T_L)`. S6.1′ for `L` gives a discrete series `π_L` of `L` with
  parameter `λ`, whose infinitesimal character is that of the finite-dimensional
  representation of highest weight `λ − ρ = Λ` (Borel–Wallach 2000, II.5.1, p. 40),
  that is, of `F`, hence of `ξ^∨` (S2.4: `Z(𝔤_ℂ)` acts on the irreducible `ξ^∨` by one
  character).
  (3) *The central character on `Z₀ ∩ L`.* By S10.2 (ii) for `L`, applied to `π_L` and
  the irreducible `F^∨` (`π_L` has the infinitesimal character of `(F^∨)^∨ = F`),
  `H^{q₀}(𝔩, K⁰; π_L ⊗ F^∨)` is one-dimensional, so by S10.1 (ii) `ω_{π_L} ω_{F^∨} = 1` on
  `Z(L) ∩ K⁰`, which contains `Z₀ ∩ L`. `F^∨` is a quotient of `ξ|_L`, on which `Z₀` acts
  by `ω_ξ`. Hence `ω_{π_L} = ω_ξ⁻¹` on `Z₀ ∩ L`.
  (4) *Extension and induction.* By (3), `π_H(zl) = ω_ξ⁻¹(z) π_L(l)` is a well-defined
  representation of the open normal subgroup `H = Z₀ L` of finite index in `⁰G`. Its
  coefficients are those of `π_L` times scalars on the finitely many cosets of `L`, so
  `π_H` is a discrete series of `H`. The induced representation `Ind_H^{⁰G} π_H` is
  unitary, and its restriction to `H` is the finite sum of the conjugates `π_H^g`,
  `g ∈ ⁰G/H`. So it has finite length and is a finite orthogonal sum of irreducible
  representations, whose coefficients are square integrable. Each conjugate `π_H^g` is
  `ω_ξ⁻¹` on the central `Z₀`, and `π_L^g` has the infinitesimal character of `λ`
  twisted by `Ad(g)`, which is the same because `G` is of inner type (S1.7 (ii)). So
  every irreducible summand `π₁` is as required in (1).
  For `G = GU(p, q)` and the Harris consumers, these are Kottwitz's representations:
  the set `Π_∞` of irreducible admissible representations with the central and
  infinitesimal characters of the contragredient of `ξ`, whose discrete series form one
  `L`-packet (Kottwitz 1992, p. 657). Inputs: D7.1, D1.8, S1.4, S1.7, S2.4, S6.1′, S6.5,
  S8.4, S10.1, S10.2. Source: as stated in (1)–(4); Borel–Wallach 2000, II.5.1, p. 40,
  II.5.3–5.4, p. 41 (through S10.2 (ii)) and II.5.5, p. 42; Harish-Chandra 1966,
  Theorem 16, p. 96 (through S6.1′).

### WP11. Twisted traces

The twisted theory needs no new structure, only the following construction, made for
the involutions it uses. Let `s : AlgebraInvolution ℝ 𝔸` (the Library's structure: an
involutive real-linear anti-automorphism of `𝔸`) commute with `†` and map `G` onto `G`,
and put `θ(g) = s(g)⁻¹`. Then `θ` is an involutive automorphism of `G` commuting with
`†`. The group `G ⋊ ⟨θ⟩`, with `⟨θ⟩` of order two, is realized in
`𝔸₂ = Matrix (Fin 2) (Fin 2) 𝔸` by `g ↦ diag(g, θ(g))` and `θ ↦ w = [[0, 1], [1, 0]]`:
`w diag(a, b) w = diag(b, a)`, and `θ² = 1` makes this a homomorphism. The involution
`x ↦ x*`, `(x*)_{ij} = (x_{ji})^†`, of `𝔸₂` is positive: the trace of left
multiplication by `x* x` on `𝔸₂ ≅ 𝔸⁴` is `2 ∑_{i,j} tr_𝔸(L_{x_{ji}^† x_{ji}})`, which is
positive for `x ≠ 0` (`Langlands.Shimura.AlgebraInvolution.IsPositive` for `†`).

The hull must be adjusted first. The hypothesis `s(G) = G` does not make `s` preserve
the hull `H` of `R`, and the equations of `H` alone do not give a subgroup. For example,
take `𝔸 = ℝ³` with the coordinatewise product and `† = id` (positive: the trace of left
multiplication by `x²` is the sum of the squared coordinates). Let `s` exchange the
first two coordinates, `H = {±1} × {1} × ℝˣ` and `G = {1} × {1} × ℝ_{>0}`. Then `G` is
open in `H`, and `s` preserves `G` and commutes with `†`. But for `a = (−1, 1, 1) ∈ H`,
`θ(a) = (1, −1, 1) ∉ H`, so the locus defined by the equations of `H` in the first
block and `b s(a) = 1` contains `diag(a, θ a)` and `w` but not their conjugate
`diag(θ a, a)`. The construction therefore uses `H′ = H ∩ s(H)`, the units `u` with
`u ∈ H` and `s(u) ∈ H`. Its equations are those of `H` and their composites with `s`,
again polynomial since `s` is `ℝ`-linear. `H′` is a subgroup, because `s` is an
anti-automorphism, so `s(H)` is a subgroup. It is `†`-stable, because `H` is
(`dagger_mem_hull`) and `s` commutes with `†`. It satisfies `θ(H′) = H′`, since
`s(H′) = s(H) ∩ H` and inversion preserves it. The image of `G` lies in `H′`, because
`G ⊆ H` and `G = s(G) ⊆ s(H)`, and it is open in `H′`, being open in `H`. In the
example, `H′ = {1} × {1} × ℝˣ`.

The twisted hull is the image of `H′ ⋊ ⟨θ⟩` in `𝔸₂ˣ`: the matrices `diag(a, b)` and
`[[0, a], [b, 0]]` with `a ∈ H′` and `b s(a) = 1` (then `b = θ(a) ∈ H′`). It is a
subgroup, since `w diag(a, θ a) w = diag(θ a, θ(θ a))` and `θ(H′) = H′`. It is
algebraic: each of the two pieces is cut out by the equations of `H′` in `a`, the
equation `b s(a) = 1` and the vanishing of the off-diagonal, resp. diagonal, blocks.
The union is cut out by the pairwise products of the equations of the two pieces. It
is stable under `*`, because `θ(u)^† = θ(u^†)` and `w* = w`. The image of `G ⋊ ⟨θ⟩` is
the graph `{diag(g, θ g) : g ∈ G}` of `θ` over `G` together with its translate by `w`.
It is an open subgroup of the twisted hull. The graph is open in the diagonal piece,
which is homeomorphic to `H′` by `a ↦ diag(a, θ a)`, since `G` is open in `H′`. The
two pieces are disjoint and closed, hence open, in the twisted hull. It is `*`-stable,
because `G` is `†`-stable. So `G ⋊ ⟨θ⟩` is an instance of `RealReductiveGroup`, with
hull the image of `H′ ⋊ ⟨θ⟩` and twice as many components as `G`. An automorphism of infinite order would give a
discrete infinite cyclic factor and infinitely many components, which Wallach 1988,
2.1.1, p. 42, and D1.1 exclude: for `G = (ℝ_{>0})²`, `† = id`, the automorphism
`(a, b) ↦ (ab, b)` commutes with `†` and has infinite order. Twisted traces of `G` are
traces on the coset `G θ`. Whether `G ⋊ ⟨θ⟩` is of inner type (§1.7) depends on `s`.
For `G = U(2)` with `†` the conjugate transpose, `s(x) = J x^† J` and
`J = diag(1, −1)`, the involution `s` commutes with `†` and preserves `G`, and
`θ(g) = JgJ` is inner, so `G` and the generator both act on `𝔤_ℂ` by inner
automorphisms and the twisted group is of inner type. The twisted groups used below
are not of inner type. For `G = GL_n(ℂ)` and `θ(g) = σ_{p,q}(g)⁻¹`, `θ(t · 1) = t⁻¹ · 1`
for real `t > 0`, so the generator acts on the Lie algebra by `dθ`, which is `−1` on the
real scalar line `ℝ · 1 ⊆ 𝔷(𝔤)`. Every automorphism `exp(ad X)` of `𝔤_ℂ` fixes the
centre pointwise, so `dθ` is not in the group they generate (Clozel 1991, §3.2, p. 110:
`θ` is the conjugation with respect to a unitary group). S11.0 (also for `θ = 1`) and
the general statement of S11.1 are made for every `G` of the linear class with such a
`θ`. The other
statements below concern `G = GL_n(ℂ)` (the Library's `ClozelRealPlace.ComplexGroup n`)
with `θ(g) = σ_{p,q}(g)⁻¹`, where `σ_{p,q}(X) = J X* J`, `J = diag(1_p, -1_q)`, for every
signature `p + q = n`, `K = U(n)` (stable under `θ`), and the unitary group
`U = U(p,q)` of `σ_{p,q}` (D3.2). They are stated for every signature because the cited
arguments are: Clozel 1991, §3.3, pp. 116–118, starts from an arbitrary real unitary
group `U(ℝ) ≅ U(p,q)`, and §3.4, pp. 118–119, keeps that scope; a fixed signature makes
no step easier. The Lean statements of S11.2, S11.4 and S11.5 take `σ(X) = J X* J` for
every Hermitian `J` such that `σ` is an involution, so `J² = 1` and `J = u J_{p,q} u*` with `u`
unitary; these are the `σ_{p,q}` and their unitary conjugates. S11.3 is stated for every
real-linear algebra involution `σ` of `M_n(ℂ)` (for instance the transpose), since its argument
uses only Schur's lemma and `θ² = 1`. The consumers use `(p, q) = (n-1, 1)`, which is
`ClozelRealPlace.noncompactInvolution n`, and `(p, q) = (n, 0)`, which is
`compactInvolution n` (B12.5, B12.6). Since `θ_{p,q}` is, up to an inner automorphism of
`GL_n(ℂ)`, the conjugation with respect to `U(n)`, and inner automorphisms act trivially
on the cohomology (Clozel 1991, p. 111), S11.1–S11.5 have the same form for every
`(p, q)`. Throughout, `κ` is strictly decreasing (S11.7 holds, and its Lean statement is
made, for every highest weight `κ` of a finite-dimensional representation), `wt = baseChangeWeight κ =
(-w₀κ, κ)`, `ξ` is the irreducible finite-dimensional representation of `GL_n(ℂ)` (of
`𝔤𝔩_n × 𝔤𝔩_n`) dual to the one of highest weight `wt`, with an extension `θ_ξ` to
`G ⋊ ⟨θ⟩` (its highest weight is `θ`-stable), and `ξ_U` is the representation of `U` of
highest weight `κ`, into which `ξ` descends (Clozel 1991, Lemma 3.9, p. 118, and the
computation before it, p. 117).

- D11.1 `twistedGroup R s hs` (for `s : AlgebraInvolution ℝ 𝔸` commuting with `†` and
  mapping `G` onto `G`, the hypotheses `hs`; the realization in `Matrix (Fin 2) (Fin 2) 𝔸`
  with its positive involution, with hull the image of `H′ ⋊ ⟨θ⟩` for
  `H′ = R.hull ∩ s(R.hull)` and the image of `G ⋊ ⟨θ⟩` open in it, as above; no
  hypothesis on `s(R.hull)` is needed), `HasTwistedTraceOn` — `Twisted`. Inputs:
  D1.1, D5.1, `Langlands.Shimura.AlgebraInvolution`, `IsPositive`. Source: Wallach 1988,
  2.1.1, p. 42 (the class); Clozel 1991, §3, p. 110 (the involution `θ`, the complex
  conjugation of `GL_n(ℂ)` with respect to the real unitary group). Instances: `ℂ`
  with `s = σ_{n-1,1}` (`ClozelRealPlace.noncompactInvolution n`) and `s = σ_{n,0}`
  (`compactInvolution n`), the two signatures the consumers use, and more generally
  `s = σ_{p,q}`, so that `θ(x) = σ_{p,q}(x)⁻¹`; then
  `ClozelRealPlace.HasTrace action μ f A t` is `HasTwistedTraceOn`.
- S11.0 `KFiniteMultiplierStatement` (scope: every `G` of the linear class with `K =
  R.maximalCompact`, together with `θ = 1` or an involution `θ(g) = s(g)⁻¹` as above,
  which preserves `K`). Let `R(𝔤, K)` be the convolution algebra of the distributions on
  `G` with support in `K` that are `K`-finite under left and right translation; it
  contains the measures `h dk` with `h` a `K`-finite function on `K` (`dk` the Haar
  measure of mass one) and their convolutions with elements of `U(𝔤)`, and it acts on
  the `K`-finite vectors of every admissible representation. Let `Ω` be the Casimir
  element of an invariant symmetric bilinear form `B` on `𝔤` that is `dθ`-invariant,
  negative definite on `𝔨` and positive definite on `𝔭` (for `GL_n(ℂ)` and `U(p, q)`, the
  groups of the consumers, `B(X, Y) = Re tr(XY)`); `Ω` is central in `U(𝔤)` and fixed by
  `dθ`. For an even
  `h ∈ C_c^∞(ℝ)` with support in `[−r, r]`, its Fourier–Laplace transform
  `ĥ(z) = ∫ h(x) e^{zx} dx` is even and entire, `ĥ(z) = H_h(z²)` with `H_h` entire; the
  *Casimir multiplier* `α = α_h` assigns to an infinitesimal character `χ` the number
  `α̂(χ) = H_h(χ(Ω))`, and its radius is `r(α) = r`. Then there are
  linear operators `a ↦ a_α`, for every Casimir multiplier `α`, from `R(𝔤, K)` and from
  the bi-`K`-finite functions in `C_c^∞(G)` (`a ↦ a dg` for the Haar measure `dg`) to
  the bi-`K`-finite functions in `C_c^∞(G)`, with:
  (M1) `π(a_α) = α̂(χ_π) π(a)` for every admissible `π` with infinitesimal character
  `χ_π`;
  (M2) `(b * a)_α = b * a_α` and `(a * b)_α = a_α * b` for `b ∈ R(𝔤, K)`;
  `(θ_* a)_α = θ_*(a_α)` for the transport `θ_*` by `θ`; and
  `a_{α'} = (Ω − w) * a_α` when `α̂'(χ) = (χ(Ω) − w) α̂(χ)` for all `χ`;
  (M3) for `a ∈ R(𝔤, K)` (supported on `K`), `a_α` is supported in `K · exp(𝔭_{r(α)})`,
  `𝔭_r ⊂ 𝔭` the closed ball of radius `r` for `B` (a bi-`K`-invariant set, since `Ad(K)`
  preserves `𝔭_r`); no bound for general functions `a` is needed;
  (M4) for every `w₀ ∈ ℂ` there are Casimir multipliers `α_j` with `r(α_j) → 0` and
  `α̂_j(χ) = 1` whenever `χ(Ω) = w₀`, such that `∫_G a_{α_j} B' dg → ∫_K B' da` for every
  `K`-finite measure `a` on `K` and every smooth `B'` on `G`.
  A family that also contains compactly supported distributional multipliers (`α̂` the
  transform of a compactly supported even distribution on `ℝ`, which includes the Dirac
  measure `δ₀` with `α̂ = 1`) makes (M4) unnecessary: the division of step (1) of S11.1,
  applied to `α − α̂(χ) δ₀`, gives `∫_G φ_α B' dg = α̂(χ) ∫_K B' dμ` exactly. The item is
  stated with smooth multipliers and (M4).
  The family of Casimir multipliers is contained in Arthur's: `ν ↦ H_h(⟨ν, ν⟩ − ⟨ρ, ρ⟩)`
  is a `W`-invariant Paley–Wiener function on `𝔥*_ℂ` of the same radius, because
  `|Re √(⟨ν, ν⟩ − ⟨ρ, ρ⟩)| ≤ |Re ν| + |ρ|` for the form induced by `B`, positive definite
  on `i𝔟 ⊕ 𝔞₀` because `B` is negative definite on `𝔨` and positive definite on `𝔭`, and `χ_ν(Ω) = ⟨ν, ν⟩ − ⟨ρ, ρ⟩`. It is a vector space (`h ↦ α_h` is linear)
  and is closed under the division used in S11.1, step (1): if `α̂(χ) = 0` whenever
  `χ(Ω) = w`, then `α̂ = (χ(Ω) − w) α̂'` with `α'` a Casimir multiplier of the same radius
  (`ĥ(z)/(z² − w)` is again the transform of an even function supported in `[−r, r]`, by
  the Paley–Wiener theorem of one variable). *Sources, clause by clause.* (M1) for functions
  and irreducible admissible `π`, with (M3) for functions: Arthur 2005, Theorem 20.4,
  p. 119, for all of `E(𝔥)^W` and `G(F_∞)`, quoting Arthur 1983, Theorem 4.2; Labesse
  1991, p. 610, for `C_c^∞(G, K)` and groups of Harish-Chandra's class (p. 607; p. 616:
  the use of Arthur's multipliers does not require `G` connected). (M1) for the measures
  `h dk` on `K`, with an `α` coming from a smooth compactly supported density: Labesse
  1991, Proposition 4, p. 611 (proved by redoing Arthur 1983, Theorem III.4.2). The
  construction itself: Arthur 1983, Theorem III.4.2 and its proof, pp. 86–88 (for every
  `W`-invariant compactly supported distribution on `𝔥` and `f ∈ C_c^∞(G, K)`, groups
  satisfying Harish-Chandra's axioms of §I.1, p. 8), with Corollary 4.3, p. 88 (the
  support bound (M3) for `K`-finite test functions), Corollary 4.4, p. 88 (`α ↦ (f ↦
  f_α)` is an algebra homomorphism from `E(𝔥)^W` to `End_{𝒰(G)}(C_c^∞(G, K))`, in
  Arthur's notation), and the
  Paley–Wiener theorem it rests on, Theorem III.4.1, p. 85; Delorme 1984, Theorem 3,
  p. 21, gives the elementary construction for connected semisimple `G` with finite
  centre (so not for the centre of `GL_n(ℂ)`). Not stated by any available source:
  (M1) for measures on `K` other than `h dk` with a smooth compactly supported density
  `α`, for distributions with derivatives and for reducible `π` with infinitesimal
  character, (M2), (M3) for distributions, and (M4). The proof routes of S10.5′ and
  S11.1 use (M1)–(M4) for this family only.
  *Proposed Lean formulation.* In `KFiniteDistributionAlgebra`, a distribution `a` with compact support
  acts on `C_c^∞(G)` (`smoothTestFunctions`, smooth for the exponential charts) by
  `f ↦ (x ↦ a(y ↦ f(x y)))`, multiplicatively for the convolution of distributions;
  `R(𝔤, K)` is `kFiniteDistributionAlgebra`, the non-unital algebra of these operators
  generated by `σ_*(u * h dk)` for `u ∈ U(𝔤_ℂ)` (`envelopingTestAction`), `h` a `K`-finite
  function on `K` (`IsKFiniteDensity`, `densityOperator`) and `σ` a smooth automorphism of
  `G` preserving `K` (`SmoothKAutomorphism`, `SmoothKAutomorphism.transport`). Since
  `σ_*(u * h dk) = dσ(u) * (h ∘ σ⁻¹) dk`, the generators are the convolutions `u * h dk`,
  which span the algebra of the item (Knapp–Vogan 1995, §I.6); generating by the
  `σ_*`-images makes `θ_*` (`SmoothKAutomorphism.distributionTransport`) preserve it by
  construction. The pairing `⟨a, f⟩ = (a f)(1)` is `distributionPairing`; `π(a) v` is the
  relation `IsDistributionActionValue` (`ℓ(π(a) v) = ⟨a, g ↦ ℓ(π(g) v)⟩` for continuous
  linear forms `ℓ`), compatible with `HasIntegratedOperator` on `K` for `a = h dk`;
  `a * ψ` and `ψ * a` are `leftConvolution` and `rightConvolution`; the bi-`K`-finite
  test functions are `biKFiniteTestFunctions`; the twisted cocentre is
  `KFiniteDistributionTwistedCocentre`. Module `CasimirMultiplier`: `B` is a
  `CasimirForm`, `Ω` is `R.casimir Y s` for a basis adapted to `B`
  (`CasimirForm.IsAdaptedBasis`: `B(Yₐ, Y_b) = sₐ δₐ_b`, `sₐ = ±1`); for `B` the form
  `involutionInvariantForm R.dagger`, the bases of `casimir_mem_envelopingCenter`
  (orthonormal for the trace form, `Yₐ† = sₐ Yₐ`) are adapted
  (`CasimirForm.isAdaptedBasis_of_lieTraceForm`), so the Library's Casimir element is
  `Ω_B` for that `B`; `α` is a `CasimirMultiplier`, `H_h` is
  `CasimirMultiplier.transform`, and `α̂(χ) = H_h(χ(Ω))` for the algebra character `χ` of
  the centre by which it acts in `HasSpecifiedInfinitesimalCharacter`; `K · exp(𝔭_r)` is
  `cartanTube`. In the statement, `θ` has differential `D` (`θ(exp X) = exp(D X)`) with
  `B(D X, D Y) = B(X, Y)`, and the hypothesis of the last clause of (M2) is
  `H_{h'}(χ(Ω)) = (χ(Ω) − w) H_h(χ(Ω))` for every algebra character `χ` of the centre of
  `U(𝔤_ℂ)` (`R.envelopingCenter`), the quantifier of (M2) for the fixed group.
  Inputs: D1.1, D4.3, D11.1, S2.4. Source: as stated.
- S11.0a `TwistedOrbitalCommutatorStatement` (scope of S11.0). For `δ ∈ G` with closed
  `θ`-twisted class, a measure `ν` on `I_δ \ G` invariant under right translations and
  finite on compact sets, `a ∈ R(𝔤, K)` and `ψ ∈ C_c^∞(G)`, the twisted orbital integral
  of `a * ψ − ψ * θ_*(a)` at `δ` is `0`: the change of variable `x ↦ x k` under the
  integral over `I_δ \ G`, differentiated for the derivatives in `a`, and
  `O_{δθ} ∘ θ_* = O_{δθ}` (step (1) of S11.1). Inputs: S11.0's definitions. Source: as
  stated.
- S11.0b `EulerPoincareCasimirCommutatorStatement` (scope of S11.0): the relation of step
  (1) of S11.1. For a finite-dimensional `F` with `θ_F` on which `Ω` acts by `w`, and the
  measure `μ = tr(θ_F F(k)) · det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ) dk` on `K` (`lefschetzDensity`,
  module `EulerPoincareMeasure`), `Ω * μ − w μ` lies in the subgroup of `R(𝔤, K)`
  generated by the twisted commutators. `Ω` acts on `F^∨` by the same `w`, as `Ω` is fixed
  by the principal antiautomorphism `X ↦ −X`. Inputs: those named in step (1) of S11.1.
- S11.0c `EulerPoincarePrincipleStatement` and `TwistedEulerPoincarePrincipleStatement`.
  For `F` finite-dimensional and every admissible `π` whose Harish-Chandra module has
  finite length, `∫_K tr F(k) det(1 − Ad(k⁻¹) | 𝔭) π(k) dk` is trace class with trace
  `ep(𝔤, K; π ⊗ F)`; in the twisted form, with `θ`, `dθ`, `θ_F`, `I_π` as in
  `LefschetzFunctionStatement`, `∫_K tr(θ_F F(k)) det(1 − Ad(k⁻¹) dθ | 𝔭_ℂ) π(k) I_π dk`
  has trace the twisted Euler–Poincaré number of `HasTwistedEulerPoincare`. The density is
  the alternating sum over `q` of the traces of `k ⋊ θ` on `Λ^q 𝔭^* ⊗ F` (the operator
  `c ↦ (I_π ⊗ θ_F) ∘ c ∘ Λ^q dθ` on `Hom_K(Λ^q 𝔭, π ⊗ F)`; for an automorphism that is not
  an involution the map applied to the arguments is `d(θ⁻¹)`, which equals `dθ` here), and
  `det(1 − Ad(k⁻¹) | 𝔭) = det(1 − Ad(k) | 𝔭)` as `Ad(k)` is orthogonal on `𝔭`. The traces
  are computed on the finite-dimensional sum of the `K`-isotypic subspaces of `π` for the
  types of the `Λ^q 𝔭_ℂ ⊗ F^∨`, not pointwise on `π`. Source: Labesse 1991, Proposition 12
  and its proof, pp. 615–616: the identity on p. 615 has the weight `conj χ_{P,F_L}(σk)`, with
  Labesse's coefficient `F_L = F^∨` (his cohomology is that of `π ⊗ F_L^∨`), and the
  description of the measure on p. 616 omits the conjugation; Clozel 1991, Proposition 3.7
  and its proof, pp. 114–115, where the character `ξ_V(kθ)` in the compact trace formula of
  p. 115 is to be read, for the normalized Haar measure, as that of the dual of `V`
  (`ξ_V((kθ)⁻¹)`). They do not use S11.0.
- S11.0d `EulerPoincareFunctionReductionStatement` and
  `LefschetzFunctionReductionStatement`: S11.0 with S11.0c gives the existence clause (i)
  of `EulerPoincareOrbitalStatement` (for a Haar measure on `G` and `G` of inner type,
  without its other hypotheses on `G`), and S11.0 with the twisted form gives
  `LefschetzFunctionStatement`: `φ = μ_α`
  with `α̂(χ_{F^∨}) = 1` and small radius, Wigner's lemma (`EquivariantWignerStatement`)
  removing the other infinitesimal characters along a composition series. Source: as in
  S11.1.
- S11.1 `LefschetzFunctionStatement` and its case `TwistedEulerPoincareFunctionStatement`.
  The general statement: let `G`, `K`, `θ(g) = s(g)⁻¹` be as in D11.1 and S11.0, `𝔭 =
  𝔤/𝔨`, `(F, θ_F)` a finite-dimensional continuous representation of `G` with an operator
  `θ_F` such that `θ_F F(g) θ_F⁻¹ = F(θ g)` and `θ_F² = 1` (a representation of
  `G ⋊ ⟨θ⟩`), `μG` a Haar measure and `W` a neighbourhood of `K`. There is a
  bi-`K`-finite `φ ∈ C_c^∞(G)`, with support in `W`, such that
  (i) for every admissible `ρ` of finite length and every operator `I_ρ` on its space with
  `I_ρ ρ(g) = ρ(θ g) I_ρ` and `I_ρ² = 1`,
  `tr(ρ(φ) I_ρ) = ep(θ, ρ ⊗ F; I_ρ, θ_F) = ∑_i (-1)^i tr(θ^{(i)} | H^i(𝔤, K; ρ ⊗ F))`.
  Here `dθ` preserves `𝔨` and acts on `𝔭`, and `θ^{(i)}` is the operator induced on
  cohomology by the cochain operator `c ↦ (I_ρ ⊗ θ_F) ∘ c ∘ Λ^i dθ⁻¹` on
  `C^i = Hom_K(Λ^i 𝔭, ρ ⊗ F)`, where `dθ⁻¹ = dθ` since `θ² = 1`. This is Clozel's action
  `θλ(X) = (I_σ ⊗ θ_ξ)(λ(θX))`, `X ∈ Λ^i 𝔭` (Clozel 1991, §3.2, pp. 110–111). It is a
  `K`-equivariant cochain map because `θ(K) = K` and `I_ρ ⊗ θ_F` intertwines `ρ ⊗ F`
  with `(ρ ⊗ F) ∘ θ`. The pullback by `Λ^i dθ⁻¹` is part of the operator. For `G = ℂ^×`,
  trivial `ρ` and `F` and `I_ρ = θ_F = 1`, `H⁰` and `H¹` are one-dimensional and
  `dθ = −1` on `𝔭`, the radial direction. So the value is `1 − (−1) = 2`; the
  coefficient operator alone would give `1 − 1 = 0`. The cohomology is that of the full
  `𝔤`, not of its quotient by the split centre; both sides change sign with `I_ρ`, and
  with `θ_F`. This holds for *all* admissible `ρ` of finite length, tempered or not.
  `TwistedEulerPoincareFunctionStatement` is the case `G = GL_n(ℂ)`, `θ = θ_{p,q}`,
  `K = U(n)`, `(F, θ_F) = (ξ, θ_ξ)` for an extension `θ_ξ` of `ξ` with `θ_ξ² = 1`, in which
  one `φ = φ^EP` has (i) and, simultaneously, with `Nδ = δ θ(δ)`:
  (ii) at every `δ` with `Nδ` regular semisimple and not elliptic (the Library's
  `IsRegular` and `IsElliptic` of `σ.twistedNorm δ`), the twisted orbital integral of
  `φ` is `0`, for every Haar measure on the twisted centralizer;
  (iii) at every `δ` with `Nδ` regular semisimple and elliptic, the twisted centralizer
  `I_δ` is compact, and `m · O_{δθ}(φ) = tr(ξ(δ) θ_ξ)` for every Haar measure on `I_δ` of
  total mass `m` with the compatible quotient measure; so the value is
  `tr(ξ(δ) θ_ξ)` for the measure of mass one. In the Library's normalization (an
  `OrbitMeasures` structure, a Haar measure of trace-form density `c`) the mass is
  `vol_c(I_δ)` and the value is `tr(ξ(δ) θ_ξ) / vol_c(I_δ)`; S11.7 (b) checks that
  `vol_c` is the same for all these twisted centralizers and all compact tori of `U(p, q)`.
  The value is the trace of `F = ξ`, not of `F^∨`: the coefficients are those of the
  trace identity, `H^*(𝔤, K; ρ ⊗ F)`, whose traces live at `χ_{F^∨}`, while the density
  of `μ` below is `tr(F(k) θ_F)`; the `n = 1` check after S11.7 confirms both this and
  the sign of the extension.
  In the generality of D11.1 the vanishing (ii) has two cases: at a `θ`-regular `δ` whose
  twisted class does not meet `K`, and at a `θ`-regular `δ ∈ K` whose twisted centralizer
  is not compact; and (iii) is the value `tr(F(δ) θ_F)` at a `θ`-regular `δ ∈ K` whose
  twisted centralizer is a compact torus `T` of mass one, with `φ` normalized by (i). The
  second case of (ii) does not occur for `GL_n(ℂ)` with `θ_{p,q}` (for `δ ∈ U(n)` with
  regular norm, `Nδ ∈ U(n)` is elliptic and `I_δ ≅ T_{Nδ}` is compact) nor for `U(p, q)`
  with `θ = 1` (a regular element of `K` lies in a compact Cartan subgroup, its
  centralizer, since `U(p, q)` has equal rank).
  `θ`-regularity and twisted orbital integrals on a general `G` would need
  definitions that the note does not have, so (ii) and (iii) are stated for
  `GL_n(ℂ)`, where the Library's `IsRegular`, `IsElliptic`, `twistedCentralizer` and
  `twistedOrbitalIntegral` give them. The value in (iii) is invariant under twisted
  conjugation: `ξ(x⁻¹ δ θ(x)) θ_ξ = ξ(x)⁻¹ ξ(δ) θ_ξ ξ(x)`.
  *Convention.* Labesse 1991, Proposition 12, p. 615, writes the identity with
  `H^i(𝔤, K; π ⊗ F̌)`, `F̌` the dual of his `F`; in the convention `H^*(𝔤, K; ρ ⊗ F)`
  used here the note's `F` is Labesse's `F̌`. Wigner's lemma gives `ep = 0` unless
  `χ_ρ = χ_{F^∨}`, the infinitesimal character of `F^∨` (S10.1; Borel–Wallach 2000,
  I.4.2, p. 15, and I.5.3 (ii), p. 17: `H^*(𝔤, K; U ⊗ V) = 0` for finite-dimensional
  `U` unless `χ_V = χ_{U^∨}`), so the multiplier is normalized by `α̂(χ_{F^∨}) = 1`.
  Clozel writes the condition and the normalization at `χ_ξ`. For `n = 1`,
  `ξ(z) = z/z̄` and `ρ = ξ^∨`, the tensor product `ρ ⊗ ξ` is trivial, so the twisted
  characteristic is non-zero at `χ_{ξ^∨}`, which differs from `χ_ξ`. The sign of the
  extension enters (i) and (iii) in the same way; the check after S11.7 fixes the
  normalization for `n = 1`: `μ = 2 dk` on `U(1)`, each ray has orbital integral `1`.
  Inputs: D11.1, D10.1, S10.1, S2.5, S8.5, S11.0, S11.1′–S11.1‴. Reduction to irreducible
  `F`: (i)–(iii) are additive along `θ_F`-stable filtrations of `F` (the long exact
  cohomology sequence commutes with the twisted operators, the alternating sum of the
  traces of an endomorphism of an exact sequence of finite-dimensional spaces is `0`, and
  twisted traces add), and the socle filtration is `θ_F`-stable. On a graded piece, an
  isotypic component of an irreducible `F_i ≅ F_i ∘ θ` splits into copies of
  `(F_i, ±θ_i)` with `θ_i² = 1`, and a pair of isotypic components exchanged by `θ_F`
  contributes `0` to both sides. So `φ` is a signed sum of the functions of irreducible
  `(F_i, θ_i)`, each with one infinitesimal character. (A `θ_F`-stable filtration alone
  does not give one infinitesimal character: for `G = ℝ_{>0}`, `θ(t) = t⁻¹`,
  `F(t) = diag(t, t⁻¹)` and `θ_F` the swap, `F` has no proper `θ_F`-stable submodule and
  two infinitesimal characters. For the trace clause (i) with the support condition no
  reduction is needed: a multiplier normalized at all the infinitesimal characters of the
  constituents of `F^∨`, which exists with any exponential type (a `W`-invariant polynomial
  times the transform of a concentrated `W`-invariant density), makes Labesse's argument
  work for every `F`, along a composition series of `ρ` as a `G ⋊ ⟨θ⟩`-module; this is the
  route of `LefschetzFunctionStatement`.) For irreducible `F`, route, with
  `μ = tr(F(k) θ_F) · det(1 − Ad(k ⋊ θ) | 𝔭) dk` on `K` and `φ_α = μ_α` (S11.0),
  `α̂(χ_{F^∨}) = 1`:
  (i) is Labesse 1991, Proposition 12 and its proof, pp. 615–616, for groups of
  Harish-Chandra's class, not necessarily connected, and an automorphism of finite order
  preserving `K`: the twisted Euler–Poincaré principle gives
  `tr(ρ(μ) I_ρ) = ∑ (-1)^i tr(θ | Hom_K(Λ^i 𝔭 ⊗ F^∨, ρ))`, the density of `μ` being
  `Σ (-1)^i tr(Λ^i Ad(k ⋊ θ)|𝔭) tr(F(k) θ_F)` (Labesse's measure with density
  `k ↦ conj χ_{P,F}(αk)`, p. 616; `det(1 − A) = Σ (−1)^i tr Λ^i A`, Proposition 1,
  p. 609, and Clozel–Labesse 1999, p. 121); Proposition 4, p. 611, regularizes `μ`
  (M1), and Wigner's lemma removes the other infinitesimal characters. Clozel 1991,
  Proposition 3.7 and its proof, pp. 114–116, is the same argument for `GL_n(ℂ)` (the
  twisted Euler–Poincaré principle, p. 115, for an arbitrary admissible module). The
  support condition is (M3) with `r(α)` small, `K` being compact.
  Groups of the linear class outside Harish-Chandra's class (not `R.IsInnerType`, for
  instance `O(J, ℝ)` of §1.7): (i) is derived from Proposition 12 for the identity
  component `G⁰`, which is connected and of Harish-Chandra's class. With `K⁰ = K ∩ G⁰` and
  `Γ = K / K⁰ = G / G⁰`, `H^*(𝔤, K; ρ ⊗ F)` is the image of the averaging projection over
  `Γ` on `H^*(𝔤, K⁰; ρ ⊗ F)`, which commutes with the twisted operator; each coset `γ`
  contains `k_γ` with `k_γ ⋊ θ` of finite order, and `γ T` is the twisted operator of the
  finite-order automorphism `β_γ = Ad(k_γ) ∘ θ` of `G⁰`; splitting `ρ` and `F` under the
  central element `(k_γ ⋊ θ)^{m_γ}` gives twisted functions `f_γ` on `G⁰`, and
  `φ(g) = |Γ|⁻¹ f_γ(g k_γ⁻¹)` on `G⁰ k_γ` (the module `LefschetzFunctionStatement.md`
  gives the details).
  The orbital integrals: Clozel–Labesse 2011 (*Orbital integrals and distributions*, Clay
  Math. Proc. 13, pp. 107–115) states (ii) and (iii) for irreducible `θ`-stable
  coefficients with a chosen extension and no connectedness of centralizers: Theorem 2.2,
  p. 109 (orbital integrals of a measure on `K ⋊ θ` with a general density, under
  Assumption 2.1, p. 108), Lemma 3.2, p. 111 (independence of the multiplier, by the
  density theorem of Kottwitz–Rogawski with Delorme–Mezo), Proposition 3.3, p. 112
  (`vol(I_{δ₁} \ K) tr F(δ₁)` if `δ` is twisted conjugate to `δ₁ ∈ K ⋊ θ`, `0` otherwise),
  and Theorem 5.1, pp. 113–114, for `F = E ⊗ E` with `g` acting by `E(g) ⊗ E(θ(g))` and
  the flip as extension. Clozel–Labesse 1999, Théorème A.1.1, p. 121, is the earlier
  form, for trivial coefficients (twisted orbital integral `0` when the stable twisted
  centralizer has no discrete series, `1` for an anisotropic torus with its normalized
  measure); its proof, pp. 121–122, asserts without argument that the orbital integrals do
  not depend on the multiplier, and §4 of the paper of 2011 corrects its signs at singular
  elements. Clozel 1991, p. 125, states the value with coefficients up to sign. The
  Library's route to the independence is step (1) below (Casimir multipliers and twisted
  commutators in `R(𝔤, K)`, no density theorem); Lemma 3.2 of 2011 is the printed
  alternative, which needs the density theorem. Steps (2) and (3) follow Proposition 3.3
  in the generality of D11.1.
  (1) *Independence of the multiplier.* In `R(𝔤, K)` modulo the twisted commutators
  `a * b − b * θ_*(a)`, the class of `μ` is the Lefschetz class of `(F^∨, θ)` computed on
  the relative Koszul resolution `R(𝔤, K) ⊗_{R(K)} (Λ^i 𝔭 ⊗ F^∨)` of `F^∨` (the class of
  an induced module `R(𝔤, K) ⊗_{R(K)} W` is the measure `tr(k ⋊ θ | W^∨) dk`), and two
  lifts of an endomorphism to the resolution have the same class. A central `z` acts on
  `F^∨` by `χ_{F^∨}(z)`, so `(z − χ_{F^∨}(z)) μ` is a finite sum of twisted commutators.
  A shorter way to the same relation for `z = Ω`, still to be checked in detail: Kuga's
  formula with the formal adjoint `δ` (Borel–Wallach 2000, II.2.5) is the algebraic
  identity `dδ + δd = χ_F(Ω) − Ω` on `Hom_K(Λ^• 𝔭, V ⊗ F)`, natural in the
  `(𝔤, K)`-module `V`; for `V = R(𝔤, K) e` it writes `(Ω − χ_{F^∨}(Ω)) μ` as the
  supertrace of a supercommutator, with no resolution and no comparison of lifts. The
  Library inputs of this step are `wignerHomotopy_identity` and
  `wignerHomotopy_mem_relativeCochains` (module
  `Langlands.Representation.Archimedean.WignerLemma`; `EquivariantWignerStatement`, proved
  in `EquivariantWignerProof`), and the twisted cocentre of an algebra with an
  automorphism, the twisted Hattori–Stallings trace of an endomorphism of a finitely
  generated projective module with its trace property, idempotent corners, and the
  vanishing of the twisted trace of the alternating sum of a null-homotopic endomorphism
  of a bounded complex; those algebraic items are stated outside this note. The relation
  "`(Ω − χ_{F^∨}(Ω)) μ` is a finite sum of twisted commutators in `R(𝔤, K)`" is the item
  S11.0b. If
  `α̂(χ_{F^∨}) = 0`, then `α̂(χ) = (χ(Ω) − w) α̂'(χ)` with `w = χ_{F^∨}(Ω)` (S11.0), so
  `μ_α = ((Ω − w) * μ)_{α'}` by (M2), a sum of terms `a * ψ − ψ * θ_*(a)` with
  `a ∈ R(𝔤, K)` and `ψ ∈ C_c^∞(G)`, again by (M2). A twisted orbital integral vanishes on
  such a term (the change of variable `x ↦ k x` under the integral over `I_δ \ G`,
  differentiated for the derivatives in `a`, and `O_{δθ} ∘ θ_* = O_{δθ}`). So the twisted
  orbital integrals of `φ_α` depend only on `α̂(χ_{F^∨})`; the independence is claimed
  for the Casimir family only.
  (2) *Vanishing.* For `GL_n(ℂ)` the twisted class of `δ` meets `K` exactly when `Nδ`
  is elliptic: if `δ ∈ U(n)`, then `Nδ ∈ U(n)`; conversely, `Nδ = (δ ⋊ θ)²` lies in the
  twisted centralizer `I_δ` (`(Nδ)⁻¹ δ θ(Nδ) = δ`), which is compact for a regular
  elliptic norm (Clozel 1991, p. 124: `I_δ ≅ T_{Nδ}`, the elliptic torus), so `δ ⋊ θ`
  generates a relatively compact subgroup of `G ⋊ ⟨θ⟩`, which is conjugate into its
  maximal compact subgroup `K ⋊ ⟨θ⟩` by an element of `G`; that is, `δ` is twisted
  conjugate into `K`. The twisted class of a `θ`-regular `δ` is closed (Clozel–Labesse
  1999, p. 121, for the `θ`-semisimple classes). If `Nδ` is not elliptic, the class
  misses `K`, so it has positive distance from `K`; by (M3) a multiplier of small radius
  gives a function that vanishes on it, and step (1) gives (ii). In the generality of
  D11.1 this is the first case of (ii); the second follows from it: a `θ`-regular `δ ∈ K`
  with non-compact twisted centralizer is a limit of regular points of the same twisted
  Cartan subset whose classes miss `K`, and regular twisted orbital integrals are
  continuous along it (S11.1′).
  (3) *Values.* Let `t ∈ K` with `Nt` regular semisimple, so `I_t` is compact. Its Lie
  algebra `𝔦`, the fixed space of `Ad(t ⋊ θ)` on `𝔤`, lies in `𝔨`: `Ad(t ⋊ θ)` preserves
  `𝔨` and `𝔭`, and a fixed `X ∈ 𝔭`, `X ≠ 0`, would give the unbounded subgroup
  `exp(ℝX) ⊂ I_t`. For a test function `β` on a neighbourhood of `t` in a slice of
  `θ`-regular elements of `K` transversal to the twisted classes, Weyl integration for
  twisted conjugation on `G` writes `∫ β(t') |det(1 − Ad(t' ⋊ θ) | 𝔤/𝔦)| O_{t'θ}(φ_α) dt'`
  as `∫_G φ_α B dμG` (S11.1″), with `B` smooth, bounded and invariant under twisted
  conjugation; `B` is smooth by the properness of S11.1′, which also gives the continuity
  of `t' ↦ O_{t'θ}(φ_α)` on the regular part. By (M4) the integral tends to `∫_K B dμ`
  along multipliers `α_j` with `α̂_j(χ_{F^∨}) = 1`, and Weyl integration for twisted
  conjugation on the compact group `K` (S11.1″) computes it, since twisted conjugates
  under `G` lying in `K` are twisted conjugates under `K` (S11.1‴; Clozel–Labesse 1999,
  p. 121), which makes the fibres and the Weyl groups on `G` and on `K` agree. With
  distributional multipliers (S11.0) the division of step (1) applied to
  `α − α̂(χ_{F^∨}) δ₀` gives `∫_G φ_α B dμG = α̂(χ_{F^∨}) ∫_K B dμ` exactly, without (M4).
  The identity holds for almost every `t'`, hence for every `t'` by continuity. The Haar
  measure `μG` cancels against the normalization of `φ_α` by (i). With `𝔤/𝔦 = 𝔨/𝔦 ⊕ 𝔭`
  and step (1), the
  comparison gives `m · O_{tθ}(φ) = tr(F(t) θ_F) · det(1 − Ad(t ⋊ θ) | 𝔭) /
  |det(1 − Ad(t ⋊ θ) | 𝔭)|`. The determinant is positive: `Ad(t ⋊ θ)` is an orthogonal
  map of `𝔭` for `B` without fixed vector, its non-real eigenvalues on `𝔭` come in conjugate pairs with product
  `|1 − λ|² > 0`, the eigenvalue `−1` contributes `2`, and `1` is not an eigenvalue since
  `𝔦 ⊆ 𝔨`. This is (iii) at `δ = t`, and at every `δ` with regular elliptic norm by step
  (2) and the invariance of both sides. No wave front set is used. The same computation
  with trivial `F` is the one printed on p. 121: the Jacobian of `(x, k) ↦ x⁻¹ k θ(x)`
  is `det(1 − k ⋊ θ | 𝔤/𝔨)`, and the orbital integral is `vol(T \ K) = 1`.
  (4) *Consumers.* `HasTwistedTracesOfWeight` is (i) with S11.2–S11.4 (§5.5). The value
  in (iii) depends on `δ` through `tr ξ_U(Nδ)` only (S11.7 (0)), which gives
  `HasEllipticTwistedOrbitalIntegrals`; the descent uses it for two points with the
  same regular norm (`realOrbitalIntegral_eq_of_sameRegularNorm` in
  `Langlands/Shimura/Unitary/HarrisClozelSignOrbitalProduct.lean`). `IsAssociated`
  compares the two explicit values (S11.7 (b)).
  Source: as stated in (i)–(4).
- S11.1′ `TwistedOrbitProperStatement`, S11.1″ `TwistedWeylIntegrationStatement` and
  S11.1‴ `TwistedConjugacyInKStatement`: the geometric inputs of steps (2) and (3) of
  S11.1. They are stated for `G = GL_n(ℂ)`, `θ = θ_{p,q}`, `K = U(n)`, where the
  Library's `IsRegular`, `twistedCentralizer`, `twistedCentralizerLie` and
  `IsTwistedConjugate` give `θ`-regularity and the twisted torus; the case of `U(p, q)`
  with `θ = 1`, used by S10.5′, has the same statements and proofs.
  S11.1′: let `C ⊂ K` be compact with `Nt` regular semisimple for every `t ∈ C` (for
  instance a compact subset of the regular part of a twisted torus `T δ₀`, `δ₀ ∈ K`
  `θ`-regular, `T = I_{δ₀}`). Then `{(x, t) ∈ G × C : x⁻¹ t θ(x) ∈ Q}` is compact for
  every compact `Q ⊂ G`: the map `(x, t) ↦ x⁻¹ t θ(x)` is proper on `G × C`, hence on
  `T \ G × C` (`T` is compact). So the union of the twisted classes of the points of `C`
  is closed, and, since the twisted centralizer of every regular `t ∈ T δ₀` is `T`,
  `t ↦ O_{tθ}(φ)` is continuous on the regular part of `T δ₀` for continuous compactly
  supported `φ` (dominated convergence on `T \ G`); the module states the properness
  and the closedness. Route: write `x = k exp(X)`, `k ∈ K`, `X ∈ 𝔭`; then
  `x⁻¹ t θ(x) = t' exp(−Ad(t'⁻¹) X) exp(dθ X)` with `t' = k⁻¹ t θ(k)` in the compact set
  `K · C` of twisted `K`-conjugates. The twisted centralizer of `t'` is compact, so its
  Lie algebra, the fixed space of `Ad(t' ⋊ θ)`, lies in `𝔨` (step (3) of S11.1), and
  `X ↦ Ad(t'⁻¹) X − dθ X` is injective on `𝔭`, with a lower bound `c |X|` uniform on the
  compact set. In the symmetric space `G/K`, which has non-positive curvature,
  `d(exp(Y) o, exp(Z) o) ≥ |Y − Z|`; so the `𝔭`-component of `x⁻¹ t θ(x)` has length at
  least `c |X|`, and `X` stays bounded when `x⁻¹ t θ(x) ∈ Q`. For `θ = 1` this is
  Harish-Chandra's compactness lemma for a compact Cartan subgroup; no available source
  prints the twisted case.
  S11.1″: for a Haar measure `μG` on `G`, a Haar measure `dt` on `T = I_{δ₀}` (`δ₀ ∈ K`,
  `θ`-regular) and a continuous `f` with compact support in the set of twisted conjugates
  of the regular part of `T δ₀`,
  `dt(T) ∫_G f dμG = ∫_T D(tδ₀) w(tδ₀)⁻¹ ∫_G f(x⁻¹ t δ₀ θ(x)) dμG(x) dt`, with
  `D(t) = |det(1 − Ad(t ⋊ θ) | 𝔤/𝔱)|` and `w(t)` the number of `s ∈ T` with `s δ₀`
  twisted conjugate to `t` under `G`; and the same on `K` with a Haar measure of `K`,
  `𝔨/𝔱` and twisted conjugacy under `K`. The inner integral over `G` is `dt(T)` times
  the integral over `T \ G` (the integrand is left `T`-invariant because `T` is abelian
  and fixes `δ₀` under twisted conjugation), so this is the usual form of the Weyl
  integration formula for the map `T \ G × (T δ₀)^reg → G`. `D(t)` is the absolute value
  of the coefficient of `X^{dim 𝔱}` in the characteristic polynomial of
  `1 − Ad(t ⋊ θ)` on `𝔤`, which is semisimple with kernel `𝔱` at regular `t`. Route:
  the map is a submersion at regular points with Jacobian `D(t)` (the differential of
  `(x, t) ↦ x⁻¹ t θ(x)` at `(1, t)` is `(X, H) ↦ (Ad(t ⋊ θ) − 1) X + H` in the chart
  `y ↦ y t`), with finite fibres of cardinality `w(t)` over its image `Ω`, which is open.
  The map is proper as a map to `Ω`, not to `G`: over a compact `Q ⊂ Ω` the norms `N(tδ₀)`
  have characteristic polynomials in the compact set of those of the norms of `Q`, all
  separable, so the parameters `t` lie in a compact set with regular norms, and S11.1′
  applies. The change of variables formula on the covering gives the identity. For `θ = 1`
  this is the part of Harish-Chandra's integration formula at a compact Cartan subgroup
  (S13.10 is its unitary form, for stable classes). Source: Waldspurger, *La formule des
  traces locale tordue*, arXiv:1205.1100v2, §4.1, pp. 102–103, prints the twisted Weyl
  integration formula over local fields of characteristic zero (§1.1, p. 3). With
  `F = ℝ`, on `GL_n(ℂ)` the action `z ↦ 1/z̄` of `θ` on the torus `T_W ≅ (ℂ^×)^n`
  centralizing `T` makes `T_W/(1 − θ)T_W` represented by `T δ₀`, and `w(t)` is Waldspurger's
  `|W^G(T̃)|` at strongly regular points; on `K` the restriction `y ↦ J y J` of `θ` acts
  trivially on `T`, and right translation by `J` turns twisted conjugation into
  conjugation, giving Weyl's formula on `U(n)`. Clozel–Labesse 1999, p. 121, uses the
  change of variables, with normal Jacobian `det(1 − k ⋊ θ | 𝔤/𝔨)`, in the Lefschetz
  computation.
  S11.1‴: if `k, k' ∈ K` and `k' = x⁻¹ k θ(x)` with `x ∈ G`, then `k' = y⁻¹ k θ(y)` with
  `y ∈ K`. Route: write `x = y exp(X)`, `y ∈ K`, `X ∈ 𝔭`, and `k₁ = y⁻¹ k θ(y) ∈ K`, so
  `exp(−X) k₁ exp(dθ X) = k'`. The Cartan involution fixes `k₁`, `k'` and commutes with
  `θ`, so `exp(X) k₁ exp(−dθ X) = k'` as well; equating, `exp(2X) k₁ = k₁ exp(2 dθ X)`,
  that is `exp(2X) = exp(2 Ad(k₁) dθ X)`, and injectivity of `exp` on `𝔭` gives
  `Ad(k₁) dθ X = X`; then `exp(−X) k₁ exp(dθ X) = k₁`, so `k' = k₁`. Source:
  Clozel–Labesse 1999, p. 121, states it for the twisted classes it uses.
  Inputs: D1.1, D3.2, `Langlands.Shimura.ClozelRealPlace` definitions.
- S11.2 `ComplexRegularUnitaryStatement`: (1) some unitary irreducible representation
  `π_κ` of `GL_n(ℂ)` has the infinitesimal character of highest weight `wt`
  (`HasInfinitesimalCharacterOfWeight`); (2) any two such representations are unitarily
  equivalent; (3) `Π ∘ θ ≅ Π`, by a unitary operator, for every such `Π` and every
  `θ(g) = σ(g)⁻¹` with `σ(X) = J X* J` as above. The Lean statement consists of (1)–(3).
  The derivation also shows that `π_κ` is tempered and unitarily induced from a unitary
  character of the diagonal torus (Clozel 1991, (3.3)–(3.5), p. 109). These two facts are a
  description of `π_κ` that the Lean statement does not contain, and no item of WP11 uses
  them. §5.5 and §5.6 use (2), and the vanishing in S11.4 covers every unitary irreducible
  representation without the infinitesimal character of `wt`.
  The proof in `ComplexRegularUnitaryProof` puts `λ = −w₀κ + ρ`. For (1),
  `complexUnitaryPrincipalSeriesModel` gives a unitary irreducible Hilbert model
  for the principal series whose inducing characters have exponent zero and weights
  `2λ_i`. The two central characters give the required infinitesimal character.
  For (2), apply the Langlands classification to the Harish-Chandra module of `Π`.
  The infinitesimal character determines the two lists of parameters up to permutation.
  A nontrivial relative permutation would violate Parthasarathy’s Dirac inequality
  on the lowest `U(n)`-type, since consecutive entries of `λ` differ by at least two.
  Thus the inducing characters are those of (1) up to order. The tempered standard
  module is irreducible, and reordering gives an isomorphic module
  (`complexRegularUnitaryPrincipalSeries`). The equivalence on `U(n)`-finite vectors
  yields a unitary equivalence by `exists_unitary_equiv_of_gk`.
  See Knapp (1994), Theorems 4–5, Vogan (1986), Theorems 4.9 and 6.4, and
  Borel–Wallach (2000), II.6.11–6.12. Badulescu–Renard (2010), Theorem 7.2 and
  Proposition 9.1, give another description via the classification of the unitary dual.
  For (3), `Π ∘ θ` is unitary irreducible with the same infinitesimal character,
  so (2) applies. The complexified differential of `θ` is
  `(A, B) ↦ (-J Bᵀ J, -J̄ Aᵀ J̄)` on `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` (real embedding `X ↦ (X, X̄)`),
  which exchanges the factors and applies the Chevalley involution and an inner
  automorphism, so `-w₀` applied to the exchanged weights gives back `wt`.
- S11.3 `TwistedIntertwinerScalarStatement` (scope: every real-linear algebra involution
  `σ` of `M_n(ℂ)` and `θ(g) = σ(g)⁻¹`, wider than the signature scope above): for a
  unitary topologically irreducible `Π` of `GL_n(ℂ)` with a non-zero bounded `A` such that
  `A Π(g) = Π(θ g) A`, there is a bounded `I_Π` with `I_Π Π(g) = Π(θ g) I_Π` and
  `I_Π² = 1`, and every bounded `A` with `A Π(g) = Π(θ g) A` is `c I_Π` with `c ∈ ℂ`.
  Inputs: D4.1, S2.3. Source: Wallach 1988, 1.2.1, pp. 20–21 (Schur's lemma for
  irreducible unitary representations). Applied to `A*A` and `AA*` it makes `A` a positive
  multiple of a unitary `U`. Since `θ² = 1`, `U²` intertwines `Π` with itself and is a scalar
  of modulus `1`, and its inverse square root gives `I_Π`. For every `A`, `I_Π A` commutes
  with `Π`, so `A = c I_Π`. Clozel 1991, §3.2, p. 110, uses the operator `I_θ` for the
  conjugation with respect to a real unitary group. Wallach 1988, 0.5.2–0.5.3, p. 11
  (Dixmier's lemma), gives the same on the Harish-Chandra module when `θ(U(n)) = U(n)`.
- S11.4 `TwistedEulerPoincareValueStatement`: for every unitary irreducible `Π` of
  `GL_n(ℂ)` (through a Hilbert representation isomorphic to it, with its Harish-Chandra
  module) and every intertwiner `I` of `Π` with `Π ∘ θ` with `I² = 1`,
  `ep(θ, Π ⊗ ξ; I, θ_ξ) = ±2^n` if `Π` has the infinitesimal character of highest weight
  `wt` (so `Π ≅ π_κ` by S11.2), and `ep(θ, Π ⊗ ξ; I, θ_ξ) = 0` otherwise. The vanishing
  holds for all unitary irreducible representations, not only for the tempered ones.
  Inputs: D10.1, S10.1, S11.2. Source: Clozel 1991, Proposition 3.5 with (3.10)–(3.12)
  and its proof, pp. 110–113 (for the cohomology of
  `(𝔤/𝔷, K)`, `𝔷` the split centre, the value is `ε 2^{n-1}`, and the Künneth factor
  `ℂ ⊕ ℂ[-1]` of `𝔷`, on which the cochain operator of S11.1 acts by `+1` and `-1`
  because `dθ = −1` on `𝔷`, multiplies it by `2`). The value follows from (3.13)–(3.15),
  pp. 112–113, with Clozel's `ξ` taken to be the coefficient whose dual has highest weight
  `wt`. For `𝔮 = 𝔟₀ × ᵗ𝔟₀` (p. 111) the highest line `H⁰(𝔫, ξ^∨)` is the character
  `λ_k(z) = (z̄/z)^{κ(n-1-k)}`. Then `χ = λ ρ(𝔫)` has `χ_k(z) = z^{x_k} z̄^{-x_k}`,
  `x_k = -κ(n-1-k) + (n-1)/2 - k`, and `Ind χ` has the infinitesimal character of `wt`.
  So `Π ≅ Ind χ ≅ A_𝔮(λ)` by S11.2 and (3.13), and (3.14)–(3.15) with the sign computation
  on p. 113 give `ε (-1)^R 2^n`. The pair `(m_ι, m_ῑ)` printed in (3.6)–(3.7) for these
  characters is `wt`, the highest weight of `ξ^∨`, not of `ξ`. For `n = 1`, `κ(0) = 1` it is
  the character `z̄/z = π_κ`, whose tensor product with `π_κ` has no cohomology. The
  vanishing follows from Borel–Wallach 2000, I.4.1–4.2, p. 15:
  `H^q(𝔤, 𝔨; ξ ⊗ Π_K) = 0` when the infinitesimal character of `Π` differs from the one of
  `ξ^∨`, which has highest weight `wt`. Wallach 1988, 3.4.10–3.4.11, pp. 85–86, makes `Π`
  admissible with irreducible Harish-Chandra module, and Dixmier's lemma (0.5.2, p. 11)
  gives it an infinitesimal character. Clozel's tempered vanishing (3.17), p. 114 (a tempered
  `ρ` with non-zero cohomology is some `A_𝔟(λ')`, and Wigner's lemma forces `λ' = λ`) is
  the special case of tempered `ρ`.
- S11.5 `TwistedPseudoCoefficientStatement`: for every Haar measure `μG`, every function
  `φ` on `GL_n(ℂ)` with the Lefschetz identity `tr(ρ(φ) I_ρ) = ep(θ, ρ ⊗ ξ; I_ρ, θ_ξ)` for
  all admissible `ρ` of finite length (for instance `φ^EP` of S11.1 for `μG`) and every `I`
  as in S11.4, the function `φ_I = ep(θ, π_κ ⊗ ξ; I, θ_ξ)⁻¹ φ` satisfies
  `tr(π_κ(φ_I) I) = 1` and `tr(ρ(φ_I) I_ρ) = 0` for every unitary irreducible `ρ` without
  the infinitesimal character of `wt` and every `I_ρ` with `I_ρ² = 1`. For every
  `θ`-stable admissible `ρ` of finite length,
  `tr(ρ(φ_I) I_ρ) = ep(θ, ρ ⊗ ξ; I_ρ, θ_ξ) / ep(θ, π_κ ⊗ ξ; I, θ_ξ)`. For an arbitrary
  such `φ` this is a statement about traces only: changing `φ` on a Haar-null set changes
  no trace, so the identity does not make `φ` smooth. When `φ` is smooth, compactly
  supported and bi-`K`-finite, as `φ^EP` of S11.1 is, `φ_I` is a twisted pseudo-coefficient
  of `(π_κ, I)` in the sense of Clozel 1991, (3.16), p. 113. Its vanishing then holds on all
  unitary irreducibles other than `π_κ`, not only on the tempered ones.
  For a fixed witness `φ^EP`, `φ_{-I} = -φ_I`. The normalized twisted traces
  `tr(ρ(φ_I) I_ρ)`, each formed with the Haar measure `μG` for which `φ_I` is built, are
  the quotients of `ep` values above. Hence they do not depend on `θ_ξ`, because both
  `ep` factors change sign with `θ_ξ`, and they are invariant under rescaling `μG`: the
  target trace is `1` for every Haar measure (Clozel 1991, (3.16), p. 113, and
  Proposition 3.6, p. 114). The function `φ_I` itself depends on the witness
  chosen in S11.1, which S11.1 grants separately for each `θ_ξ` and each `μG`. For
  `G = ℂˣ`, `θ(z) = 1/z̄`, trivial `ξ` and trivial target character, a non-zero radial
  smooth function of radial integral zero, supported in an annulus, has twisted trace `0`
  on every `θ`-stable irreducible representation (these are trivial in the radial
  direction). Adding it to `−φ^EP` gives another witness for `−θ_ξ`, and the two
  normalized functions differ. With coherent choices, `−φ^EP` for `−θ_ξ` and, when `μG`
  is multiplied by a constant `c > 0`, `c⁻¹φ^EP` for `cμG` (both witnesses by S11.1:
  for `−θ_ξ` both sides of its identity change sign; for `cμG` the operator
  `ρ(c⁻¹φ^EP)` formed with `cμG` equals `ρ(φ^EP)` formed with `μG`), the function `φ_I`
  does not depend on `θ_ξ` and is multiplied by `c⁻¹`. For a witness chosen otherwise
  for `cμG`, the function need not be `c⁻¹φ_I`, while its normalized traces are the same.
  The construction of S11.1
  allows such a choice: the measure `μ` of S11.1 is linear in the extension and changes
  sign with `θ_ξ`, so one multiplier gives `φ^EP` and `−φ^EP` (Clozel 1991, Propositions
  3.6–3.7, pp. 114–116, takes the same multiplier `a` for both signs in `ψ = a * ψ_V`).
  The scalar between the two normalizations is `ep(θ, π_κ ⊗ ξ; I, θ_ξ)⁻¹ = ±2^{-n}`.
  B12.5 and B12.6 do not use S11.5: S11.7 fixes the scalar of `φ^EP` by explicit
  orbital integrals, and its `φ` is `φ_{I₀}` for the intertwiner `I₀` named there.
  Inputs: S11.1, S11.4. Source: Clozel 1991, (3.16), and Proposition 3.6 with its proof,
  pp. 113–114.
- S11.6 `BaseChangeTransferIntertwinerStatement` (a statement of real base change,
  kept with its sources; S11.7, B12.5 and B12.6 do not use it): let `U = U(p,q)`,
  `p + q = n`. For
  every tempered `L`-packet `p` of `U`, with base change `π_p` (a `θ`-stable tempered
  representation of `GL_n(ℂ)`), there is an intertwiner `I_p^tr` of `π_p` with
  `π_p ∘ θ`, `(I_p^tr)² = 1`, such that for all Haar measures `μG`, `μU` and all
  bi-finite test functions `φ₀` on `GL_n(ℂ)` and `f₀` on `U` with
  `IsAssociated μG μU φ₀ f₀`, `∑_{ρ ∈ p} tr ρ(f₀) = tr(π_p(φ₀) I_p^tr)`. The identity is
  unchanged under `μG ↦ a μG`, `φ₀ ↦ a⁻¹ φ₀` (likewise for `μU`, `f₀`), and `IsAssociated`
  is unchanged under a common change of the density `c` of the orbit measures (both sides
  of each matching are multiplied by one factor), so the identity is one statement for
  all normalizations. Inputs: D11.1, D5.1, S2.5. Source: Clozel 1991, proof of Lemma 3.10,
  p. 119 (`trace p(f₀) = trace(π(φ) I_θ)` "pour une normalisation convenable de `I_θ`"),
  deduced there from the character identities of real base change and the Weyl
  integration formula. Of its two references, Clozel 1982 (reference [8] there) is
  readable and gives the definition of base change as restriction of parameters (Ch. 1,
  §3, pp. 50–51); the character identities for every tempered packet and the
  normalization of the transfer intertwiner rest on A. Bouaziz, *Relèvement des
  caractères d'un groupe endoscopique pour le changement de base C/R*, Astérisque
  171–172 (1989), 163–194 (reference [7] there), which is **missing**.
- S11.6′ `BaseChangeRegularFiberStatement` (a statement of real base change, kept
  with its route; S11.7, B12.5 and B12.6 do not use it): let `U = U(p,q)`, `p + q = n`,
  and let
  `Π_ℝ` be the `L`-packet of discrete series `ρ` of `U` with
  `H^{pq}(𝔲, K; ρ ⊗ ξ_U) ≠ 0`, whose base change is `π_κ` (Clozel 1991, Lemmas 3.8–3.9,
  pp. 116–118). For every tempered `L`-packet `p` of `U` whose base change `π_p` (S11.6)
  is isomorphic to `π_κ`, `p = Π_ℝ`. Route, in four steps.
  (1) *Packets and parameters.* The tempered `L`-packets of `U` are the sets `Π_φ` of
  the bounded admissible parameters `φ : W_ℝ → ᴸU`, up to `Û`-conjugacy. Packets of
  non-conjugate parameters are disjoint, and `Π_φ` consists of discrete series exactly
  when `φ(W_ℝ)` lies in no proper parabolic subgroup of `ᴸU`; for a complex group every
  packet is a single representation (Langlands 1973, pp. 1–2 and conditions (i), (v),
  (vi), pp. 27–28; disjointness, Lemma 3.14, p. 52; exhaustion, Lemma 4.2, p. 58).
  (2) *Base change is restriction.* The base change of `Π_φ` is the representation of
  `U(ℂ) = GL_n(ℂ)` whose parameter is the restriction of `φ` to `W_ℂ = ℂ^×`, with values in
  `Û = GL_n(ℂ)` (Clozel 1982, Ch. 1, §3, Proposition 1.1 and the definition after it,
  pp. 50–51). By S11.2, `π_κ` is induced from the unitary characters
  `z ↦ z^{x_i} z̄^{-x_i}` of the diagonal torus, with pairwise distinct `x_i`
  (`2x_i ∈ ℤ`). So its parameter is `ψ_κ(z) = diag(z^{x_i} z̄^{-x_i})`, with values in
  the diagonal torus `T̂`. It is regular: since the `x_i` are distinct, the centralizer
  of `ψ_κ(ℂ^×)` in `Û` is `T̂`. And `ψ_κ(z̄) = ψ_κ(z)⁻¹`. If `π_p ≅ π_κ` and `p = Π_φ`,
  then after conjugating `φ`, `φ|_{ℂ^×} = ψ_κ`.
  (3) *A parameter with this restriction is discrete* (an elementary argument given
  here). `φ(j)` normalizes the centralizer `T̂` of `ψ_κ(ℂ^×)`, because
  `φ(j) ψ_κ(z) φ(j)⁻¹ = ψ_κ(z̄)`. In `ᴸU`, `j` acts on `T̂ ⊂ GL_n(ℂ)` by
  `t ↦ w₀(t)⁻¹`, that is, by `−w₀` on `X_*(T̂)`. So `Ad φ(j)` acts on `X_*(T̂)` by
  `A = w ∘ (−w₀)` for some `w` in the Weyl group `S_n`. Writing `x = (x_i)`,
  `Ad φ(j)(ψ_κ(z)) = z^{Ax} z̄^{-Ax}` must equal `ψ_κ(z̄) = z^{-x} z̄^{x}`, so `Ax = −x`,
  that is, `w w₀ x = x`. Since `x` is regular, `w w₀ = 1` and `A = −1`. Let `P^∧` be a
  parabolic subgroup of `Û` normalized by `φ(W_ℝ)` and containing `φ(ℂ^×)`. A maximal
  torus of `P^∧` containing `ψ_κ(ℂ^×)` lies in its centralizer `T̂`, hence equals `T̂`.
  So `P^∧ = P(λ)` for a cocharacter `λ ∈ X_*(T̂)`, and `Ad φ(j)` carries it to
  `P(Aλ) = P(−λ)`, the opposite parabolic. These agree only for `P(λ) = Û`. So `φ(W_ℝ)`
  lies in no proper parabolic subgroup of `ᴸU`, and `φ` is discrete.
  (4) *Discrete parameters are determined by their restriction.* Discrete admissible
  parameters are determined up to conjugacy by their restriction to `ℂ^×` (Clozel 1982,
  Proposition 6.5, p. 93). It is stated there for the `L`-group of an anisotropic group;
  inner forms have the same `L`-group (Clozel 1982, Ch. 1, §2, p. 48), and a discrete
  parameter is admissible for every inner form, since no proper parabolic subgroup
  contains its image. The parameter of `Π_ℝ` is discrete by (1) and restricts to `ψ_κ`
  by (2). So `φ` is conjugate to it, and `p = Π_ℝ` by (1).
  Inputs: S11.2, S11.6. Source: as stated in (1)–(4).
- S11.7 `UnitaryEulerPoincareAssociationStatement`: let `U = U(p,q)`, `p + q = n`,
  with maximal compact subgroup `K_U = U(p) × U(q)`, `N = binom(n, p)`, Haar measures
  `μG`, `μU`, and an extension `θ_ξ` of `ξ` with `θ_ξ² = 1`. Write `Nδ = δ θ(δ)` for the
  norm of `δ ∈ GL_n(ℂ)` (the square of `δ ⋊ θ`; the Library's `σ.twistedNorm δ`), and
  `ξ_U` also for the holomorphic representation of `GL_n(ℂ) = U(ℂ)` of highest weight
  `κ`, whose restriction to `U` is `ξ_U`. Let `φ^EP` be any function with (i)–(iii) of
  S11.1 for `μG` and `(ξ, θ_ξ)`, and `f^EP` any function with (i)–(iii) of S10.5′ for
  `U`, `μU` and `ξ_U`; for `U = U(n)` take `f^EP = tr ξ_U / μU(U(n))`. Put
  `f = ((-1)^{pq} / N) f^EP` and `φ = ε (-1)^{pq} 2^{-n} φ^EP`, with `ε` from (0). Then,
  *for this pair* `(φ, f)` and simultaneously:
  (0) there is `ε = ε(θ_ξ) ∈ {±1}` with `tr(ξ(δ) θ_ξ) = ε tr ξ_U(Nδ)` for every
  `δ ∈ GL_n(ℂ)`, and `ε(−θ_ξ) = −ε(θ_ξ)`;
  (a) `trace ρ(f) = ((-1)^{pq} / N) · ep(𝔲, K_U; ρ ⊗ ξ_U)` for every admissible `ρ` of
  finite length (the identity of Clozel 1991, Corollary 3.11, p. 118, for Clozel's `f`);
  (b) association, (3.19) and (4.15)(i), in the Library's normalization (`IsAssociated`:
  stable sums `∑_i O_{γ_i}` over complete sets of representatives, orbit measures of one
  common trace-form density `c`): at regular semisimple `γ ∈ U`, `SO_γ(f) = 0` if `γ` is
  not a norm and `SO_γ(f) = SO_{δθ}(φ)` if `γ = N δ`; and the twisted orbital integrals
  of `φ` vanish at `θ`-regular `δ` whose norm is not conjugate to a point of `U`;
  (c) *individual twisted orbital integrals*, for the Library's quotient measures with a
  common trace-form density `c` (`OrbitMeasures`): (c1) `O_{δθ}(φ) = 0` at every
  `θ`-regular `δ` whose norm is not elliptic; (c2) at a `θ`-regular `δ` with elliptic
  norm `γ = Nδ`, `O_{δ'θ}(φ)` takes the same value at every `δ'` in the stable
  `θ`-class of `δ`, and this value is `2^{-n} SO_{δθ}(φ) = 2^{-n} SO_γ(f)`;
  (d) the individual form of (4.15)(ii): the twisted orbital integrals of `φ` vanish at
  `θ`-regular `δ` whose norm does not come from `U` (Clozel 1991, (4.15)(ii), p. 125, asks
  for the vanishing of the stable twisted orbital integrals there, and p. 126 says: "(ii)
  est automatiquement vérifié si les fonctions `φ_v`, pour `v | ∞`, sont des fonctions
  d'Euler-Poincaré tordues"; the individual vanishing comes from S11.1 (ii));
  (e) the orbital integrals of `f` and twisted orbital integrals of `φ` at regular points
  converge absolutely.
  *Lean form.* The Lean statement takes `J = signatureMatrix n p` and the consumer
  vocabulary (`OrbitMeasures`, `UnitaryStableClass`, `TwistedStableClass`, `IsAssociated`,
  `HasEllipticTwistedOrbitalIntegrals`). It assumes of `φ^EP` and `f^EP` only that they
  are continuous with compact support and have the orbital integrals (ii), (iii) of S11.1
  and of S10.5′ (hypotheses (L-ii), (L-iii), (E-ii), (E-iii)). Its conclusions are (0)
  in the form `tr(ξ(δ) θ_ξ) = ε tr ξ_U(γ)` at the `δ` whose norm is conjugate in
  `GL_n(ℂ)` to a point `γ ∈ U`, which needs no holomorphic extension of `ξ_U`; then (b)
  with (d) and (e) as `IsAssociated`, (c1) with the first part of (c2) as
  `HasEllipticTwistedOrbitalIntegrals`, and the value `2^{-n} SO_{δθ}(φ)` of (c2). The
  form of (0) above for every `δ` is not part of it: for `p = n = 2` and `δ` with rows
  `(0, 2)` and `(1, 0)`, `Nδ = diag(2, 1/2)` is conjugate to no point of `U(2)`. The
  orbital integrals use only that restricted form, since a regular elliptic norm is
  conjugate to a point of `U`. It holds for every `κ`. Clause (a) is not part of it: (a)
  is (i) of S10.5′ multiplied by the constant `(-1)^{pq}/N`, and §5.5 takes it from
  S10.5′. Nor is any trace of `φ`: the hypotheses on `φ^EP` concern orbital integrals
  only, and the identification of `φ` with the twisted pseudo-coefficient of S11.5 (*The
  scalar* below) needs a witness `φ^EP` of S11.1, smooth, compactly supported,
  bi-`K`-finite and with the Lefschetz identity (i). §5.5 takes the trace clause from
  S11.1 (i) and S11.4.
  Inputs: D10.1, D11.1, S10.5′, S11.1. Route, clause by clause.
  (0) As a representation of the real group `GL_n(ℂ)`, `ξ` is the dual of the
  representation of highest weight `wt = (-w₀κ, κ)` (the first factor of
  `𝔤𝔩_n × 𝔤𝔩_n` holomorphic, as in the Library's `baseChangeWeight`), so
  `ξ(g) ≅ ξ_U(g) ⊗ ξ_U^∨(ḡ)`. Since `θ(g) = J (g*)⁻¹ J` and `g ↦ ξ_U(J ḡ^{-T} J)` is
  isomorphic to `g ↦ ξ_U^∨(ḡ)`, `ξ ≅ ξ_U ⊗ (ξ_U ∘ θ)` on `V ⊗ V`. On this model the
  operator `T(v ⊗ w) = w ⊗ v` satisfies `T ξ(g) T⁻¹ = ξ(θ g)` and `T² = 1`, so
  `θ_ξ = ε T` with `ε = ±1` (Schur: `θ_ξ` is unique up to a scalar, and `θ_ξ² = 1`).
  For operators `X`, `Y` on `V`, `tr((X ⊗ Y) ∘ T) = tr(XY)`, hence
  `tr(ξ(δ) θ_ξ) = ε tr(ξ_U(δ) ξ_U(θ δ)) = ε tr ξ_U(δ θ(δ))`. For the flip extension of
  `E ⊗ E` this identity is printed in Clozel–Labesse 2011, §5, pp. 113–114
  (`trace F(δ) = trace E(γ)` with `γ = N g`). Combined with S11.1 (iii), it gives the
  sentence of Clozel 1991, p. 125, an application to elliptic orbital integrals: for
  non-trivial `ξ_v` the twisted orbital integrals of `φ_v` at `η` of regular elliptic
  norm are, up to sign, the character of the rational representation of `U(F_v)` into
  which `ξ_v` descends, at `N(η)`.
  (a) is (i) of S10.5′ multiplied by `(-1)^{pq} / N`. For `U = U(n)` it is Schur
  orthogonality (Knapp 1986, §I.5, pp. 14–23):
  `tr ρ(f) = μU(U(n))⁻¹ ∫ tr ξ_U(u) tr ρ(u) dμU(u)` is `1` for `ρ ≅ ξ_U^∨` and `0` for
  every other irreducible `ρ`, and `ep(𝔲, K_U; ρ ⊗ ξ_U) = dim Hom_{U(n)}(ℂ, ρ ⊗ ξ_U)`
  is the same number; additivity over composition series gives the finite-length case.
  The traces do not determine the function: on `U(2)`, adding the matrix coefficient
  `u ↦ u₁₂` to `f` changes no trace (its average over conjugation is `0`). So the
  choice is part of the statement, and it is the function prescribed in §5.6. Its
  orbital integrals are those of (ii), (iii) of S10.5′ by direct computation: at regular
  `γ`, `O_γ(tr ξ_U / μU(U(n))) = tr ξ_U(γ)` for the centralizer measure of mass one.
  *Measures.* At a regular `γ ∈ U` with elliptic norm and at a `θ`-regular `δ` with
  elliptic norm, the centralizer `T_γ` in `U` and the twisted centralizer
  `I_δ = {x : x⁻¹ δ θ(x) = δ}` are conjugates in `GL_n(ℂ)` of the diagonal torus
  `U(1)^n`: `T_γ` is the maximal compact subgroup of the centralizer `Z(γ) ≅ (ℂ^×)^n`,
  and `I_δ` lies in `Z(Nδ)`, because `x ∈ I_δ` commutes with `(δ ⋊ θ)² = Nδ`, and is
  compact of dimension `n` (Clozel 1991, p. 124: `I_δ ≅ T_{Nδ}`, the elliptic torus).
  Conjugation preserves the trace form `Re tr(XY)`, so for one density `c` all these
  centralizer measures (`OrbitMeasures`, `HasTraceDensity`) have the same total mass
  `m`, and an orbital integral for density `c` is `m⁻¹` times the one for the measure of
  mass one. The values of S10.5′ (iii) and S11.1 (iii) are stated in this form.
  *Counts.* The `U`-conjugacy classes in the stable class of a regular elliptic `γ ∈ U`
  are parametrized by `ker[H¹(ℝ, T_γ) → H¹(ℝ, U)]` (Clozel–Labesse 1999, p. 122, the
  set `𝔇(I, G; ℝ)`), whose order is `d(U) = binom(n, p) = N` (p. 120, definition of
  `d(G(ℝ))` for a maximal torus of `K_∞`, and the remark after Corollaire A.1.2, p. 123:
  `d(I_p(ℝ)) = binom(n, p)` for the unitary group of signature `(n-p, p)`). The
  `θ`-conjugacy classes in the stable `θ`-class of a `θ`-regular `δ` with elliptic norm
  are parametrized by `H¹(ℝ, I_δ)` (the map to `H¹(ℝ, Res_{ℂ/ℝ} GL_n)` is trivial by
  Shapiro's lemma), and `I_δ ≅ U(1)^n` has `|H¹(ℝ, I_δ)| = 2^n` (Clozel 1991, p. 125,
  after Kottwitz). These are the summands of the Library's unweighted sums
  `UnitaryStableClass.stableOrbitalIntegral` and `TwistedStableClass.stableOrbitalIntegral`.
  (b) Let `γ ∈ U` be regular. If `γ` is elliptic, each of its `N` stable conjugates
  `γ_i` is elliptic regular in `U`, and `tr ξ_U(γ_i) = tr ξ_U(γ)`, so S10.5′ (iii) gives
  `SO_γ(f) = N · m⁻¹ ((-1)^{pq} / N) tr ξ_U(γ) = m⁻¹ (-1)^{pq} tr ξ_U(γ)`. Every regular
  `γ ∈ U` is a norm: `γ = δ²` with `δ` in its maximal torus (a product of copies of
  `U(1)` and `ℂ^×`, in which every element is a square), and `Nδ = δ²` for `δ ∈ U`; so
  the first matching is vacuous. If `γ = Nδ`, each of the `2^n` representatives `δ_j`
  of the stable `θ`-class has norm conjugate to `γ`, so S11.1 (iii) and (0) give
  `SO_{δθ}(φ) = 2^n · m⁻¹ ε (-1)^{pq} 2^{-n} · ε tr ξ_U(γ) = m⁻¹ (-1)^{pq} tr ξ_U(γ)`.
  If `γ` is not elliptic, its stable conjugates are regular and not elliptic regular in
  `U`, so `SO_γ(f) = 0` by S10.5′ (ii), and `SO_{δθ}(φ) = 0` by S11.1 (ii). A regular
  elliptic norm is conjugate to a diagonal unitary matrix, which lies in `U(p,q)`; so a
  norm not conjugate to a point of `U` is not elliptic, and S11.1 (ii) gives the last
  clause.
  (c) (c1) is S11.1 (ii); (c2): by S11.1 (iii) and (0), every `δ'` in the stable class
  has `O_{δ'θ}(φ) = m⁻¹ (-1)^{pq} 2^{-n} tr ξ_U(γ)`, which by the computation in (b) is
  `2^{-n} SO_γ(f) = 2^{-n} SO_{δθ}(φ)`. The individual value is the stable sum divided by
  `2^n`, not the stable sum: for `n = 1` (the check below) each of the two rays has
  orbital integral `1/2`.
  (d) is the last clause of (b).
  (e) The orbital integrals of `f` and `φ` at regular points are integrals of compactly
  supported smooth functions over closed orbits (Borel 1991, §9, 9.2, from p. 127, for
  the closedness of semisimple classes, and the norm map for the twisted classes).
  *The scalar.* `φ = c φ^EP` with `c = ε (-1)^{pq} 2^{-n}` is fixed by the explicit values
  of (b), so no transfer intertwiner is normalized. With `I₀ = ±I_{π_κ}` chosen by
  `ep(θ, π_κ ⊗ ξ; I₀, θ_ξ) = c⁻¹` (S11.4), `φ` is the twisted pseudo-coefficient `φ_{I₀}`
  of S11.5; in Clozel's route `I₀` is the transfer intertwiner `I^tr` of S11.6, which
  this route does not use. Replacing `θ_ξ` by `−θ_ξ` changes the signs of `ε` and of the
  admissible `φ^EP`, so the set of pairs `(φ, f)` does not change. With the coherent
  choices `a⁻¹φ^EP` for `aμG` and `b⁻¹f^EP` for `bμU` (both have (i)–(iii) for the
  rescaled measures), each function is multiplied by the inverse of the factor of its
  Haar measure while the quotient measure of each orbit is multiplied by that factor;
  (b)–(d) are stated for the given pair and do not use this comparison.
  Source: as stated in (0)–(e). Clozel 1991, Lemma 3.10, p. 118, with its proof,
  pp. 118–119, and Lemma 4.5 with its proof, pp. 124–125, are Clozel's route to (b) and
  (c), through S11.6, S11.6′, the existence of an associated function and Shelstad's
  determination of stable orbital integrals by stable tempered characters; Clozel–Labesse
  1999, p. 119, states that it proves statements whose proof is incomplete in Clozel
  1991, and Corollaire A.1.2, p. 123, is the association with trivial coefficients up to
  a positive constant.
- *Check of the normalization* (`n = 1`, `κ = 0`, `U = U(1)`, `G = ℂ^×`,
  `θ(z) = z̄⁻¹`): take `μG = dt dα / 2π` for `z = e^{t + iα}` and the probability Haar
  measure on `U(1)`. The prescribed `f` is `1`, with orbital integrals `1`. The twisted
  class of `δ` is the ray `δ ℝ_{>0}` (`x⁻¹ δ θ(x) = δ |x|⁻²`), with twisted centralizer
  `U(1)`, and the stable twisted class over `e^{2iα}` is the union of two opposite rays,
  with orbital integrals `g(α)/2` and `g(α + π)/2` for `g(α) = ∫_ℝ φ(e^{s + iα}) ds`.
  Association gives `(g(α) + g(α + π))/2 = 1` for all `α`, hence `∫ φ dμG = 1`. The
  exact identity of S11.1 (i) gives `∫ φ^EP dμG = ep(θ, 1; 1, 1) = 2` (`H⁰` and `H¹` of the
  radial direction are one-dimensional, and the cochain operator of S11.1 acts on them
  by `+1` and `-1`, the sign coming from the pullback by `dθ = −1`). On the Lefschetz
  side, `K = U(1)`, `dθ = −1` on `𝔭`, so the measure of S11.1 is
  `μ = det(1 − (−1)) dk = 2 dk`, and S11.1 (iii) gives each ray of `φ^EP` the orbital
  integral `tr ξ = 1`; this agrees with (i), since `∫ φ^EP dμG = ∫ g^EP(α) dα / 2π` with
  `g^EP = 2`. Here `ε = 1` (`ξ` and `θ_ξ` trivial) and `pq = 0`, so S11.7 gives
  `φ = φ^EP / 2`, and each of the two rays has orbital integral `1/2 = 2^{-1} SO_γ(f)`, as
  S11.7 (c2) states; the stable sum `1` is not the individual value.

### WP12. Consumer bridges

The statements that pass from the general results to the Library's consumers; §5 gives
each of them.

- B12.1 `harrisEulerPoincareFunction_of_general` — `Bridge.HarrisSimilitude`. Inputs:
  S10.5, S5.3′, S10.1, S1.5′, S1.9, S1.9′, S3.2, Library
  `Langlands.Shimura.KottwitzReal.HarrisEulerPoincareFunctionStatement`,
  `exists_centrallyCovariant_average` (§5.1).
- B12.2 `harrisAnalyticTraceExpansion_of_general` — `Bridge.HarrisSimilitude`. Inputs:
  S8.2, S8.3, S9.1, S5.3′, S5.2, S2.5, S2.6, S1.9, S3.2, Library
  `Langlands.Shimura.KottwitzReal.HarrisAnalyticTraceExpansionStatement` (§5.2).
- B12.3 `harrisPacketCohomology_of_general` — `Bridge.HarrisSimilitude`. Inputs: S6.1,
  S10.1, S10.2, S10.2′, S1.5, S1.9′, Library `HarrisPacketCohomologyStatement` (§5.3).
- B12.4 `harrisTemperedCohomologyVanishing_of_general` — `Bridge.HarrisSimilitude`.
  Inputs: S10.1, S10.3, S6.1, S1.5, S1.9, S1.9′, Library
  `HarrisTemperedCohomologyVanishingStatement` (§5.4).
- B12.5 `noncompactPlacePair_of_general` — `Bridge.ClozelRealPlace`, with the maps
  `Bridge.clozelNoncompactRepresentation` and `Bridge.clozelComplexGroupRepresentation`
  of §1.5 in the same module. Inputs: D10.1, D11.1, S2.4, S2.5, S10.1, S10.5′,
  S11.1–S11.4, S11.7, D3.1, D3.2, Library
  `Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair`,
  `NoncompactRepresentation`, `ComplexGroupRepresentation`, `HasTrace`,
  `IsAssociated`, `HasEllipticTwistedOrbitalIntegrals`, `OrbitMeasures` (§5.5), and the
  bridge identifications (B1)–(B6) of §5.5, which the bridge proves. S11.5, S11.6 and
  S11.6′ are not inputs.
- B12.6 `compactPlacePair_of_general` — `Bridge.ClozelRealPlace`. Inputs: D11.1, S10.1,
  S11.1–S11.4, S11.7, B12.5 (the identifications of the twisted traces), the bridge
  identifications (B1)–(B3), (B5), (B6) of §5.5 for `compactInvolution n`, Library
  `Langlands.Shimura.ClozelRealPlace.CompactPlacePair` (§5.6). S11.5, S11.6 and S11.6′
  are not inputs.
- B12.7 `harrisCommonBasicTraceExpansion_of_general` — `Bridge.HarrisSimilitude`. Inputs:
  S8.2 (in the form (a)–(c) with one choice of `π_j` and `a_j`), S8.6, S8.3, S8.4, S8.5,
  S9.1, S5.2, S5.5, S5.3′, S2.4, S2.5, S2.6, S1.9, S3.2, Library
  `Langlands.Shimura.KottwitzReal.HarrisCommonBasicTraceExpansionStatement` (§5.7). It serves
  both `HarrisBiFiniteBasicTraceExpansionDataStatement` and
  `HarrisCompactBasicTraceExpansionStatement`.
- B12.8 `blockMatrixCoefficient_of_general` — `Bridge.GeneralLinear`: proves
  `Langlands.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`,
  beside its consumer, §5.10) for `GL_n(ℝ)` and `GL_n(ℂ)`. For a block `b` with
  irreducible admissible `K`-finite module `X` and invariant positive form `h`: the
  block's actions of `K` and of `ℂ ⊗_ℝ 𝔤𝔩_n(F)` on `X` form an `R.IsGKModule` for
  `R = glReal n` or `glComplex n` (D3.1); S2.11 (a) gives a unitary `Π` and an isometric
  `e : X → Π_K`; the orbit kernel of `h(u, ·)` comes from admissibility and the
  isotypic projection (end of S2.11); and S2.10 (b), applied to the right regular
  representation of `G` on continuous functions with the compact-open topology (a
  Fréchet space, `G` being σ-compact), with the orbit functional, and to `Π` with
  `⟨e u, ·⟩`, identifies the orbit coefficients with `⟨e u, Π(x) e v⟩`, whence the
  symmetry and the bound. Inputs: D3.1, D4.1–D4.3, S2.10, S2.11, the identification of
  the `GL_n` pairs with `R.harishChandraPair` (as in S2.9, for `ℝ` and `ℂ`), Library
  `Langlands.NormalizedIntertwining.Archimedean.Block`, `Langlands.InvariantPositiveForm`
  (§5.10).
- B12.9 `harrisOnePlaceDiscreteSeries_of_general` — `Bridge.HarrisMatrixPacket`: S6.1′
  for the instances `clozelNoncompactUnitary n`, `n > 0`, implies the Library's
  `Langlands.Shimura.KottwitzReal.HarrisOnePlaceDiscreteSeriesStatement` (§5.13). The
  instance is `U(n-1,1)` on the carrier `HarrisUnitaryGroup n Unit ()` of the statement.
  Inputs: S6.1′, D7.1, D7.1′–D7.1‴, D1.8, S1.7 (iii), S2.3, S2.4, S3.2, Library
  `clozelNoncompactUnitaryConnectedRealPoints`, `connectedRealPointsInnerType`,
  `Langlands.Shimura.KottwitzReal.HarrisMatrixRealRepresentation`,
  `IsHarrisMatrixPacketMember`, `HarrisMatrixPacketClasses`, `HarrisWeylQuotient`,
  `Langlands.Archimedean.VermaShifted.character` (§5.13). The consumer
  `HarrisDiscreteSeriesPacketCountStatement` follows from that statement by the Library's
  `harrisOnePlacePacketCountReduction`, which uses no general result.

### WP13. The regular set, characters on it, and orbital integrals

WP5 gives characters as distributions and WP11 twisted orbital integrals; the consumer of
§5.8, an ordinary orbital formula for a matrix coefficient of a discrete series, needs
in addition the regular set, Harish-Chandra's regularity theorem for the characters of
discrete series, and ordinary orbital integrals on `⁰G`. Throughout, `μ` is a Haar
measure on `⁰G`, `π` a discrete series of `G` modulo `A_G` (S6.5) with central
character `ω` (S2.4) and `A_G`-character `χ⁻¹`, `v` a `K`-finite unit vector of `π`,
`d(π)` the formal degree of `π` for `μ` (`d(π) ∫_{⁰G} ⟨π(g)⁻¹u, v⟩ ⟨v, π(g)⁻¹w⟩ dμ(g)
= ⟨u, w⟩` for all `u, w`, the inner product being conjugate-linear in its first argument;
this is Wallach 1988, 1.3.3 (2), p. 24, after `g ↦ g⁻¹`, and its analogue modulo the
centre, 1.8.2, p. 39), and

  `b(g) = d(π) ⟨v, π(g)⁻¹ v⟩` for `g ∈ ⁰G`,

the normalized inverse coefficient. By S6.7, `|b| ≤ c_r Ξ (1 + σ)^{-r}` on `⁰G` for
every `r`. A *regular character* of a representation `τ` with `A_G`-character `χ⁻¹` is
a function on `⁰G` with D13.1′; it is defined once there, and every item below that
speaks of characters on the regular set uses it. The consumer of §5.12 needs in
addition the values of such a function on the regular elements of a compact Cartan
subgroup, Harish-Chandra's character formula for discrete series (S13.1′).

*Restriction of the Lean statements.* S13.1–S13.4 are stated in terms of D1.1, D1.3,
D1.6, D1.7, D4.1, D5.1 and D7.1. At the commit named in the introduction for WP13, the
Library contains D1.1 and D1.3 (modules `Langlands.Representation.RealReductive.Basic`
and `Langlands.Representation.RealReductive.LieAlgebra`), but not D1.6, D1.7, D4.1, D5.1
or D7.1. The Library states the results instead for the
Harris similitude group, in the module
`Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction`
(namespace `Langlands.Shimura.KottwitzReal`): six statements, each the specialization of
part of S13.1–S13.4 that §5.8 consumes, and the theorem
`harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs` deriving the consumer from
them. The specialization restricts the group to `harrisSimilitude D C`, the regular and
elliptic sets to their spectral forms at the real places (`IsRegularSemisimple`,
`IsElliptic`), the orbital measures to those of `OrbitalMeasures` (a Haar measure on the
centralizer normalized by a trace-form density, with a compatible quotient measure), and
the coefficient to `b` above with `v` a unit `K_∞`-finite vector
(`RealRepresentation.IsNormalizedInverseCoefficient`). B13.1 derives the six statements
from S13.1–S13.4. S13.1′ is restricted in the same way, to the multiplier-one subgroup
of `harrisSimilitude D C`, by S13.1″, which gives its own reason; B13.3 derives the
consumer of §5.12 from it.

- D13.1 `weylDiscriminantCoefficients`, `weylDiscriminant`, `IsRegular`, `regularSet` —
  `Regular`. For `g ∈ G` write `det((t + 1) − Ad g)` on `𝔤` as `Σ_j D_j(g) t^j`, and
  let `ℓ` be the least `j` for which `D_j` does not vanish identically on `G⁰`. Then
  `weylDiscriminant g = D_ℓ(g)` and `g` is regular if `D_ℓ(g) ≠ 0`. On `G⁰` this
  index is the rank of `𝔤_ℂ`. On other components coefficients below that index can
  be nonzero. Inputs: D1.1, D1.3, D1.7 (`adjoint`), Mathlib `Polynomial`,
  `LinearMap.charpoly`. Sources: Wallach 1988, §2.4.4, p. 63 (the shifted polynomial
  and the rank coefficient in the inner-type setting), and Knapp 1986, §V.4,
  pp. 130–131 (the connected-case multiplicity criterion and Theorem 5.22 on Cartan
  subgroups).
  Instances: for `GL_n` and `GU`, `g` is regular exactly when its eigenvalues (at each
  real place) are distinct, the Library's `IsRegularSemisimple` (module
  `Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`) for `GU`.
  Consumers: D13.1′, S13.1, S13.1′, S13.2–S13.4, B13.1.
- D13.1′ `IsRegularCharacterFunction π χ μ Θ` — `RegularCharacter`: for a representation
  `π` with `A_G`-character `χ⁻¹` and `Θ : ⁰G → ℂ`, (i) `Θ` is continuous on the regular
  elements of `⁰G` (D13.1); (ii) for every `f ∈ TestFunction R χ` the product `f Θ` is
  `μ`-integrable on `⁰G`; (iii) `π` has the trace `∫_{⁰G} f Θ dμ` at `f`
  (`HasTraceOn`, D5.1). No central covariance, uniqueness or analyticity is part of the
  definition. Inputs: D13.1, D5.1, D1.6. Source: Knapp 1986, §X.1, p. 333 (the trace on
  compactly supported smooth functions) and Theorem 10.36, p. 372 (a character given by
  a locally integrable function). Instances: for `GU` the Library's
  `RealRepresentation.IsRegularCharacterFunction` (module
  `Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction`), a function on
  all of `G` that in addition is covariant under the centre; through `G = ⁰G × A_G`
  (S1.4 (i)) it is the extension by `χ⁻¹` of a function with D13.1′ that is covariant
  under `C(G) ∩ ⁰G` (B13.1); for the multiplier-one subgroup `H` of `GU` (S13.1″) the
  Library's `IsMultiplierOneRegularCharacter` (module
  `Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction`), a function on `H` continuous
  on its regular elements that represents the trace against the tests on `G₁` supported
  in `H`. Consumers: S13.1, S13.1′, S13.1″, S13.2, S13.4, B13.1.
- D13.2 `IsEllipticRegular` — `Regular`: `γ ∈ G` is regular and its centralizer
  `Z_G(γ) ∩ ⁰G` in `⁰G` is compact. For regular `γ` of a connected linear semisimple
  group this is Harish-Chandra's condition that `γ` lie in a compact Cartan subgroup
  (Harish-Chandra 1966, p. 77, before Corollary 3 of Lemma 64): the centralizer of a
  regular element is a finite extension of the Cartan subgroup containing it. Inputs:
  D13.1, D1.6 (`zeroGroup`). Instances: for `GU` the Library's `IsElliptic` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealTests`) at regular points, which asks that
  every eigenvalue `z` have `|z|² = ν(γ)`. Consumers: S13.3, B13.1.
- D13.3 `IsSemisimple`, `OrbitalMeasureData`, `orbitalIntegralOn` — `OrbitalIntegral`.
  `γ ∈ G` is semisimple if left multiplication by `γ` on `𝔸` is a semisimple linear map
  (Mathlib `Module.End.IsSemisimple`). For `γ ∈ ⁰G`, an `OrbitalMeasureData μ γ` is a
  right-invariant Haar measure `μ_γ` on the centralizer
  `Langlands.TraceFormula.twistedCentralizer (MonoidHom.id ⁰G) γ` and a measure `ν` on
  its left coset space with `Langlands.QuotientIntegration.IsCompatible` for `μ`, `μ_γ`,
  `ν` (module `Langlands.Analysis.Local.QuotientMeasure`), and the orbital integral of
  `f : ⁰G → ℂ` is the Library's `Langlands.TraceFormula.orbitalIntegral γ ν f` (module
  `Langlands.TraceFormula.TwistedOrbital`), `∫ f(x⁻¹γx) dν(ẋ)`. The measure data and the
  total Bochner integral are defined for every `γ ∈ ⁰G`, with the scale of `μ_γ` supplied
  as part of the data. Inputs:
  D1.1, D1.6, Library `Langlands.TraceFormula.orbitalIntegral`, `twistedOrbitFunction`,
  `Langlands.QuotientIntegration.IsCompatible`. Source: Harish-Chandra 1966, Theorem 6,
  p. 32 (for semisimple `γ` and `f ∈ 𝒞(G)` the integral over `G/G_γ` converges), and
  Lemma 28, p. 37 (its relation to `F_f`). Instances: for `GU` the Library's
  `IsSemisimple` and `OrbitalMeasures` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealTests`), the latter with the normalization by
  a trace-form density added. Consumers: S13.3, S13.4, B13.1.
- S13.1 `DiscreteSeriesRegularCharacterStatement` (scope *inner type*): every discrete
  series `π` of `G` modulo `A_G` with `A_G`-character `χ⁻¹` and central character `ω`
  has a function `Θ : ⁰G → ℂ` with `IsRegularCharacterFunction π χ μ Θ` (D13.1′) and
  `Θ(zg) = ω(z) Θ(g)` for `z ∈ C(G) ∩ ⁰G`. Only the weakest form that §5.8 consumes is
  stated: continuity on the regular set, local integrability against the tests and
  covariance under the compact part of the centre, not analyticity or the character
  formula. *Route.* On connected `G` the character of an irreducible
  admissible `π` is a distribution (Knapp 1986, Theorem 10.2, p. 334), given on the
  regular set by an analytic function (Proposition 10.24 and Theorem 10.25,
  pp. 355–356) that is locally integrable and represents the distribution
  (Harish-Chandra's regularity theorem, Theorem 10.36, p. 372). For the group
  with finitely many components, use the trace distribution on `⁰G`, with its
  reductive structure from D1.8. The split component acts by scalars in the
  product `G = ⁰G × A_G` (S1.4), so the restriction to `⁰G` is irreducible.
  For this admissible restriction, Wallach 1988, §§8.1.1–8.1.2, pp. 290–292,
  constructs the trace distribution on the full slice, and §8.1.6, p. 294,
  relates its infinitesimal character to the action of the enveloping centre
  on the distribution. Theorem 8.4.1, p. 311, gives its locally integrable
  representative, analytic on the regular set. The relative tests are
  integrated on the slice as in S1.5′. The covariance holds almost everywhere
  by the trace identity, hence on the regular set by continuity. The singular
  set is null, so choosing the representative to vanish there gives covariance
  there as well. Inputs: D1.8, D5.1, D7.1, D13.1, D13.1′, S1.4, S1.5′, S2.4,
  S6.5. Sources: Knapp 1986 and Wallach 1988, as above. Arthur 1976, §1,
  pp. 207–208, describes Harish-Chandra's class.
  Specialization: `HarrisNormOneDiscreteSeriesRegularCharacterStatement`. Consumers:
  S13.1′, S13.2, S13.4, B13.1, §5.8.
- S13.1′ `DiscreteSeriesCompactCartanCharacterStatement` (scope *inner type*, with the
  additional hypothesis of S6.1′ that `⁰G` is connected): let `T` be a compact Cartan
  subgroup of `⁰G` (S6.1; connected, a maximal torus of `K`), `Δ` the roots of
  `(⁰𝔤_ℂ, 𝔱_ℂ)`, `W_K` the Weyl group of `(K, T)`, `q = ½ dim(⁰G/K)` and `ξ_μ` the
  character of `T` with differential `μ`. For every discrete series `π` of `G` modulo
  `A_G` there are a regular `λ` in the shifted lattice `ρ + dX^*(T)` of S6.1′ and a
  regular character function `Θ` of `π` (D13.1′; one exists by S13.1) such that the
  restriction of `π` to `⁰G` has the infinitesimal character of parameter `λ` (S2.4 for
  `⁰G`, D1.8) and, for every regular `t ∈ T`,

  `Θ(t) = (−1)^q Σ_{w ∈ W_K} det(w) ξ_{wλ−δ}(t) / ∏_{α ∈ Δ⁺} (1 − ξ_{−α}(t))`,

  where `Δ⁺ = {α ∈ Δ : ⟨λ, α⟩ > 0}` and `δ` is half the sum of `Δ⁺`. Each
  `wλ − δ = w(λ − δ) + (wδ − δ)` lies in `dX^*(T)`, since `wδ − δ` is a sum of roots,
  so the right side is defined on `T` without assuming `δ` analytically integral. Where
  `ξ_δ` exists it is `τ/D_T` with the numerator `τ = (−1)^q Σ det(w) ξ_{wλ}` and the Weyl
  denominator `D_T = ξ_δ ∏_{α ∈ Δ⁺} (1 − ξ_{−α})`. For the compact group `U(2)` and the
  trivial representation (`q = 0`, `λ = δ`) the right side is `1`. The infinitesimal
  character of `π` itself is that of `λ` together with the differential of the
  `A_G`-character of `π` on `𝔰_ℂ` (`𝔤_ℂ = ⁰𝔤_ℂ ⊕ 𝔰_ℂ`, `𝔰` the Lie algebra of `A_G`); the
  statement asserts only the part on `⁰𝔤_ℂ`.
  *Form.* The statement asserts existence of one representative on the regular set
  and its values on the regular elements of `T`, the weakest form the consumer uses.
  The values on the other Cartan subgroups and the Weyl integration formula are not part
  of it, and B13.3 uses neither. The trace identity and continuity determine the
  restriction of `Θ` to the regular set.
  *Objects.* `T` is the compact Cartan subgroup of D7.1′ for `⁰G` (through D1.8), `λ` a
  regular Harish-Chandra parameter (D7.1″) and the infinitesimal character of parameter
  `λ` that of D7.1‴ for `⁰G` (D1.8), with `ν = 0` and the `Δ⁺` of the formula. The
  displayed formula, with `μ` a Haar measure of `⁰G`, is the defining property of
  `IsDiscreteSeriesOfParameter` (D7.1‴), which also records its form for one fixed
  positive system, with the sign `ε(λ)` below.
  So the statement says that `π` is a discrete series of some regular parameter `λ` in
  that sense, with the infinitesimal character of parameter `λ` on `⁰𝔤_ℂ`, and the
  existence of `λ` is its content.
  *Sign.* Harish-Chandra fixes one positive system, sets
  `ε(λ) = sign ∏_{α > 0} ⟨α, λ⟩` and proves `Θ_{ω(λ)} = (−1)^q ε(λ) Θ_λ`, where
  `Θ_λ` is the invariant eigendistribution with `Δ Θ_λ = Σ_{s ∈ W_G} ε(s) ξ_{sλ}` on the
  regular elements of `T`; for the positive system `Δ⁺` above `ε(λ) = 1`, which is
  Knapp's normalization. For connected `⁰G`, `W_G = W(T : ⁰G) = W_K` (Knapp 1986,
  p. 310).
  *Passage to compact centre.* As in S6.1′, a connected `⁰G` with compact centre is
  `M′S` with `M′` semisimple and `S` a central torus, and a discrete series is a
  character of `S` times a discrete series of `M′`; the formula for `M′` multiplied by
  that character of `S` is the formula for `⁰G`. From §39 (p. 90) on Harish-Chandra
  assumes `G` acceptable (the half-sum of the positive roots is analytically integral),
  and the proof of Lemma 82 (p. 96) passes to a finite covering on which `K` is
  acceptable as well, so that the half-sum of the positive compact roots is integral
  too. The statement assumes neither: the shifted-lattice calculation above defines the
  quotient on the original torus `T`.
  Inputs: D13.1, D13.1′, S13.1, S6.1′ (the lattice only, not the bijection), S6.1, S6.5, D7.1,
  D7.1′–D7.1‴, S1.4, S2.4, D1.8.
  Source: Harish-Chandra 1966, §41, Theorem 16, p. 96, and its proof, Lemmas 82–83,
  pp. 96–100 (connected semisimple groups, acceptable from §39, p. 90, on; the definition of `Θ_λ` from
  Harish-Chandra's *Discrete series I*, Theorem 3, as recalled on p. 99, and the Weyl
  denominator `Δ = ∏_{α > 0} (e^{α/2} − e^{−α/2})` on p. 96); Knapp 1986, Chapter XII,
  Theorem 12.7 (a)–(b), p. 436 (linear connected semisimple groups with `δ_G`
  analytically integral), with the numerator of (10.57), p. 369, the Weyl denominator
  `D_T`, p. 365, and `W_K = W(B : G)`, p. 310; Borel–Wallach 2000, proof of II.5.4,
  p. 41 (the decomposition `M′S`).
  Consumer: `Langlands.Shimura.KottwitzReal.HarrisMultiplierOneWeylCharacterStatement`
  through S13.1″ and B13.3 (§5.12).
- S13.1″ `HarrisMultiplierOneDiscreteSeriesCharacterStatement` —
  `Bridge.HarrisMultiplierOneDiscreteSeriesCharacterStatement`: S13.1′ for the multiplier-one group `H = ker ν` of the
  similitude group (`↥(multiplier σ).ker`, open of finite index in `G₁ = ⁰G`; at each
  real place a unitary group, of signature `(n − 1, 1)` at the distinguished place and
  compact at the others; through `pointMatrices` it is `productUnitaryGroup (E →+* ℝ) n p`
  of D13.4 with `p` as in B13.2; connected, with compact centre, so `⁰H = H` and `q = n − 1`).
  The compact Cartan subgroup is the diagonal torus in the coordinates
  `Langlands.Shimura.KottwitzReal.pointMatrices`, and `W_K` is
  `S_{n−1} × S_1` at the distinguished place times `S_n` at the others. The discrete
  series of `H` enter as in the consumer: for a discrete series `P :
  RealRepresentation D C` with central character `χ⁻¹`, an irreducible
  `(𝔤_ℂ, K_H)`-submodule `S` of its `K_∞`-finite vectors and the action
  `Langlands.Shimura.KottwitzReal.harrisSummandAction` of `H` on the closure of `S`
  (module `Langlands.Shimura.PEL.HarrisPacketSummandRestriction`, which proves it
  continuous, unitary and topologically irreducible, with `L^p` coefficients when
  `P` has them). Every discrete series of `H` with central character `χ⁻¹` on
  `Z(G) ∩ H` occurs so, in the restriction of an irreducible summand of its induction
  to `G₁`, a finite-index induction. The infinitesimal character is given block by
  block: in the block `τ` of `𝔲_ℂ = ∏_τ 𝔤𝔩_n(ℂ)` the Gelfand central elements
  `Langlands.Archimedean.VermaCentral.gel n k`, inserted by
  `Langlands.Shimura.KottwitzReal.harrisUnitaryBlockEnvelopingInclusion`, act on `S` by
  `Langlands.Archimedean.VermaShifted.character n (ν τ)`, the lower Verma central
  character of a weight `ν τ`. Replacing the half-sum by its integral normalization
  `(n − 1 − p)_p` shifts the parameter `λ` by the Weyl-invariant
  `((n − 1)/2)(1, …, 1)`; the shifted parameter `b = λ + ((n − 1)/2)(1, …, 1)` lies in
  the chamber of `λ`, and in the block `τ` it is `ℓ τ ∘ e τ`, for a strictly decreasing
  integral weight `ℓ τ` in the orbit of `(ν τ p + p)_p` and a permutation `e τ`. For the
  action `w·ℓ = ℓ ∘ w⁻¹` of permutations on weights, the permutation moving `ℓ τ` to the
  chamber of `b`, which is that of `λ`, is therefore `(e τ)⁻¹`. The numerator is the `W_K`-alternant of the monomial
  `∏_i y_{τ, (e τ)⁻¹ i}^{ℓ τ i} = ∏_j y_{τ, j}^{ℓ τ (e τ j)}`, of exponents `ℓ τ ∘ e τ`,
  and the Weyl denominator is `harrisWeylDenominator` with the sign `sgn(e)`, the sign
  of the passage from the upper-triangular positive roots to those positive on `λ`. The regular character
  function of D13.1′ is
  `Langlands.Shimura.KottwitzReal.IsMultiplierOneRegularCharacter` (module
  `Langlands.Shimura.PEL.HarrisRankTwoCharacterRestriction`): continuity on the regular
  elements of `H` and a trace representative against the tests on `G₁` with central
  character `χ` supported in `H`. *Why the focused form.* The general statement needs
  discrete series (D7.1), the regular set and regular character functions (D13.1,
  D13.1′), infinitesimal characters (S2.4), and compact Cartan subgroups with their roots
  and `W_K` for a general `R`. At the commit named in the introduction for these items,
  `Langlands.RealReductive` has none of them; it has Hilbert representations, `⁰G`, the
  traces of D5.1 and the orbital integrals of D13.3, and its module
  `Langlands.Representation.RealReductive.UnitaryCartan` defines the products of D13.4
  and their diagonal tori but no representations of them. The focused form uses only
  the Library's Harris objects: it is S13.1′ for the multiplier-one group of the Harris
  similitude instance under the identifications of S1.9. Inputs: S13.1′, S1.9. Source:
  as S13.1′.
  Consumer: B13.3.
- S13.2 `DiscreteSeriesCoefficientCharacterPairingStatement` (scope *inner type*): for
  `π`, `v`, `b` as in the introduction and an irreducible tempered `τ` with
  `A_G`-character `χ⁻¹` and a regular character `Θ_τ`, (a) `b Θ_τ` is `μ`-integrable on
  `⁰G`, and (b) `∫_{⁰G} b Θ_τ dμ = 0` if `τ` is not a discrete series. *Route.* (a)
  Tempered invariant eigendistributions extend to `𝒞(G)` (Harish-Chandra 1966,
  Theorem 7 and its Corollary, pp. 38–39), with the bound of Lemma 26, pp. 35–36, and
  Theorem 5, p. 32, and the estimates of S6.7 for `b`; by the same continuity,
  `∫ b Θ_τ = tr τ(b)`, the tests being dense in `𝒞(⁰G)`. (b) The `K`-finite coefficients
  of `τ` are bounded by `c Ξ (1 + σ)^m` for one `m` (Theorem 10, pp. 52–53), so with
  S6.7 the integrals `∫ c(g) ⟨τ(g)u, w⟩ dμ(g)`, `c` a `K`-finite coefficient of `π`,
  converge absolutely. If `τ(b) ≠ 0`, they give a non-zero `(𝔤, K)`-homomorphism between
  the Harish-Chandra modules of `π` and `τ` (the coefficients of `π` transform under
  translation as `π` does), so the two modules are isomorphic by irreducibility, and `τ`
  is unitarily equivalent to `π` on `⁰G` (Wallach 1988, Theorem 3.4.11, pp. 85–86), a
  discrete series. Inputs: S6.7, S13.1, D7.1, S6.5. Specializations:
  `HarrisNormOneCoefficientTemperedIntegrabilityStatement` (a),
  `HarrisNormOneCoefficientNonDiscreteVanishingStatement` (b). Consumers: B13.1, §5.8.
- S13.3 `DiscreteSeriesCoefficientOrbitalStatement` (scope *inner type*): for `π`,
  `v`, `b` as in the introduction, (a) at every regular `γ ∈ ⁰G` and for every
  `OrbitalMeasureData μ γ` the orbital integral of `b` converges absolutely; (b) on the
  set `V` of regular elliptic elements of `⁰G` (D13.2) the integrals
  `y ↦ ∫_{⁰G} b(x⁻¹ y⁻¹ x) dμ(x)` converge absolutely, the integrals of
  `|b(x⁻¹ y⁻¹ x)|` are bounded on compact subsets of `V`, and the integrals are
  continuous on `V`; (c) at every regular `γ ∈ ⁰G` that is not elliptic the orbital
  integral of `b` is `0`. *Route.* (a) Harish-Chandra 1966, Theorem 6, p. 32, with S6.7.
  (b) The centralizer of `y ∈ V` in `⁰G` is compact (D13.2), so the integral over `⁰G` is
  its mass times the orbital integral; local uniformity from Theorem 5, p. 32, and
  Lemma 26, pp. 35–36. (c) Harish-Chandra 1966, Theorem 11, p. 78 (from Corollary 3 of
  Lemma 64 and Corollary 1 of Lemma 65, p. 77): a `K`-finite, `𝔷`-finite function in
  `L²` has vanishing orbital integrals at every semisimple non-elliptic element; for
  groups of Harish-Chandra's class, Arthur 1976, p. 205, (1), and §9, p. 255. The passage
  to `⁰G` is that of S6.7. Inputs: S6.7, D13.1–D13.3, S6.5. Specializations:
  `HarrisNormOneCoefficientNonEllipticVanishingStatement` (a) and (c),
  `HarrisNormOneCoefficientEllipticConvergenceStatement` (b). Consumers: B13.1, §5.8.
- S13.4 `DiscreteSeriesCoefficientOrbitalDensityStatement` (scope *connected real
  points*): let `f = φ + c b` with `φ ∈ TestFunction R χ` (restricted to `⁰G`),
  `c ∈ ℂ` and `b` as in the introduction. If `∫_{⁰G} f Θ_τ dμ = 0` for every irreducible
  tempered `τ` with `A_G`-character `χ⁻¹` and every regular character `Θ_τ` of `τ`, then
  the orbital integral of `f` vanishes at every regular `γ ∈ ⁰G`, for every
  `OrbitalMeasureData μ γ`. *Route.* `f` lies in `𝒞(⁰G)` (for `b`, S6.7 applied to
  the `U(𝔤_ℂ)`-derivatives of the coefficient, which are again `K`-finite coefficients of
  `π`, or Harish-Chandra 1966, Lemma 65, Corollary 1, p. 77), `f Θ_τ` is `μ`-integrable
  (D13.1′ (ii) for `φ`, S13.2 (a) for `b`), and the orbital integrals of a function in
  `𝒞(⁰G)` whose pairings with all tempered regular characters vanish are zero at the
  regular points by S14.9. Arthur 1978, Theorem 2 and its Corollary (a),
  p. 388, states the result for Schwartz functions (the orbital integrals are tempered
  distributions, p. 384) and defers the proofs; for compact tests the corresponding
  density statement is Bouaziz 1994, Corollary 3.3.2 (c), p. 582. Inputs: S6.7,
  S13.1–S13.3, D13.3, S14.9. Specialization: `HarrisNormOneCoefficientDensityStatement`. S13.4
  implies its closure-of-span form: a vector lies in the closure of a subspace of `ℂ^I`
  for the product topology exactly when every finitely supported functional vanishing on
  the subspace vanishes on it, and a finite combination of centrally covariant compact
  tests is one. The converse need not hold, since the Harris form only concerns
  centrally covariant tests. Consumers: B13.1 and §5.8.

*Compact Cartan subgroups of unitary groups: smooth extension and the limit formula.* The
items D13.4–S13.8 are stated for the finite products `G = ∏_{i∈ι} U(p_i, n − p_i)`, not for
the general class of §1.1. Their statements need a compact Cartan subgroup `T`, the roots of
`G` and of a centralizer `G_z` relative to `T`, the complex and real Weyl groups, the Weyl
denominator on `T`, the differential operator `∂(ϖ_z)` of the positive roots of `G_z`, and the
compact inner form of `G_z` with a transfer of Haar measures to it. The design defines none of
these for a general `R` (S6.1 and S6.1′ use compact Cartan subgroups in prose), and the
Library's Cartan subgroups (directory `Langlands/GroupScheme/Cartan/`) are those of
algebraic groups over a field, with no real points, inner forms or measures. Defining all of
this for `R` would be a package of its own. For the products everything is explicit: `T` is
the diagonal torus, the roots are the differences of two angles in one factor, the complex
Weyl group is `W_ℂ = ∏_i S_n` permuting the diagonal of each factor, the real one is
`W_ℝ = ∏_i S_{p_i} × S_{n−p_i}`, and the compact inner form of the centralizer of `z ∈ T` is
its centralizer in `∏_i U(n)`, with Haar measures matched by one trace-form density. The
consumer needs exactly this class: on multiplier one the Harris group is
`∏_τ U(p_τ, n − p_τ)` through `pointMatrices` (B13.2). The statements are on the group, not
on the Lie algebra, because the consumer's orbital integrals are on the group and Shelstad
states the two lemmas used (Lemmas 2.9.2 and 2.9.3) on the group; the exponential map and
semisimple descent belong to the proofs.

- D13.4 `productUnitaryInvolution ι n p`, `productUnitaryGroup ι n p` and the instance
  `productUnitaryReal ι n p` (for a finite type `ι` with decidable equality, `n : ℕ` and
  `p : ι → ℕ` with `p i ≤ n`): the involution
  `σ_p = AlgebraInvolution.pi fun i => signatureAdjoint n (p i)` of `ι → M_n(ℂ)`, its unitary
  group `G = σ_p.unitary` (the Library's `Langlands.Shimura.AlgebraInvolution.unitary`), the
  `g` with `g_i J_{p_i} g_i^* J_{p_i} = 1` for every `i`, `G ≅ ∏_i U(p_i, n − p_i)`, and the
  instance of D1.1 with `†` the factorwise conjugate transpose, equations
  `ℓ(X_i J_{p_i} X_i^* J_{p_i} − 1) = 0` for every `i` and real linear form `ℓ`, and
  `K = ∏_i U(p_i) × U(n − p_i)`; `Ḡ = productUnitaryGroup ι n (fun _ => n) = ∏_i U(n)`. As for
  D3.2 (S3.1), `⁰G = G`: `G` modulo `∏_i SU(p_i, n − p_i)` is the compact torus of the
  determinants. S13.5–S13.7 use the group `G` in `(ι → M_n(ℂ))ˣ` and not the instance, which
  S13.8 uses. D3.2 is the case `ι = Unit`, and for `ι = E →+* ℝ` and
  `p τ = if τ = C.distinguished then n − 1 else n` the involution `σ_p` is, by definition,
  the Library's `harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished` (module
  `Langlands.Shimura.Unitary.Domain`) — `Instances.Unitary`. Inputs: D1.1, D1.6, D3.2,
  `AlgebraInvolution.pi`, `signatureAdjoint`, `Langlands.Shimura.piConjTranspose_isPositive`.
  Source: Wallach 1988, Example 2.1.2 (7), p. 43, in each factor.
- D13.5 For `G = productUnitaryGroup ι n p`, with angles `θ : ι × Fin n → ℝ`:
  `IsTestFunction f` for `f : G → ℂ` (compact support, and `f` is the restriction of a smooth
  function on `ι → M_n(ℂ)`, as the Library's `ClozelRealPlace.IsTestFunction`);
  `IsRegularPoint γ` (every `γ_i` has `n` distinct eigenvalues) and `IsEllipticPoint γ` (every
  eigenvalue of every `γ_i` has modulus one; a regular such `γ` is conjugate in `G` into `T`,
  its eigenlines being nondegenerate and pairwise orthogonal for `J_{p_i}`);
  `torusPoint θ`, the point with `t_i = diag(e^{iθ(i,1)}, …, e^{iθ(i,n)})`, whose range is the
  diagonal torus `T` (a compact Cartan subgroup, a maximal torus of `K`, and also a subgroup
  of `Ḡ`); `vandermonde θ = V(θ) = ∏_i ∏_{k<l} (e^{iθ(i,k)} − e^{iθ(i,l)})`, so that
  `torusPoint θ` is regular iff `V(θ) ≠ 0` (the Weyl discriminant of D13.1 at `torusPoint θ`
  has absolute value `|V(θ)|²`); for `z = torusPoint θ₀`, the collision roots
  `R_z = {(i, k, l) : k < l, z_{ik} = z_{il}}` (`collisionRoots θ₀`), `m_z = |R_z|`, and
  `∂(ϖ_z)F(θ) = D^{m_z}F(θ)(e_{ik} − e_{il})_{(i,k,l)∈R_z}` (`collisionDerivative θ₀ F θ`),
  the `m_z`-th derivative in the directions of the collision roots (Mathlib's
  `iteratedFDeriv`; the order of the directions does not matter);
  `noncompactCollisionCount θ₀ = q(G_z)`, the number of `(i, k, l) ∈ R_z` with
  `k < p_i ≤ l` (if `λ` occurs `p_{iλ}` times among the first `p_i` diagonal entries of `z_i`
  and `q_{iλ}` times among the last `n − p_i`, this is `∑_{i,λ} p_{iλ} q_{iλ}`, half the
  dimension of `G_z/K_z`, since `G_z ≅ ∏_{i,λ} U(p_{iλ}, q_{iλ})`);
  `complexStabilizer θ₀ = W_ℂ(z)`, the `w ∈ ∏_i S_n` with `z_{i,w_i(k)} = z_{ik}` for all
  `i, k`, `realStabilizer θ₀ = W(G_z, T)`, those `w` that moreover preserve every set
  `{k : k < p_i}`, and `weylRatio θ₀ = |W(G_z, T)| / |W_ℂ(z)|`;
  `HasTraceDensity μH ι_H 𝔥 c`, the Library's
  `Langlands.Shimura.KottwitzReal.HasTraceDensity` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealTests`) with `E →+* ℝ` replaced by `ι` (the
  measure of the exponential of a coordinate box, divided by its coordinate volume, tends to
  `c` times the density of `B(X, Y) = ∑_i Re tr(X_i Y_i)`);
  `OrbitMeasures μG δ c`, a left and right Haar measure on the centralizer `G_δ` with
  `HasTraceDensity` `c` on `𝔤_δ = {X : σ_p(X) = −X, Xδ = δX}` and the compatible measure on
  `G_δ \ G` (`Langlands.QuotientIntegration.IsCompatible`), as the Library's
  `Langlands.Shimura.ClozelRealPlace.OrbitMeasures` in each factor, with `O_δ(f)` the Library's
  `Langlands.TraceFormula.orbitalIntegral` (module `Langlands.TraceFormula.TwistedOrbital`)
  for these measures, the integral that D13.3 uses; `StableClassMeasures μG γ c`, as the
  Library's `ClozelRealPlace.UnitaryStableClass` in each factor: a finite family
  `δ_1, …, δ_r`, pairwise not conjugate in `G`, each stably conjugate to `γ`
  (`δ_{j,i}` conjugate to `γ_i` in `GL_n(ℂ)` for every `i`; for these groups, whose derived
  groups are simply connected, this is stable conjugacy), every element stably conjugate to
  `γ` conjugate to one of them, with `OrbitMeasures μG δ_j c`; the stable orbital integral
  `SO_γ(f) = ∑_j O_{δ_j}(f)` (`stableOrbitalIntegral`); `TorusStableClassMeasures μG θ₀ c`,
  the same data for the stable class of `z = torusPoint θ₀` with torus representatives
  `δ_j = torusPoint θ_j` (every element stably conjugate to `z` is elliptic semisimple, hence
  conjugate in `G` into `T`, so such representatives exist), and the signed stable orbital
  integral `O^{st}_z(f) = ∑_j (−1)^{q(G_{δ_j})} O_{δ_j}(f)` (`signedStableOrbitalIntegral`,
  with `q(G_{δ_j}) = noncompactCollisionCount θ_j`), which equals `SO_z(f)` when `z` is
  regular (all `q` are `0`); `CompactFormMeasures θ₀ c`, Haar measures of
  `HasTraceDensity` `c` on `T` and on the centralizer `Ḡ_z` of `z = torusPoint θ₀` in `Ḡ`,
  and `vol(T\Ḡ_z) = μ̄_z(Ḡ_z) / μ_T(T)` — `UnitaryCartan`. Inputs: D13.4,
  `Langlands.Shimura.KottwitzReal.HasTraceDensity`, `ClozelRealPlace.IsTestFunction`,
  `Langlands.TraceFormula.orbitalIntegral`,
  `Langlands.Shimura.ClozelRealPlace.OrbitMeasures`, `UnitaryStableClass`,
  `Langlands.QuotientIntegration.IsCompatible`. Source: Shelstad 1983, p. 2.19 (the signed
  stable orbital integral `O^{st}` with the signs `(−1)^{q(δ)}`, `q(δ) = q(G⁰_δ)`).
- S13.5 `UnitaryStableSmoothExtensionStatement` (scope: D13.4): let `G` be as in D13.4,
  `μG` a Haar measure, `c > 0` and `f` with `IsTestFunction f` such that `SO_γ(f) = 0` for
  every `γ` with `IsRegularPoint γ` and not `IsEllipticPoint γ` and every
  `StableClassMeasures μG γ c`. Then there is `F : (ι × Fin n → ℝ) → ℂ` with
  `ContDiff ℝ ∞ F` and `F θ = SO_{torusPoint θ}(f)` for every `θ` with `V(θ) ≠ 0` and every
  `StableClassMeasures μG (torusPoint θ) c`. Inputs: D13.4, D13.5.
  Source: Shelstad 1983, Lemma 2.9.2, p. 2.19 (under (2.9.1), p. 2.18, the vanishing of the
  stable orbital integrals on the non-elliptic regular set, `γ ↦ Φ^{st}_T(γ, f)` extends
  smoothly to every compact Cartan subgroup `T(ℝ)`); the proof given there: Harish-Chandra's
  jump relations make `Δ · Φ^{st}_T` smooth on `T` and anti-invariant under `W_ℂ`, and such
  a function is `C^∞`-divisible by `Δ`, by its Fourier series (on `T`, `Δ` and `V` differ by
  a nowhere vanishing factor). The properties of orbital integral functions used are
  Bouaziz 1994, §3.2, conditions I1–I4, pp. 579–581 (I2: smoothness across the walls of
  compact roots; I3: the jump relations across those of noncompact roots), and
  Théorème 3.2.1, p. 581, with the stable version §6, Théorème 6.2.1, p. 592.
  Proof route (global character expansion instead of jump relations): S13.9 supplies the
  stable class measures at all regular points; S13.10 at regular non-elliptic points turns
  the hypothesis into `∫_G f · (φ ∘ χ) dμG = 0` for every continuous `φ` of the characteristic
  polynomials supported near a non-elliptic regular one; a Casimir operator, which acts on
  functions of the characteristic polynomials, then gives rapid decay of the coefficients
  `∫_G f · χ̄_λ` of `f` against the characters of the finite-dimensional representations of
  `Ḡ`, so that `θ ↦ ∑_λ (∫_G f · χ̄_λ) χ_λ(torusPoint θ)` converges in `C^∞`; S13.10 at
  `torusPoint θ` with Jacobian `|V(θ)|²` identifies this sum with a constant multiple of
  `SO_{torusPoint θ}(f)` at regular `θ`.
- S13.6 `UnitaryOrbitalDerivativeLimitStatement` (scope: D13.4), Harish-Chandra's limit
  formula: for every `f` with `IsTestFunction f`, Haar `μG`, `c > 0`, `θ₀` with
  `z = torusPoint θ₀`,
  `M_z : OrbitMeasures μG z c` and `N : CompactFormMeasures θ₀ c`, the function
  `Φ_f(θ) = V(θ) · O_{torusPoint θ}(f)` (orbit measures of density `c`; the value does not
  depend on their choice) is smooth on the open set of `θ` with `V(θ) ≠ 0`,
  `∂(ϖ_z)V(θ₀) ≠ 0`, and
  `∂(ϖ_z)Φ_f(θ) → (−1)^{q(G_z)} · (|W(G_z, T)| / |W_ℂ(z)|) · ∂(ϖ_z)V(θ₀) · vol(T\Ḡ_z) · O_z(f)`
  as `θ → θ₀` with `V(θ) ≠ 0`. Here `W_ℂ(z) = ∏_{i,λ} S_{m_{iλ}}` is the
  stabilizer of `z` in `W_ℂ` (`m_{iλ}` the multiplicity of `λ` in `z_i`) and
  `W(G_z, T) = ∏_{i,λ} S_{p_{iλ}} × S_{q_{iλ}}`, so the ratio is
  `∏_{i,λ} binom(m_{iλ}, p_{iλ})⁻¹`. The limit is the same from every chamber, although
  `Φ_f` itself jumps across the walls of noncompact roots. Inputs: D13.4, D13.5.
  Source: Harish-Chandra 1966, Lemma 23, p. 33 (`F_f(γ; ϖ) = c ∫_{G/G_γ} f(xγx⁻¹) dx*` with
  `c ≠ 0`, `ϖ` the product of the positive roots of the centralizer, for the connected
  semisimple groups of that paper; the meaning of the left side is referred there to
  Harish-Chandra's earlier Lemma 40). For `G = ∏_i U(p_i, n − p_i)` the passage from the
  semisimple group is by `G = Z · ∏_i SU(p_i, n − p_i)` with `Z ≅ U(1)^ι` compact and central.
  Shelstad 1983, p. 2.21, writes the constant in her normalization (citing Warner 1972,
  Theorem 8.5.1.6). The constant above is the one for `V`, angle derivatives and one
  trace-form density, fixed by three checks. (i) For `Ḡ` (all `p_i = n`) `O_{torusPoint θ}(f)`
  is continuous with value `vol(T\Ḡ_z) O_z(f)` at `θ₀` and every derivative of `V` of order
  `< m_z` vanishes at `θ₀`, which gives sign `+` and ratio `1`. (ii) Summed over the stable
  class (S13.7, proof route), the formula gives Shelstad's Lemma 2.9.3: `V(wθ) = sgn(w)V(θ)`,
  and the `w ∈ W_ℝ\W_ℂ` with `w·z` in the class of `δ` number `|W_ℂ(z)| / |W(G_δ, T)|`. (iii)
  For `su(1,1)` and `su(2)` on the Lie algebra: with the orbit measures `dx₁ dx₂ / |x₀|` on the
  hyperboloids `x₀² − x₁² − x₂² = r²` and on the spheres, the derivative of
  `r ↦ π(rH) ∫_{G/T} f(Ad(g) rH) dġ` tends from both sides of `0` to `−1/2` times its value for
  `su(2)`.
- S13.7 `UnitaryStableOrbitalLimitStatement` (scope: D13.4): under the hypotheses of S13.5,
  for every `θ₀` with `z = torusPoint θ₀`, `M_z : TorusStableClassMeasures μG θ₀ c` and
  `N : CompactFormMeasures θ₀ c`, `SO_{torusPoint θ}(f) → vol(T\Ḡ_z) · O^{st}_z(f)` as
  `θ → θ₀` with `V(θ) ≠ 0`, for every choice of `StableClassMeasures` at
  `torusPoint θ`; equivalently `F θ₀ = vol(T\Ḡ_z) · O^{st}_z(f)` for the `F` of S13.5. Inputs:
  S13.5, S13.6. Source: Shelstad 1983, Lemma 2.9.3, p. 2.20, with `O^{st}` as defined on
  p. 2.19 (signs `(−1)^{q(δ)}`, sum over `Ω(G⁰_{γ₀}, T)\Ω(G, T)/Ω(G(ℝ), T(ℝ))`). Proof route:
  `V · F` is smooth; summing S13.6 over `w ∈ W_ℝ\W_ℂ` as in check (ii) gives
  `∂(ϖ_z)(V · F)(θ₀) = ∂(ϖ_z)V(θ₀) · vol(T\Ḡ_z) · O^{st}_z(f)`; by Leibniz's rule, since the
  derivatives of `V` of order `< m_z` vanish at `θ₀`, the left side is
  `∂(ϖ_z)V(θ₀) · F θ₀`, and `∂(ϖ_z)V(θ₀) ≠ 0`.
- S13.8 `UnitaryCartanIdentificationStatement` (scope: D13.4): for
  `R = productUnitaryReal ι n p`,
  `IsRegularPoint γ` iff `IsRegular R γ` (D13.1), `IsRegularPoint γ ∧ IsEllipticPoint γ`
  iff `IsEllipticRegular R γ` (D13.2), `IsTestFunction f` iff `f ∈ TestFunction R 1` (D1.6,
  `⁰G = G`), and `O_δ(f)` of D13.5 is `orbitalIntegralOn` of D13.3 for the same measures. So
  S13.5–S13.7 are statements about the objects of D13.1–D13.3 for these groups. Inputs:
  D1.6, D13.1–D13.5. Source: the definitions; `G_ℂ = ∏_i GL_n(ℂ)`, where regular semisimple
  means `n` distinct eigenvalues in each factor, and an element of `U(p, q)` with eigenvalue
  `λ` has eigenvalue `λ̄⁻¹` with the same multiplicity.
- S13.9 `UnitaryRegularStableClassMeasuresStatement` (scope: D13.4): for every Haar measure
  `μG` on `G`, every `c > 0` and every `γ` with `IsRegularPoint γ`,
  `StableClassMeasures μG γ c` (D13.5) is nonempty —
  `UnitaryCartan.StableClassExistence`. Inputs: D13.4, D13.5. Consumer: S13.5 (proof route).
  Source: derived; it is the analogue for `∏_i U(p_i, n − p_i)` and regular points of the
  Library's `harrisKottwitzStableClassMeasures` for the real points of a unitary similitude
  group and semisimple points. Proof route: (a) finiteness — in one factor, two regular
  elements of the unitary group of `J_{p_i}` with the same characteristic polynomial are
  conjugate in it iff the signs of `J_{p_i}` on their eigenlines of eigenvalues of modulus one
  agree (eigenlines of `λ` and `μ` are orthogonal unless `λμ̄ = 1`); this is the case
  `c = 1` of `exists_signatureUnitary_classCode` for the signature `p_i`, and the
  representatives are assembled as in `exists_stableClass_representatives_of_placewise_finite`
  and `nonempty_stableClassMeasures_of_representatives`; (b) normalized measures — the
  centralizer of a regular point is a closed commutative subgroup whose Lie algebra is a
  Cartan subalgebra, on which `B(X, Y) = ∑_i Re tr(X_i Y_i)` is nondegenerate, so a Haar
  measure of `HasTraceDensity` `c` exists, with a compatible quotient measure, as in
  `exists_normalized_sliceCentralizerHaar` and `nonempty_normalized_orbitalMeasures`.
- S13.10 `UnitaryStableWeylIntegrationStatement` (scope: D13.4), with
  `charpolyCoeffs g = χ(g) : ι → Fin n → ℂ` (the coefficients of the characteristic
  polynomials of the `g_i`) and `unitaryWeylJacobian δ u = |det(1 − Ad(u⁻¹))|` on
  `𝔤/𝔤_δ`, where `𝔤 = {X : σ_p(X) = −X}`, `𝔤_δ = {X ∈ 𝔤 : Xδ = δX}` and `Ad(g)X = gXg⁻¹`
  (`0` when `1 − Ad(u⁻¹)` does not preserve `𝔤_δ`): for every Haar `μG`, `c > 0`, `γ₀` with
  `IsRegularPoint γ₀` and `M₀ : OrbitMeasures μG γ₀ c`, there are a neighbourhood `N` of
  `χ(γ₀)` and an open neighbourhood `U` of `γ₀` in the centralizer `G_{γ₀}`, consisting of
  regular points, such that
  `∫_G f(g) φ(χ(g)) dμG = ∫_U φ(χ(u)) · unitaryWeylJacobian γ₀ u · SO_u(f) dμ₀(u)`, with `μ₀`
  the Haar measure of `M₀`, for every continuous `φ` vanishing outside `N`, every `f` with
  `IsTestFunction f` and every choice of `StableClassMeasures μG u c` at the points `u ∈ U` —
  `UnitaryCartan.StableWeylIntegration`. Inputs: D13.4, D13.5, and the linear Lie group
  structure of `G` (proposed module `UnitaryCartan.LieStructure`: `unitaryLie`,
  `isExpLieAlgebra_unitaryLie`, `unitaryCentralizerLie`). Consumer: S13.5 (proof route): at
  non-elliptic `γ₀` it turns the vanishing of `SO` into the vanishing of
  `∫_G f · (φ ∘ χ)`, and at `γ₀ = torusPoint θ₀` the Jacobian is `|V(θ)|²` at
  `u = torusPoint θ`. Source: Harish-Chandra's Weyl integration formula with the transverse
  Jacobian of conjugation, Wallach 1988, §2.4.4, pp. 63–64, applied on each Cartan subgroup of
  the stable class of `γ₀` and transported to `G_{γ₀}` by the stable conjugations, which
  preserve the trace-form densities and the Jacobian; the Weyl group factor cancels because
  the points of a Cartan subgroup `T_j` with characteristic polynomials `χ(γ₀)` form free
  orbits of `W(G, T_j)`, one for each conjugacy class of `G` in the stable class. Proof route:
  the Weyl integration formula for a closed commutative subgroup `H` of a linear Lie group
  with exponential Lie algebra `𝔥` (proposed module
  `Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward`,
  `IsExpLieAlgebra.exists_conjOrbitMap_pushforward`: near `(H g₀, u₀)` with
  `det(1 − Ad(u₀⁻¹))|_{𝔤/𝔥} ≠ 0` the map `(Hx, u) ↦ x⁻¹ux` pushes `ν ⊗ |det(1 − Ad(u⁻¹))| μH`
  to the restriction of `μG`), applied to the centralizers of the representatives.
- B13.1 `harrisNormOneDiscreteSeriesCoefficient_of_general` — `Bridge.HarrisSimilitude`.
  Derives the six statements of the module
  `Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction` from S13.1–S13.3
  and the rank-one form of S13.4 for `R = harrisSimilitude D C` (connected real points,
  S3.2, and the split-rank bound of D14.3), and with
  `harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs` the consumer of §5.8. The
  identifications: `IsRegular` with `IsRegularSemisimple` and `IsEllipticRegular` with
  `IsElliptic` at regular points (D13.1, D13.2), the Harris regular character functions
  as extensions of those of D13.1′ (its instances), `OrbitalMeasures` as an
  `OrbitalMeasureData` (D13.3), the Harris tests and traces through S1.9, and the
  Harris density form through rank-one S13.4. Inputs: S13.1–S13.3, the rank-one
  form of S13.4, the Harris instance of D14.3, S1.9, S3.2, Library
  `HarrisNormOneDiscreteSeriesCoefficientStatement` (module
  `Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientOrdinaryOrbitalReduction`) and
  the six statements (§5.8).
- B13.2 `harrisShelstadWeylNumerator_of_general`: the Library's
  `Langlands.Shimura.KottwitzReal.HarrisShelstadWeylNumeratorStatement D C` (module
  `Langlands.Shimura.PEL.HarrisShelstadWeylDivision`) from S13.5 and S13.7 for
  `ι = E →+* ℝ` and `p τ = if τ = C.distinguished then n − 1 else n` —
  `Bridge.HarrisSimilitude`. (i) An elliptic `γ₀` has multiplier `c₀ > 0` (since
  `D.rank_gt_one`), and the orbital integrals of a Harris test function `f` at points of
  multiplier `c₀` are those of `g ↦ f(√c₀ g)` on `G₁ = normOne σ` (`orbitalTest`).
  `pointMatrices` identifies the multiplier-one subgroup of `G₁` with
  `productUnitaryGroup (E →+* ℝ) n p` (closed embedding and values:
  `Langlands.Shimura.PEL.HarrisKottwitzMatrixRealization`). When `E = ℚ` and `n = 2`, `G₁`
  also contains elements of multiplier `−1`, and a `G₁`-orbit is the union of at most two
  orbits of the multiplier-one subgroup. (ii) The Harris stable classes, measures and
  `HasTraceDensity` (for `∑_τ Re tr`) are those of D13.5 with the same density scale, and on
  a stable class `compactFormSign D C γ₀ · centralizerSign D C δ = (−1)^{q(G_δ)}`, since
  `compactFormSign` is `(−1)^{q(G*_{γ₀})}` and `centralizerSign` is Kottwitz's
  `e(G_δ) = (−1)^{q(G*_δ) − q(G_δ)}`; the stable invariance of `compactFormSign` is
  `Langlands.Shimura.PEL.HarrisKottwitzCentralizerSign`. So
  `compactFormSign · stableOrbitalIntegral = O^{st}`, and the weighted integrals carry
  `vol(Ḡ_z) = vol(T) vol(T\Ḡ_z)`. (iii) `harrisAngularDiagonalPoint … x` is the torus point
  at `θ₀ + x`, and `harrisCollisionProduct d x = ∏ i(x_{τj} − x_{τi})` is the product of the
  linear terms of the collision factors of `V` at `θ₀`. With `F` from S13.5,
  `N(x) = harrisCollisionProduct d x · vol(T) · F(θ₀ + x)` is smooth, vanishes on the
  collision walls and is the consumer's product at regular points; its `m`-th derivative
  along `v` at `0` is `m! · harrisCollisionProduct d v · vol(T) F(θ₀)` (Leibniz's rule, the
  product being homogeneous of degree `m`), and S13.7 identifies `vol(T) F(θ₀)` with
  `compactFormSign D C γ₀` times the weighted stable orbital integral at `γ₀`. The Library's
  `harrisShelstadEllipticLimit_of_weylNumerator` and `harrisShelstadEllipticLimit_of_diagonal`
  (module `Langlands.Shimura.PEL.HarrisShelstadCartanReduction`) then give
  `HarrisShelstadEllipticLimitStatement`. Inputs: D13.4, D13.5, S13.5, S13.7,
  Library `HarrisShelstadWeylNumeratorStatement`, `harrisAngularDiagonalPoint`,
  `harrisCollisionProduct`, `StableClassMeasures`, `stableOrbitalIntegral`,
  `compactFormSign`, `centralizerSign`. Consumer: §5.9.
- B13.3 `harrisMultiplierOneWeylCharacter_of_general` —
  `Bridge.HarrisMultiplierOneDiscreteSeriesCharacter`. Derives the Library's
  `HarrisMultiplierOneWeylCharacterStatement` (module
  `Langlands.Shimura.PEL.HarrisEllipticCharacterWeylReduction`) from S13.1″; with
  `harrisEllipticCharacterWeylReduction` of the same module this gives
  `HarrisRegularEllipticCharacterSumStatement`. The block infinitesimal character of a
  packet summand is the Library's `harrisUnitaryBlockInfinitesimalCharacter`; the
  identification of the parameter and the sign are described in §5.12. Inputs: S13.1″,
  Library `HarrisMultiplierOneWeylCharacterStatement`,
  `harrisUnitaryBlockInfinitesimalCharacter` (§5.12).

### WP14. Separation of regular orbital integrals by tempered characters

S13.4 asks that the tempered characters determine the regular orbital integrals of
`f = φ + c b` on `⁰G`. Arthur 1978, Theorem 2 and its Corollary (a), p. 388, states this
for Schwartz functions, but the paper is an announcement: the proofs of its Theorems 1
and 2 "will appear elsewhere" (p. 388). Bouaziz 1994, p. 582, attributes the density
statement for compactly supported tests (his Corollary 3.3.2 (c)) to Arthur 1984,
Theorem 1.1.1 (**missing**). He derives it from his (a) and from "the non-stable
analogue of Lemma 5.3" of Shelstad 1979. This package plans that analogue: Harish-Chandra's
downward induction over the conjugacy classes of Cartan subgroups. Shelstad 1979, p. 13,
orders these classes by inclusion of their split tori; the induction here uses the
coarser order by split rank, which suffices because the Cayley transforms met in S14.4
raise the split rank by one. Shelstad 1979, Lemma 5.3, pp. 40–41, carries out the induction for stable orbital integrals
and the stable characters of tempered parameters. The items below are the non-stable
form: tempered characters and ordinary orbital integrals take their place. Throughout,
`μ` is a Haar measure on `⁰G`, as in WP13.

*Function space.* Shelstad's lemma is stated for `f` in Harish-Chandra's Schwartz space
`𝒞(G)`. Her induction step uses that the normalized orbital integral "extends to a
Schwartz function on T" (p. 40). The induction below runs on `𝒞(⁰G)` (D14.0),
which contains the whole family `φ + c b` of S13.4. A test `φ ∈ TestFunction R χ`
restricted to `⁰G` lies in `C_c^∞(⁰G) ⊆ 𝒞(⁰G)`. The coefficient `b` lies in `𝒞(⁰G)`:
S6.7 applies to its `U(𝔤_ℂ)`-derivatives, which are again `K`-finite coefficients of
`π`. Beyond the compact case, the coefficient case needs only the Schwartz forms of S14.3
and S14.4 and the Fourier analysis of S14.8 for Schwartz functions on `H`. The Schwartz
form of S14.3 is the continuity of `f ↦ F_f^H` from `𝒞(⁰G)` to Schwartz functions on
`H` (Wallach 1988, Theorem 7.4.6 (2), p. 247, and Theorem 7.4.10 (ii), p. 250). No
Paley–Wiener theorem is used.

*Scope.* For a group with connected real points, the Cartan subgroups of `⁰G` are the
intersections with `⁰G` of the groups of real points of the maximal tori over `ℝ`, so
they are abelian. For a group of inner type they need not be: S6.1′ gives `U(1)Q₈`
inside `U(2)`, whose Cartan subgroup is the whole non-abelian group, and
`SL(2, ℝ) × Q₈`, with `Q₈` embedded orthogonally in `GL(4, ℝ)`, has the Cartan
subgroup `SO(2) × Q₈`. For such an `H`, `g ↦ f(g h g⁻¹)` is not right-`H`-invariant
when `h` is not central in `H`, so an integral over `⁰G/H` is not defined. A regular
element `γ` need not commute with its Cartan subgroup, and the irreducible characters
of `H` need not be linear. Bouaziz 1994, §3.1, p. 579, for groups of Harish-Chandra's class
(§1.2, p. 576), integrates instead over `G/Z(G, γH⁰)`, `H` the Cartan subgroup
containing `γ`; Wallach 1988, 2.4.4, p. 63, and 7.4.1, p. 243,
write `G/H` without assuming `H` abelian and leave the point open. All items of WP14 are therefore stated for
connected real points, the scope of S13.4 (S14.8 is not about `R`). The Levi subgroups
`MA = Z_G(A)` that occur are those of D6.1′ and S5.1′, again with connected real points
by §1.7 (iv), so S14.5 for `M` means S14.5 for `R' = MA` with `⁰R' = M`. Where Knapp
1986 treats connected linear groups, Wallach 1988 (§2.3, §2.4, §7.4, for the class of
§1.1 under inner type) and Shelstad 1979 (`G = 𝐆(ℝ)`, `𝐆` connected) cover finitely
many components.

*Restriction of the Lean statements.* As in WP13, the items use D1.6, D1.7, D4.1, D5.1
and D7.1. At the commit named in the introduction for WP14, the Library's directory
`Langlands/Representation/RealReductive/` contains the modules `Basic`, `LieAlgebra`
and `MaximalCompactStatement`, and none of these definitions.

- D14.0 `schwartzSpace R` — `Schwartz`. `𝒞(⁰G)` is the space of smooth `f : ⁰G → ℂ`
  with `sup_g |(L(X) R(Y) f)(g)| Ξ(g)⁻¹ (1 + σ(g))^r < ∞` for all `X, Y ∈ U(𝔤_ℂ)` and
  `r ≥ 0`, with these seminorms. Here `L` and `R` are the left and right derivatives,
  `Ξ` is as in D7.1 and `σ` as in S6.7. Inputs: D1.3, D1.6, D7.1, S1.2, and the
  Library's `Langlands.HarishChandraSchwartz.weight` and `nu` (module
  `Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic`) for the seminorms of order
  zero (§3.5). Source: Knapp 1986, §XII.4, pp. 447–451. Consumers: S14.3, S14.4, S14.7, S14.9,
  S13.4.
- D14.1 `IsCartanSubalgebra`, `cartanSubgroup`, `IsThetaStableCartan`, `splitRank`,
  `cartanWeylGroup` — `Cartan`. A Lie subalgebra `𝔥` of `𝔤` (D1.3) is a Cartan
  subalgebra if it is one in Mathlib's sense (`LieSubalgebra.IsCartanSubalgebra`:
  nilpotent and self-normalizing). Its Cartan subgroup in `⁰G` is
  `H = {g ∈ ⁰G : Ad(g)X = X for all X ∈ 𝔥}` (D1.7, `adjoint`). The subalgebra `𝔥` is
  θ-stable if `θ𝔥 = 𝔥` for the differential of the Cartan involution (§1.3). Then
  `𝔥 = 𝔱 ⊕ 𝔞` with `𝔱 = 𝔥 ∩ 𝔨` and `𝔞 = 𝔥 ∩ 𝔭`. Write `A_H = exp(𝔞 ∩ ⁰𝔤)`, `⁰𝔤` the
  Lie algebra of `⁰G` (under inner type `𝔤 = ⁰𝔤 ⊕ 𝔞_G`, §1.7). The split rank of `H`
  is `dim 𝔞 − dim 𝔞_G`, and `W(⁰G, H) = N_{⁰G}(H)/H`. The parabolic pairs below have
  split component `exp 𝔞`, which contains `A_G`. Inputs: D1.1, D1.3, D1.6, D1.7,
  Mathlib `LieSubalgebra.IsCartanSubalgebra`. Source: Wallach 1988, §2.3, pp. 56–59.
  Consumers: S14.1–S14.9.
- D14.3 `HasSplitRankAtMostOne` — `SplitRankOne`. A linear real reductive group `R`
  has split rank at most one if `R.splitRank 𝔥 ≤ 1` for every Cartan subalgebra `𝔥`
  satisfying `R.IsCartanSubalgebra 𝔥` and `R.IsThetaStableCartan 𝔥`. This is a bound
  on the split dimension after removing `𝔞_G`. The bound uses the θ-stable Cartans
  of D14.1 and Wallach 1988, §2.3, printed pp. 56–59
  (`wallach-1988-real-reductive-groups-i`, SHA-256
  `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`).
  There are only the split ranks `0` and `1` to consider in S14.1 and S14.2.
  At rank `1` the attached parabolic is minimal and its `M` is compact, so the
  descent in S14.3 takes place in a compact group and the Levi characters
  in S14.6–S14.7 are compact-group characters. In S14.4 each jump from
  a rank-zero Cartan goes directly to rank `1`, where there are no higher-rank
  jumps. S14.8 needs compact Fourier
  uniqueness and at most one real Fourier variable. Thus S14.9 and its
  application in S13.4 have at most two steps, first rank `1` if it occurs and
  then rank `0`.

  *Order of proof.* S13.4 and every statement in WP14 retain their general
  scopes. For each of them, the rank-one form under `HasSplitRankAtMostOne`
  comes first in the Library as a statement with its proof, followed by the
  proof of the general form. For S14.8 the rank-one form takes `k ≤ 1`.
  Rank-one proofs use only rank-one forms of the other statements in this
  package and S13.4. The bridge to `HarrisNormOneCoefficientOrbitalVanishingStatement`
  uses the rank-one form of S13.4 and the bound for `harrisSimilitude`.
- S14.1 `CartanSubgroupStatement` (scope *connected real points*): (a) every Cartan
  subalgebra of `𝔤` is `Ad(⁰G)`-conjugate to a θ-stable one, and there are finitely
  many conjugacy classes; (b) for θ-stable `𝔥`, `H` is abelian, `H = T A_H` with
  `T = H ∩ K` compact and `A_H` a vector group, and `T × A_H → H` is a homeomorphism;
  (c) the regular elements of `⁰G` (D13.1) form an open set of full `μ`-measure, and
  every regular `γ` lies in exactly one Cartan subgroup `H_γ`, that of the Cartan
  subalgebra `{X : Ad(γ)X = X}`, which has finite index in the centralizer
  `Z_{⁰G}(γ)`; (d) `W(⁰G, H)` is finite. *Derivation of (c).* Write `G = 𝐆(ℝ)` with
  `𝐆` connected reductive, and let `s` be the semisimple part of a regular `γ`. The
  generalized `1`-eigenspace of `Ad(γ)` is the Lie algebra of `Z_𝐆(s)`, so `Z_𝐆(s)⁰`
  has dimension the rank and is a maximal torus `𝐓`. The unipotent part of `γ` lies in
  `Z_𝐆(s)⁰ = 𝐓` and is therefore `1`, so `γ = s`. Then `H_γ = 𝐓(ℝ) ∩ ⁰G`, since
  `Z_𝐆(Lie 𝐓) = 𝐓`, and
  `Z_{⁰G}(γ)/H_γ` embeds in the finite group `(Z_𝐆(γ)/𝐓)(ℝ)`. Under inner type
  alone (c) can fail: see the Scope paragraph. Inputs: D13.1, D14.1, S1.2, S1.4.
  Source: Wallach 1988, §2.3, pp. 56–59; Knapp 1986, Theorem 5.22, pp. 130–131 (the
  regular set, connected linear groups); (c) is derived as above. Consumers:
  S14.2–S14.9.
- S14.2 `WeylIntegrationStatement` (scope *connected real points*): let `H_1, …, H_r` be
  θ-stable representatives of the conjugacy classes of Cartan subgroups of `⁰G`, `μ_j`
  a Haar measure on `H_j` and `ν_j` the measure on `⁰G/H_j` compatible with `μ` and
  `μ_j` (`Langlands.QuotientIntegration.IsCompatible`). For every `μ`-integrable `f`,
  `∫_{⁰G} f dμ = Σ_j |W(⁰G, H_j)|⁻¹ ∫_{H_j} |D(h)| ∫_{⁰G/H_j} f(g h g⁻¹) dν_j(ġ) dμ_j(h)`,
  the iterated integrals converging absolutely. The inner integral is defined because
  `H_j` is abelian (S14.1 (b)), so `g ↦ f(g h g⁻¹)` is right-`H_j`-invariant. Here
  `D(h) = det((1 − Ad h)|_{𝔤/𝔥_j})` is the Weyl discriminant of D13.1 at the regular
  points of `H_j`. Inputs: D13.1, D14.1, S14.1, Library
  `Langlands.QuotientIntegration.IsCompatible`. Source: Wallach 1988, 2.4.4 (§2.4,
  pp. 60–64), in the form of 7.4.1, p. 243; Knapp 1986, Proposition 5.27 (§V.6,
  pp. 137–141; cited on p. 402). Consumers: S14.6, S14.7, S14.9.
- D14.2 `rhoCover`, `weylDenominator`, `invariantIntegral` — `InvariantIntegral`. Let
  `R` have connected real points, `H` be θ-stable and `Φ⁺` a positive system of the
  roots of `(𝔤_ℂ, 𝔥_ℂ)`. As `R` is then of inner type (§1.7 (iv)), `Ad(h)` for `h ∈ H`
  is an element of the adjoint group of `𝔤_ℂ`
  centralizing `𝔥_ℂ`, so it acts on the root space of `α` by a scalar `ξ_α(h)`, and
  `ξ_{2ρ} = ∏_{α∈Φ⁺} ξ_α` is a continuous character of `H`. The *ρ-cover* is
  `H̃ = {(h, z) ∈ H × ℂˣ : z² = ξ_{2ρ}(h)}`, with `ξ_ρ(h, z) = z`. Harish-Chandra's
  acceptable groups use the same device. It removes the integrality hypothesis of Knapp
  1986, p. 402, and Wallach 1988, 7.4.8, p. 248, under which `H̃ ≅ H × {±1}`. For
  another positive system `Φ'⁺` the covers are identified through the character
  `ξ_{ρ'−ρ}`, since `ρ' − ρ` is a sum of roots. Set
  `Δ(h̃) = ξ_ρ(h̃) ∏_{α∈Φ⁺} (1 − ξ_α(h)⁻¹)` and
  `ε_R(h) = sign ∏_{α∈Φ⁺ real} (1 − ξ_α(h)⁻¹)`. For `f ∈ 𝒞(⁰G)` and regular `h`,
  `F_f^H(h̃) = ε_R(h) Δ(h̃) ∫_{⁰G/H} f(g h g⁻¹) dġ`, with the quotient measure of S14.2.
  Then `|ε_R Δ| = |D|^{1/2}`, and `F_f^H(h, −z) = −F_f^H(h, z)`. Inputs: D1.7, D13.1,
  D14.0, D14.1, S14.1. Source: Knapp 1986, p. 402
  (`F_f^{G/T}(h) = ε_R^T(h) D_T(h) ∫_{G/T} f(xhx⁻¹) dẋ`, as in §X.3, pp. 347–353);
  Wallach 1988, 7.4.8 (1), p. 249; Harish-Chandra 1966, Theorem 6, p. 32 (convergence
  for `f ∈ 𝒞(G)`), and Lemma 28, p. 37. Consumers: S14.3–S14.5, S14.7, S14.9.
- S14.3 `InvariantIntegralRegularityStatement` (scope *connected real points*): let `H = T A_H` be
  θ-stable, `Φ⁺` a positive system of the roots of `(𝔤_ℂ, 𝔥_ℂ)`, `F_f^H = F_f^{H,Φ⁺}` the
  invariant integral of D14.2 on the ρ-cover `H̃`, with the quotient measure of D14.2, and
  `f ∈ 𝒞(⁰G)`. (a) The integral defining `F_f^H` converges absolutely at every regular
  `h`. `F_f^H` extends to a smooth function on the open set `H̃''` of the `h̃` with
  `ξ_α(h) ≠ 1` for every imaginary root `α` of `(𝔤_ℂ, 𝔥_ℂ)` (D14.2), equivalently every
  root vanishing on `𝔞 = 𝔥 ∩ 𝔭`. It lies in the
  Schwartz space of `H̃''` (seminorms `sup (1 + log‖h‖)^r |∂(u)F|`), and `f ↦ F_f^H` is
  continuous from `𝒞(⁰G)` to that space. (b) If `f` has compact support, so has `F_f^H`
  in `H̃`. (c) `F_f^H` extends smoothly across the walls of the compact imaginary roots,
  to the open set `H̃_{In-reg}` of the `h̃` with `ξ_α(h) ≠ 1` for every noncompact
  imaginary root `α`. Let `g ∈ N_{⁰G}(H)` and `g·Φ⁺ = {α ∘ Ad(g)⁻¹ : α ∈ Φ⁺}`. Then
  `F_f^{H,Φ⁺}(g⁻¹hg, z) = F_f^{H,g·Φ⁺}(h, z)` on the ρ-cover of `g·Φ⁺`, and with the
  covers identified as in D14.2, `F_f^{H,g·Φ⁺} = ε_I(g) ε_{RC} F_f^{H,Φ⁺}`. Here the
  imaginary signature `ε_I(g) = (−1)^{n_I}`, with `n_I` the number of imaginary roots in
  `g·Φ⁺ ∖ Φ⁺`, does not depend on `Φ⁺` and is trivial on `H`, and
  `ε_{RC}(h) = (−1)^{n_C} ∏_α sign ξ_α(h)`, with `n_C` the number of complex roots in
  `g·Φ⁺ ∖ Φ⁺` and the product over its real roots. Together,
  `F_f^{H,Φ⁺}(g⁻¹hg, z ξ_{ρ'−ρ}(h)) = ε_I(g) ε_{RC}(h) F_f^{H,Φ⁺}(h, z)` with `ρ'` the half
  sum of `g·Φ⁺`: Bouaziz's relation (*) in the normalization of D14.2. Bouaziz normalizes
  the real and complex roots by absolute values, so `ε_{RC}` does not occur there.
  *Route.* Adapted positive system. Let `A = exp 𝔞`, `P = MAN` a cuspidal parabolic pair
  with `MA = Z_G(A)` (D6.1′), and `Φ⁺₀` the positive system ordered first by an element of
  `𝔞` that is regular for `Φ(P, A)` and positive on it, then by `i𝔱`, with half sum `ρ₀`.
  Its set `Σ` of nonimaginary roots is stable under `α ↦ ᾱ`, the conjugation relative to
  `𝔤`, which fixes `α|_𝔞`, and `{α|_𝔞 : α ∈ Σ} = Φ(P, A)`: the hypotheses of Wallach 7.4.8. As
  `ξ_ᾱ(h)` is the complex conjugate of `ξ_α(h)`, the complex roots of `Σ` pair to
  `|1 − ξ_α(h)⁻¹|²`, and `ε_R` makes the real factors positive. So for `Φ⁺₀`,
  `ε_R(h) Δ(h̃) = z ∏_{α∈Φ⁺₀ imaginary} (1 − ξ_α(h)⁻¹) |∏_{α∈Σ} (1 − ξ_α(h)⁻¹)|`, which is
  Wallach's `Δ_H(h)` with `z` for `h^ρ`. Without stability under conjugation this fails: for
  `SL(2, ℂ)` as a real group, its diagonal Cartan subgroup, `Φ⁺ = {α, −ᾱ}` and
  `h = diag(e^{iπ/4}, e^{−iπ/4})`, the two factors give `(1 + i)² = 2i`, not `2`. Passage to
  `Φ⁺`: `1 − ξ_α⁻¹ = −ξ_α⁻¹ (1 − ξ_{−α}⁻¹)` and `ρ − ρ₀ = Σ_{α∈Φ⁺∖Φ⁺₀} α` give
  `F_f^{H,Φ⁺}(h, z ξ_{ρ−ρ₀}(h)) = (−1)^{n_I + n_C} ∏ sign ξ_α(h) · F_f^{H,Φ⁺₀}(h, z)`, with
  `n_I`, `n_C` the numbers of imaginary and complex roots in `Φ⁺ ∖ Φ⁺₀` and the product over
  its real roots; this is the computation behind (c). The factor is locally constant of
  modulus one, `(h, z) ↦ (h, z ξ_{ρ−ρ₀}(h))` is a diffeomorphism of the ρ-covers over `H`,
  and `H̃''` and `H̃_{In-reg}` are defined by imaginary roots only. So convergence,
  smoothness, bounds and supports in (a)–(c) pass from `Φ⁺₀` to `Φ⁺`. (a), smoothness and
  bounds for `Φ⁺₀`: Wallach reduces to the Levi subgroup. The roots of `(𝔪_ℂ, 𝔱_ℂ)` are, by
  restriction to `𝔱`, the imaginary roots, so Wallach's `H''` is the image of `H̃''` in `H`.
  Let `h = ta` with `t ∈ T` and `a ∈ A`, let `ρ_Σ` be the half sum of `Σ` and
  `ρ_M = ρ₀ − ρ_Σ`. Then `ρ₀ = ρ_P` on `𝔞`, and `ρ_Σ = 0` on `𝔱` since `ᾱ = −α` there.
  Let `f̄(x) = ∫_K f(k x k⁻¹) dk` be the average over `K`-conjugation (7.4.4 (1), p. 245)
  and `u_a(m) = (f̄)^P(ma) = a^{−ρ_P} ∫_N f̄(n m a) dn` its constant term (7.2.1, p. 231),
  which equals `a^{ρ_P} ∫_N f̄(m a n) dn` since `Ad(a)` scales the Haar measure of `N` by
  `a^{2ρ_P}`. Wallach 7.4.8 (2), which integrates over `K`, the change of variables on `N` of
  Lemma 7.4.9 and 7.4.10 (1) give `F_f^{H,Φ⁺₀}(ta, z) = c_P ζ F_{u_a}^T(t, z_M)`; Knapp's
  Lemma 10.17 is the parallel formula. The average is needed: for `SL(2, ℝ)`, `P` upper
  triangular and `h = diag(2, 1/2)`, a function `f ≥ 0` supported off `P` and positive at
  `k h k⁻¹`, `k` the rotation through `π/4`, has constant term `0` on `MA` but a positive
  orbital integral at `h`. Here `F_{u_a}^T` is the invariant integral of D14.2
  for the compact Cartan subgroup `T` of `⁰M` (for `R' = MA`, as in the Scope paragraph) at
  `(t, z_M)` with `z_M² = ξ_{2ρ_M}(t)`, `c_P > 0` depends on the compatible quotient
  measures, and `ζ = z/(a^{ρ_P} z_M)`. Now `ζ² = ξ_{2ρ_Σ}(t)`, where `2ρ_Σ` is a sum of roots
  vanishing on `𝔱` and `T` is compact. So `ζ`, a continuous function on the fibre product of
  the two covers, is locally constant of modulus one. Wallach's 7.4.10 (2),
  `F_f^H(ta) = F_{u_a}^T(t)`, omits `ζ`, which need not be `1` on a disconnected `T`: in
  `PGL(2, ℝ)` at the class `h` of `diag(−2, 1)`, `z = ±i√2` and
  `F_f^H(h̃) = (3z/2) ∫ f(ghg⁻¹) dġ`, while `F_{u_a}^T(t, z_M) = z_M u_a(t)` with
  `z_M = ±1` is real for real `f`. A locally constant factor of modulus one preserves
  smoothness and the seminorms, so the reduction of 7.4.10 to Theorem 7.4.6 for `T` in `⁰M`
  stands, and 7.4.10 gives Wallach's `F_f^H` in `𝒞(H'')` for `f ∈ C_c^∞(⁰G)` and the
  continuous extension `𝒞(⁰G) → 𝒞(H'')`. Wallach assumes `ρ` integral, which holds on a
  finite covering `p : G₁ → ⁰G` (7.4.5, p. 246). With `H₁ = p⁻¹(H)`, `G₁/H₁ = ⁰G/H` and the
  orbital integrals of `f ∘ p` are those of `f`. By the displayed equality for `Φ⁺₀`,
  `F_f^{H,Φ⁺₀}(p(h₁), h₁^ρ)` (D14.2) is Wallach's `F_{f∘p}^{H₁}(h₁)`, and
  `F_f^H(h, −z) = −F_f^H(h, z)` covers the other sheet, so smoothness and bounds pass to
  `H̃''`. (a), absolute convergence at a regular `h`, on every component of
  `⁰G` (written on `⁰G`; Wallach's theorem is applied on `G₁`, which changes no orbital
  integral): for `φ ∈ C_c^∞(⁰G)` the value `λ_h(φ)` at `h` of Wallach's `F_φ^H` is `Δ_H(h)`
  times the absolutely convergent orbital integral (7.4.10 (i)), and by (ii)
  `|λ_h(φ)| ≤ C Σ_{i≤N} p_i(φ)` for finitely many Schwartz seminorms `p_i`, of weights
  `(1 + σ)^{s_i}`. Let `r > max s_i + 1` and `Ψ = Ξ (1 + σ)^{−r}`. In the Iwasawa
  decomposition `H(xkg) = H(xκ(kg)) + H(kg)`, so `Ξ(xgy)/Ξ(g)` is bounded above and below
  for `x`, `y` in a compact set (with `Ξ(g⁻¹) = Ξ(g)`), and
  `σ(xgy) ≥ σ(g) − σ(x) − σ(y)` (Harish-Chandra 1966, Lemma 10, p. 15, whose proof
  concerns products `exp X · exp Y` and so applies to `⁰G = K exp 𝔭`). For
  `0 ≤ φ₀ ∈ C_c^∞(⁰G)` with `∫ φ₀ = 1` put `Φ = φ₀ * Ψ * φ₀` and
  `Φ_n = φ₀ * (1_{σ≤n} Ψ) * φ₀ ∈ C_c^∞(⁰G)`. Then `Φ ≥ cΨ`, `0 ≤ Φ_n ↑ Φ`, and
  `p_i(Φ − Φ_n) → 0`, as the derivatives fall on `φ₀`. By monotone convergence
  `∫ Φ(x⁻¹hx) dν(Hx) = lim |λ_h(Φ_n)|/|Δ_H(h)| < ∞`, the `λ_h(Φ_n)` converging as
  `(Φ_n)` is Cauchy for the `p_i` (`Φ` need not lie in `𝒞(⁰G)`); as `|f| ≤ C_f Ψ ≤ C Φ` for
  `f ∈ 𝒞(⁰G)`, the orbital integral of `f` converges absolutely at `h`. By dominated
  convergence (with `Φ`), `F_f^H` is the continuous extension at the regular points. For an
  acceptable connected semisimple group the convergence is Harish-Chandra's estimate (1966,
  Theorem 5). (c), extension: for compactly supported `f` this is Knapp's Proposition 11.8
  and Bouaziz's I2. For `f ∈ 𝒞(⁰G)` take `f_n ∈ C_c^∞(⁰G)` with `f_n → f` in `𝒞(⁰G)`
  (Wallach 7.1.1, Theorem (1), p. 227). The derivatives of the extensions `E_n` of
  `F_{f_n}^H` are continuous on `H̃_{In-reg}`, so their suprema there equal those over the
  dense subset `H̃''`, which (a) bounds by Schwartz seminorms of `f_n − f_m`. Hence the
  `E_n` converge with all derivatives, uniformly on `H̃_{In-reg}`, to a smooth extension of
  `F_f^H`. Inputs: D14.0–D14.2, S14.1 (D6.1′ only for the
  reduction to `M` in the proof). Source: Wallach 1988,
  Theorem 7.4.6, p. 247 (compact `H`), and 7.4.8–7.4.10, pp. 248–250 (general `H`; the
  reduction to `M`, 7.4.10 (2), here with the factor `ζ`), 7.4.4 (1), p. 245 (the average
  over `K`), and 7.2.1, p. 231 (constant term); Knapp 1986, Lemma 10.17, p. 351 (the
  reduction to `MA` with the integral over `K`); Wallach 1988, 7.1.1,
  Theorem (1), p. 227 (density of `C_c^∞` in the Schwartz space) and 7.4.5, p. 246
  (integrality of `ρ` on a covering group); Harish-Chandra 1966, §7, Lemma 10, p. 15
  (subadditivity of `σ`), and §17, Theorem 5, p. 32 (the regular-orbit estimate for
  acceptable connected semisimple `G`); Knapp 1986,
  §XI.6, pp. 407–420; Bouaziz 1994, §3.2, conditions I1–I4, pp. 579–580, and §3.3, (*),
  p. 581, for the signature; Varadarajan 1977, Part II (**missing**). Consumers: S14.4,
  S14.5, S14.7.
- S14.4 `InvariantIntegralExtensionStatement` (scope *connected real points*), the form of the jump
  relations that S14.9 consumes: let `H` be θ-stable of split rank `k` and `f ∈ 𝒞(⁰G)`,
  and suppose that the orbital integrals `∫_{⁰G/H'} f(g h g⁻¹) dġ` vanish at every
  regular `h` of every Cartan subgroup `H'` of split rank greater than `k`. Then `F_f^H`
  extends from the regular set to a smooth function on `H̃` in the Schwartz space of
  `H̃`, with compact support if `f` has. *Route.* By S14.3 (a) and (c), the only
  obstructions lie on the walls of the noncompact imaginary roots `β`. Harish-Chandra's
  jump relations express the jumps of `F_f^H` and its derivatives across such a wall
  through `F_f^{H_β}`, where `H_β` is the Cayley transform of `H` along `β`, of split
  rank `k + 1`. These vanish by hypothesis. Shelstad 1979, p. 40, takes this step in
  the stable form. For compactly supported tests it is part of Bouaziz 1994,
  Théorème 3.3.1, p. 582: the image of the space `I_j(U)` under `Π_j` consists of smooth
  compactly supported functions on the Cartan subgroups `H_i` of `Car_j(G)`. Inputs:
  D14.0–D14.2, S14.1, S14.3. Source: Knapp 1986, §XI.4 (3), p. 402 (the jump formulas
  (11.36) for the two Cartan subgroups of `SL(2, ℝ)` embed in `G`), and §XI.6–XI.7,
  pp. 407–424 (Hirai's patching conditions); Bouaziz 1994, condition I3, pp. 579–581,
  and Théorème 3.3.1, p. 582; Varadarajan 1977, Part II (**missing**). Consumer: S14.9.
- S14.5 `DiscreteSeriesCartanCharacterStatement` (scope *connected real points*): characters of
  discrete series and of their limits on a compact Cartan subgroup. Let `B` be a
  θ-stable Cartan subgroup of `⁰G` of split rank `0`, `Φ⁺` a positive system, `B̃` the
  ρ-cover (D14.2) and `q = dim(⁰G/K)/2`. Let `δ` be a discrete series of `G` modulo
  `A_G` (S6.5) or a representation of `G` with an `A_G`-character whose restriction to
  `⁰G` is a nondegenerate limit of discrete series (D7.2 with `H = ⁰G`, through D1.8),
  with a regular character `Θ_δ` (D13.1′). The tensoring functor of D7.2 translates on
  the identity component of `⁰G`, whose compact Cartan subalgebra is `𝔟 = 𝔥 ∩ 𝔨` for the
  Lie algebra `𝔥` of `B` (D7.1′); the `A_G`-character of `δ` is carried separately and
  is not translated. These groups may coincide: when `𝔞_G = 0`, `⁰G = G`, and when
  moreover `G` is connected, the identity component of `⁰G` is `G` and the translation
  is on `G` itself. For `G = SL₂(ℝ)` (Lie centre `0`, compact Cartan subgroup `SO(2)`)
  these are the translates to `D_1^+` and `D_1^−` of Knapp 1986, §XII.7, p. 460.
  (a) On the regular elements of `B`, `Δ Θ_δ` (a
  function on `B̃`) is a finite combination `Σ_w c_w η_w` of genuine characters `η_w` of
  `B̃` (`η_w(1, −1) = −1`), where `w` runs over `W(⁰G, B)` and `η_w = w · η_1` (the
  covers identified as in D14.2), with `c_w = ε_I(w) c_1` for the imaginary signature
  of S14.3 (c). For connected `⁰G` and the discrete series of parameter `λ` (D7.1‴ for
  `⁰G`, whose compact Cartan subgroup is `B` by D7.1′) it
  is `(−1)^q Σ_{w∈W(⁰G,B)} ε(w) ξ_{wλ}` when `Φ⁺` is the positive system that makes
  `λ` dominant. For that case this is the defining formula of D7.1‴ multiplied by `ξ_ρ`
  on `B̃`, a transcription of the definition; for another `Φ⁺` the sign `ε(λ) = sign ∏_{α∈Φ⁺} ⟨α, λ⟩` of
  Harish-Chandra 1966, Theorem 16, p. 96, enters. For the limit `π(λ, Δ⁺)` it is the
  same sum with `Φ⁺ = Δ⁺`. (b) Let `η` be a genuine character of `B̃`. By (a), its
  coefficient in `Δ Θ_δ` is `c_1` times the sum of `ε_I(w)` over the `w` with
  `w · η_1 = η`, so it is `0` for every `δ` when some `w ∈ W(⁰G, B)` with
  `ε_I(w) = −1` fixes `η`. Otherwise `η` occurs with a non-zero coefficient for some
  such `δ`: a discrete series if the differential `dη` is regular, a nondegenerate limit
  of discrete series if not. The reflection in a compact root `α` with
  `⟨dη, α^∨⟩ = 0` fixes `η` and has `ε_I = −1`, so in the second case `dη` is singular
  only for noncompact roots. Reflections in noncompact roots realized in `⁰G` can fix
  `η` as well. Example: for `R = GL_2(ℝ)`, `⁰G = SL^±(2, ℝ)` and `B = SO(2)`, the
  element `diag(1, −1)` acts on `B` by inversion and on `F_f^B` by `−1`. At `dη = 0`
  the nondegenerate limit is the representation of `SL^±(2, ℝ)` induced from the limit
  `D_1^+` of `SL(2, ℝ)`; its character on `B` is that of `D_1^+ ⊕ D_1^−`, which is `0`
  by Knapp 1986, Corollary 10.13, p. 343 (`n = 1`). S13.1 gives only the existence of a
  regular character; this item gives its values on `B`, the only values that S14.7
  uses. *Route.* Harish-Chandra's construction of the invariant
  eigendistributions `Θ_λ` with these values on `B` and his identification of the
  discrete series characters among them; the limits by Zuckerman's tensoring functor
  (D7.2), which continues the formula to the walls of noncompact roots; the passage to
  finitely many components as in S13.1. Inputs: D7.1‴, D7.2, D13.1′, D14.1, D14.2, S6.1′, S6.5,
  S13.1, S14.1, S14.3. Source: Harish-Chandra 1966, §41, Theorem 16, p. 96 (with the
  eigendistributions `Θ_λ` of his Theorem 15; connected semisimple groups); Knapp 1986,
  §XII.3, pp. 436–446 (the formula on the compact Cartan subgroup), §XII.7, pp. 460–466
  (limits of discrete series), and §XII.8, pp. 467–472 (discrete series of `M`, for the
  passage to finitely many components); Knapp–Zuckerman 1982, Part II, §12, p. 473
  (nondegenerate data). Consumers: S14.7 (through `M`).
- S14.6 `InducedCartanCharacterStatement` (scope *connected real points*): characters of induced
  representations on Cartan subgroups. Let `P = MAN` be a cuspidal parabolic pair
  (D6.1′), `δ` a discrete series or nondegenerate limit of discrete series of `M` with a
  regular character `Θ_δ`, `ν ∈ 𝔞_ℂ^*` with `A_G`-part `χ⁻¹`, and `Θ` a regular
  character of `π_{δ,ν}` (D6.2, S8.3). (a) `Θ` vanishes almost everywhere on the
  regular elements of `⁰G` not conjugate into `MA`. (b) For a θ-stable Cartan subgroup
  `H' ⊆ MA` and almost every regular `h ∈ H'`,
  `|D_G(h)|^{1/2} Θ(h) = Σ_x |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)`, the sum running over a
  set of representatives `x` of the `MA`-conjugacy classes of the elements of `MA` that
  are `⁰G`-conjugate to `h`, with `D_G` and `D_{MA}` the Weyl discriminants of `G` and
  `MA` (D13.1). The sum is finite, and its terms do not depend on the representatives:
  `D_{MA}` and, on the regular set, `Θ_δ ⊗ e^ν` are invariant under conjugation by `MA`.
  If every Cartan subgroup of `MA` that is `⁰G`-conjugate to `H'` is `MA`-conjugate to
  `H'`, the representatives can be taken to be the `w⁻¹ h w`, `w` running over
  representatives in `N_{⁰G}(H')` of `W(⁰G, H')` modulo `W(MA, H')`: Knapp's form of the
  sum (Knapp 1986, (10.27), p. 352). This holds when `𝔞` is the split part `𝔥' ∩ 𝔭` of
  the Lie algebra `𝔥'` of `H'`, the case used in S14.7: a Cartan subgroup of `MA`
  conjugate to `H'` has a split part of the same dimension, so up to conjugation in `MA`
  it is `T'A` with `T'` a compact Cartan subgroup of `M`, and the compact Cartan
  subgroups of `M` are conjugate. In general the sum over `W(⁰G, H')/W(MA, H')` alone
  misses terms: for `G = SL(4, ℝ)` and `P` the upper block-triangular parabolic subgroup
  with two `2 × 2` blocks, `MA` has four conjugacy classes of Cartan subgroups and `G`
  three (Knapp 1986, p. 353). The two classes of `MA` with one diagonal block and one
  block `ℂ^×` are exchanged by the permutation of the blocks, so on such an `H'` the
  terms of the other class are added. *Route.* Knapp's computation of the character of
  an induced representation by the integration formula `G = KMAN` and Fubini, written on
  the Cartan subgroups by S14.2 for `⁰G` and for `MA` ((10.26), p. 350, in the absolute
  value form, with `|D_{MA}|^{1/2}` times the orbital integral of `f^{(S)}` on `MA` equal
  to `|D_G|^{1/2}` times that of `f`, Lemma 10.17, p. 351). The Cartan subgroups of `MA`
  are grouped by their `⁰G`-conjugacy classes, as Knapp 1986, p. 353, prescribes, and
  the result is compared with S14.2 for `⁰G` on `H'`. §2.9 cites the distribution form of
  the formula and does not use it. Inputs: D6.1′, D6.2, D7.2, D13.1, D13.1′, S5.2, S8.3,
  S14.1, S14.2. Source: Knapp 1986, §X.3, (10.20)–(10.27), pp. 347–353 (connected linear
  semisimple groups, p. 347). Consumer: S14.7.
- S14.7 `CartanFourierCoefficientStatement` (scope *connected real points*). Let
  `H = T A_H` be θ-stable of split rank `k`, and let `P = MAN` with `MA = Z_G(A)` as in S14.3.
  Write `F_f^H = F_f^{H,Φ⁺}` for the invariant integral on the ρ-cover `H̃` of D14.2.
  (a) For `f ∈ 𝒞(⁰G)` and an irreducible tempered `τ` with a regular character `Θ_τ`
  (D13.1′), `f Θ_τ` is `μ`-integrable. (b) For every continuous unitary character `η`
  of `H̃` with `η(1, −1) = −1`, there are finitely many irreducible tempered
  representations `τ_i` of `G` with `A_G`-character `χ⁻¹`, regular characters `Θ_i` of
  them and constants `c_i` such that `∫_{H̃} F_f^H η⁻¹ = Σ_i c_i ∫_{⁰G} f Θ_i dμ` for every
  `f ∈ 𝒞(⁰G)` satisfying the hypothesis of S14.4, with `F_f^H` extended by S14.4.
  The characters `η` with `η(1, −1) = 1` give `0`, since `F_f^H` is odd in `z`.

  To specify the inducing parameters, let `Φ_I⁺` be the imaginary roots in `Φ⁺`,
  choose the adapted positive system `Φ₀⁺` of S14.3 with these same imaginary
  positive roots, and put `ρ_I = ½ Σ_{α∈Φ_I⁺} α` and `ρ_Σ = ρ₀ − ρ_I`.
  The imaginary-root cover `H̃_I = {(h,z_I) : z_I² = ξ_{2ρ_I}(h)}` is the product
  `T̃_I × A_H` since the imaginary root characters are trivial on `A_H`. Here `T̃_I`
  is the ρ-cover of the compact Cartan subgroup `T` for `M`. For lifts `x₀ = (h,z₀)`
  to the cover of `Φ₀⁺` and `x_I = (h,z_I)` to `H̃_I`, set
  `ζ(x₀,x_I) = z₀ / (z_I |ξ_{2ρ_Σ}(h)|^{1/2})`. This is a unitary character on the
  fibre product of the covers. Let `x` be the transfer of `x₀` to `H̃` and put
  `κ(h) = ∏_{α∈Φ⁺∖Φ₀⁺ real} sign ξ_α(h)`. Then
  `η_I(x_I) = η(x) ζ(x₀,x_I)⁻¹ κ(h)` is independent of the lift `x₀` and defines a
  genuine unitary character of `H̃_I`.

  The sum is empty when some `w ∈ W(⁰G, H)` with `ε_I(w) = −1` fixes `η_I` under the
  Weyl action on `H̃_I` using the transfers for the imaginary roots. This includes
  the case where `η_I|_{T̃_I}` is singular for a compact root (S14.5 (b)). In the
  other case the `τ_i` are the summands (S8.3) of `π_{δ,ν}` for `IsBasicData P δ ν`
  (D7.2), with `δ` a discrete series or a nondegenerate limit of discrete series
  of `M` whose compact Cartan numerator has a nonzero coefficient at
  `η_I⁻¹|_{T̃_I}`. The differential of `η_I⁻¹` on `𝔞 ∩ ⁰𝔤` gives the split parameter,
  extended by the `A_G`-character `χ⁻¹`.

  *Route.* Write `O_f(h)` for the Cartan orbital integral of `f`. For (a) the
  bound of Harish-Chandra 1966, Theorem 7, pp. 38–39, gives
  polynomial growth of `|D_G|^{1/2} Θ_τ` on each Cartan subgroup. Apply the
  Schwartz bounds of S14.3 (a) to the positive compact approximants in its
  absolute convergence argument, choosing the decay exponent of the smooth
  majorant of `|f|` large enough for the required seminorms. Monotone convergence
  gives rapid decay of `|D_G|^{1/2} O_{|f|}` to the required order, so S14.2
  gives absolute integrability. For (b), set `Δ_I(x_I) = z_I ∏_{α∈Φ_I⁺}(1 − ξ_α(h)⁻¹)`
  and put `F_{I,f}(x_I) = Δ_I(x_I) (|D_G(h)|^{1/2} / |Δ_I(x_I)|) O_f(h)` on the regular set.
  The phase `Δ_I/|Δ_I|` is `z_I b_{Φ_I⁺}(h)` for Bouaziz's `b` in §3.2, p. 579.
  The adapted positive system gives `F_f^{H,Φ₀⁺}(x₀) = ζ(x₀,x_I) F_{I,f}(x_I)`
  by pairing conjugate complex roots and including `ε_R` on the real factors.
  The root-flip calculation of S14.3 gives
  `F_f^H(x) η(x)⁻¹ = (−1)^{n_C} F_{I,f}(x_I) η_I(x_I)⁻¹`, where `n_C` counts
  complex roots in `Φ⁺ ∖ Φ₀⁺`. Both products descend to `H`, and their integrals
  agree up to this sign for Haar measures on the covers pushing forward to the
  same measure on `H`. These identities extend across the walls under S14.4,
  since the phase factors are locally constant on the fibre product and the
  regular set is dense. Under the Weyl action on `H̃_I`, `Δ_I` and `F_{I,f}`
  transform by `ε_I` by the imaginary-root part of S14.3 (c). Any `w` that fixes
  `η_I` with `ε_I(w) = −1` therefore forces the coefficient to vanish.

  In the remaining case use `W(M,T) ⊆ W(⁰G,H)`. Its elements centralize `A_H`
  and its signature is `ε_I`, since the roots for `T` in `M` are the imaginary
  roots for `H` in `G`. Thus S14.5 (b) supplies `δ` for `η_I⁻¹|_{T̃_I}`.
  Apply S14.2 to `f Θ_{π_{δ,ν}}`. The support statement S14.6 (a) restricts the
  Cartans to those conjugate into `MA`. These contain the split centre of `MA`,
  and the Cartans of split rank `k` there are conjugate to `H`. The higher split
  ranks give zero by the hypothesis of S14.4. On `H`, use S14.6 (b) and
  `|D_{MA}(h)|^{1/2} = |Δ_I(x_I)|`. The Weyl integrand is `F_{I,f}` times the sum
  of the translates of `overline(Δ_I) (Θ_δ ⊗ e^ν)` by the coset representatives
  in S14.6 (b), with signs `ε_I(w)`.
  For `m_I = |Φ_I⁺|` one has `overline(Δ_I) = (−1)^{m_I} Δ_I`. Hence S14.5 (a)
  expands the numerator into signed translates of `η_I⁻¹`. Changing variables on
  `H̃_I` cancels each sign with that of `F_{I,f}`, leaving a nonzero multiple of
  `∫ F_{I,f} η_I⁻¹`. Additivity over the summands of the induced representation
  gives the desired linear combination.

  Inputs are D7.2, D13.1′, D14.0–D14.2, S8.3, S13.1, S14.1–S14.6 and S6.1′.
  Shelstad 1979, Lemma 5.3, pp. 40–41, proves the stable form with a stable tempered
  character. Bouaziz 1994, Corollary 3.3.2 (c), p. 582, uses the non-stable analogue,
  with the imaginary signature of §3.3, p. 581. The consumer is S14.9.
- S14.8 `CartanFourierUniquenessStatement` (a statement about abelian Lie groups): let
  `L` be an abelian Lie group with a continuous isomorphism `L ≅ C × ℝ^k`, `C` compact,
  and `F` a continuous integrable function on `L`. If `∫_L F η⁻¹ = 0` for every
  continuous unitary character `η` of `L`, then `F = 0`. This is the injectivity of the
  Fourier transform on `L¹(L)`. For `C × ℝ^k` it follows from the uniqueness of Fourier
  coefficients on the compact abelian Lie group `C` (a torus times a finite group) and
  from Fourier inversion on `ℝ^k`. It is applied to `L = H̃ = T̃ × A_H`; the cover splits
  over the vector group `A_H`. Source: Wallach 1988, 7.A.4, pp. 277–281 (harmonic analysis
  on tori). Consumer: S14.9.
- S14.9 `TemperedOrbitalSeparationStatement` (scope *connected real points*): let
  `f ∈ 𝒞(⁰G)` be such that, for every irreducible tempered `τ` of `G` with
  `A_G`-character `χ⁻¹` and every regular character `Θ_τ` of `τ`, `f Θ_τ` is
  `μ`-integrable on `⁰G` and `∫_{⁰G} f Θ_τ dμ = 0`. Then the orbital integral
  `orbitalIntegralOn` (D13.3) of `f` vanishes at every regular `γ ∈ ⁰G`, for every
  `OrbitalMeasureData μ γ`. *Route.* Downward induction on the split rank `k`. Suppose
  the orbital integrals of `f` vanish at the regular points of all Cartan subgroups of
  split rank greater than `k`, and let `H` have split rank `k`. By S14.4, `F_f^H`
  extends to `H̃`. By S14.7, its Fourier coefficients are combinations of the vanishing
  pairings. By S14.8, `F_f^H = 0`. As `|ε_R Δ| = |D|^{1/2} ≠ 0` at regular points, the
  integrals over `⁰G/H` vanish there. By S14.1 (c), `H_γ` has finite index in
  `Z_{⁰G}(γ)`, so every `OrbitalMeasureData μ γ` gives a positive multiple of the
  integral over `⁰G/H_γ`. When `k` is the largest split rank, the hypothesis of S14.4
  is empty. Inputs: D13.1, D13.1′, D13.3, D14.0–D14.2, S14.1–S14.8. Source: Shelstad
  1979, Lemma 5.3, pp. 40–41 (the stable form, for `f ∈ 𝒞(G)`); Bouaziz 1994, p. 582 (the
  non-stable analogue, as the input of Corollary 3.3.2 (c)); Arthur 1978, Corollary (a)
  of Theorem 2, p. 388 (the statement); Varadarajan 1977, Part II, and Arthur 1984,
  Theorem 1.1.1 (**missing**). Consumer: S13.4.
- B14.1. The bridge to `HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement` (§5.11)
  is off the proof route. The regular case of Kottwitz 1992, Lemma 3.1, uses the ordinary
  orbital formula of §5.8 directly.

Order of work: WP1 → WP2 → WP3 → WP4 → WP5 → WP6 → WP7 → WP8 → WP9 → WP10 → WP11 →
WP12 → WP13 (D13.1–S13.3) → WP14 → S13.4 and the rest of WP13,
and inside each package the order of the list; each item's inputs precede it.
Every statement after WP3 is stated for all `R` in its scope, and its instances are
corollaries through S3.2.

## 5. Consumers

Notation of the Harris modules: `D`, `C` Harris data, `σ = D.rationalInvolution`,
`G = σ.Points ℝ`, `G₁ = normOne σ = ⁰G`, `K_∞ = D.archimedeanCentralizer C`,
`R = harrisSimilitude D C` (D3.3). Two facts are used by every bridge below except
B12.9 (§5.13), which uses only an analogue of the second, for `U(n-1,1)` (§5.13 (c)).

- *Cohomology on `⁰G`.* The Library's
  `Langlands.Shimura.KottwitzReal.relativeCohomology D C ρ P i` is relative cohomology
  for `D.archimedeanPair C`, whose `K_∞` contains `A_G(ℝ)⁰` and whose `𝔨_∞` contains
  `𝔞_G`. For `P` with central character `χ⁻¹` and `ξ` with central character `χ`, the
  group `A_G(ℝ)⁰` acts trivially on `P ⊗ ξ`, so this cohomology is the general
  `(⁰𝔤_ℂ, K_∞ ∩ K)`-cohomology of `P|_{⁰G} ⊗ ξ|_{⁰G}` (the cohomology of `(𝔤, K_∞ ∩ K)`
  itself would carry an extra factor `Λ(𝔞_G^*)` and have Euler characteristic zero,
  which is why Clozel–Delorme 1985, p. 387, pass to functions compactly supported
  modulo the centre). This identification is S1.9′.
- *Realizations.* The general theorems produce Hilbert representations of `⁰G` or `G`
  up to equivalence; a `RealRepresentation D C` is such a representation together with
  its Lie data. S1.9 includes the statement that every irreducible admissible Hilbert
  representation of `R` (in any universe, after transport along an isometry of
  separable Hilbert spaces) underlies a `RealRepresentation D C`, the Lie action being
  the differential on `K_∞`-finite vectors, which are smooth by S2.3.

### 5.1 `HarrisEulerPoincareFunctionStatement`

Module `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`, namespace
`Langlands.Shimura.KottwitzReal`. For irreducible `ξ` with central character `χ` and a
Haar measure `μ` on `G₁`, it asks for `f : TestFunction σ χ` with
`IsCentrallyCovariant D f` and `P.HasTrace μ f.toFun (eulerPoincare D C ρ P)` for every
`RealRepresentation D C` with central character `χ⁻¹`.

- *General results consumed.* S10.5 for `R` itself (connected real points, S3.2), with
  the open subgroup `K' = K_∞ ∩ K` of `K`, of index at most two. S10.5 is made for every
  closed `K'` with `K⁰ ⊆ K' ⊆ K`, and its route treats `K'` directly: by Borel–Wallach
  2000, I.5.1 (4), `ep(⁰𝔤, K'; π ⊗ ξ)` is the Euler characteristic of the
  `K'/K⁰`-invariants, computed from the standard complex `Hom_{K'}(Λ^q, π ⊗ ξ)`. It
  depends on the `K'`-types of `π` and is not determined by `ep(⁰𝔤, 𝔨; π ⊗ ξ)` (S10.5
  (1)). Additivity, discreteness and admissibility are proved for it as in
  Clozel–Delorme 1990, p. 214 (S10.5 (2)–(5)). It produces `f ∈ C_c^∞(G, χ|_{A_G})`
  directly through S1.5′. The trace realization in S10.3′ is applied to the fine family of
  D7.2, and the identity passes to every admissible `π` of finite length through S6.2′,
  S8.1 and S8.5 (S10.5 (6)–(7)). Also used: S5.3′ for the existence of the traces on all
  irreducible admissible Hilbert representations (the subquotient theorem S5.3 and the
  `K`-type bound `n_τ ≤ dim τ`, then S2.5; Knapp 1986, remark after Theorem 10.2,
  p. 334), and S10.1.
- *Bridge B12.1.* `harrisEulerPoincareFunction_of_general`: the general statements
  imply `HarrisEulerPoincareFunctionStatement D C ρ`. Its proof uses S1.9
  (`HasCentralCharacter`, `TestFunction`, `HasTrace` on `normOne σ`, realizations), S1.9′
  (`eulerPoincare D C ρ P` is `ep(⁰𝔤, K_∞ ∩ K; P ⊗ ξ)`) and the Library's
  `exists_centrallyCovariant_average` to obtain `IsCentrallyCovariant D f`; averaging
  over the compact group `Z(G) ∩ ⁰G` against the central character does not change the
  traces on representations with central character `χ⁻¹`.
- *Existing route beside B12.1.* At Library commit `48659691…`, the theorem
  `Langlands.Shimura.KottwitzReal.harrisEulerPoincareFunctionReduction :
  HarrisEulerPoincareFunctionReductionStatement D C ρ` (module
  `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionReduction`) derives
  `HarrisEulerPoincareFunctionStatement D C ρ` from four inputs. It forms the
  Euler–Poincaré combination of the pseudo-coefficients of the packet and averages it
  over the centre. The inputs are `HarrisDiscreteSeriesPacketStatement` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`: the discrete series with central
  character `χ⁻¹` and the dual infinitesimal character form a non-empty finite set),
  `HarrisDiscreteSeriesPseudoCoefficientStatement` (module
  `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`), `HarrisTemperedCohomologyVanishingStatement`
  (§5.4), and `HarrisEulerPoincareTemperedExtensionStatement` (module
  `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs`). The fourth input is an
  equality for each trace that exists: if a left `K_∞`-finite test function `f` has
  trace `eulerPoincare D C ρ P` on every tempered `P` with central character `χ⁻¹`, then
  for every `P` with central character `χ⁻¹` and every `c` with `P.HasTrace μ f.toFun c`,
  `c = eulerPoincare D C ρ P`. It does not assert that the traces exist. The general
  results meet the inputs as follows. The pseudo-coefficients are the Harris instance of
  S10.4 (see the overlap there), and the vanishing is B12.4. The packet comes from the
  Library's theorem `Langlands.Shimura.KottwitzReal.harrisDiscreteSeriesPacketReduction`
  (module `Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction`), which derives
  `HarrisDiscreteSeriesPacketStatement` from `HarrisDiscreteSeriesExistenceStatement`
  (some `RealRepresentation` with `IsPacketMember`: discrete series, central character
  `χ⁻¹` on the whole centre, and the infinitesimal character of the contragredient
  coefficient) and `HarrisDiscreteSeriesFinitenessStatement` (finitely many
  representations represent every packet member up to `RealRepresentation.IsEquivalent`).
  Existence is S10.6 for the similitude group, whose `⁰G = normOne σ` has a compact
  Cartan subgroup, through S1.9. Finiteness is S2.4′ at the infinitesimal character of
  `ξ^∨`, for `(𝔤, K)`-modules with `K` the full maximal compact subgroup of the
  norm-one group `normOne σ = ⁰G` (§1.4). It leaves finitely many Harish-Chandra
  modules. Two packet members with isomorphic `(𝔤, K)`-modules are unitary on
  `normOne σ` (`IsDiscreteSeries`), so they are unitarily equivalent there (Wallach
  1988, Theorem 3.4.11, pp. 85–86, for `normOne σ` and its maximal compact subgroup
  `K`), and equivalent on `G` by the Library's `isEquivalent_iff_on_normOne`, which
  applies because both have the central character `χ⁻¹`.
  *Overlap: a second route to finiteness.* The Library already proves
  `HarrisDiscreteSeriesFinitenessStatement` in
  `Langlands.Shimura.KottwitzReal.harrisDiscreteSeriesFinitenessReduction` (module
  `Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction`), from three inputs
  for the pair `(𝔤, K_∞)`. `HarrisGKFinitenessStatement`: for each character `κ` of the
  centre of `U(𝔤)`, finitely many irreducible admissible `(𝔤, K_∞)`-modules represent
  all those on which the centre acts by `κ` (cited to Wallach 1988, Theorem 5.5.6).
  `HarrisGKSubmoduleStatement`: the `K_∞`-finite vectors of a `RealRepresentation`
  unitary on `normOne σ` with a central character contain an irreducible admissible
  `(𝔤, K_∞)`-submodule. `HarrisGKDeterminationStatement`: two such representations
  `P`, `Q` with the same central character whose `K_∞`-finite vectors contain the same
  irreducible `(𝔤, K_∞)`-module are equivalent, or `P` is equivalent to the twist
  `g ↦ multiplierSign g · Q(g)` of `Q` by the sign of the multiplier `ν` (cited to
  Wallach 1988, Theorem 3.4.11, with Clifford theory for the subgroup `ν > 0`).
  The two routes use different compact groups, which act on the same finite vectors.
  By §1.4, `ν > 0` on `K_∞`, `K_∞ = A_G(ℝ)⁰ · (K_∞ ∩ K)`, and `K_∞ ∩ K` has index at
  most two in `K`, the other coset consisting of elements of multiplier `-1`. For a
  representation with a character of `A_G(ℝ)⁰`, its `K_∞`-finite and its `K`-finite
  vectors are the same space (S1.9). The `K`-action on it also records how the
  elements of `K` of multiplier `-1` act, and the `K_∞`-action does not. The twist by
  `multiplierSign` is trivial on `K_∞` and on the identity component of `G`, so it
  changes neither the `K_∞`-action nor the Lie action: a representation and its twist
  have the same `(𝔤, K_∞)`-module. When `K` has elements of multiplier `-1`, their
  `(𝔤, K)`-modules differ by the sign character of `K / (K_∞ ∩ K)`. By S1.9 this happens
  only outside Harris's rank alternative, for `n = 2` with a single real place. Under
  the alternative every multiplier is positive (`harrisRealGroup_multiplier_positive`),
  so `multiplierSign` is identically `1` and the twist is vacuous. There
  `K = K_∞ ∩ ker ν` is the Library's `archimedeanCompact`
  (`archimedeanCompact_isMaximalCompact`), and both routes use the same compact action
  of `K_∞ ∩ K = K`. A determination statement for `(𝔤, K_∞)`-modules that covers the
  exceptional case must allow the twist. The Library's reduction then
  uses `isEquivalent_of_twist_of_twist` (two representations that are twists of the same
  third are equivalent), so each `(𝔤, K_∞)`-module accounts for at most two classes and
  finiteness survives. The direct route compares `(𝔤, K)`-modules for the full `K`,
  where Theorem 3.4.11 applies on `normOne σ` without a twist. The three inputs are not
  proved here. The first would follow from S2.4′ for `(𝔤, K)` by Clifford theory for
  the subgroup `K_∞ ∩ K` of index at most two, with `A_G(ℝ)⁰` acting through `κ`. The
  route through S2.4′ is the one this design proposes, and the Library's reduction is
  an alternative for its consumer.
  The fourth input is not proved separately here: the same module derives it from
  `HarrisEulerPoincareFunctionStatement` and `HarrisTemperedTraceDeterminationStatement`
  (`harrisEulerPoincareTemperedExtension_of_function`), that is, from B12.1 and §5.2.
  So the reduction is a second route to the same consumer, which the general results
  reach only through B12.1. B12.1 remains the direct construction.

### 5.2 `HarrisTemperedTraceDeterminationStatement` and its premise

The Library's `HarrisTemperedTraceDeterminationStatement` (same module) is reduced, by
the theorem `harrisTemperedTraceDeterminationReduction` of module
`Langlands.Shimura.PEL.HarrisTemperedTraceDeterminationReduction`, to the premise
`Langlands.Shimura.KottwitzReal.HarrisAnalyticTraceExpansionStatement` of module
`Langlands.Shimura.PEL.HarrisAnalyticTraceExpansionStatement`. Neither module is part of
commit `de9267f4…`. Both were checked at commit `704645c8…` (the definition of the
premise at lines 48–63 of the second module, the reduction theorem at lines 60–73 of the
first), and the premise is used here exactly as stated there.
Its quantifiers are: for every character `χ` of the full centre `Z(G)`, every Haar
measure `μ` on `G₁` and every `P` with central character `χ⁻¹`, there are `m`,
`k : Fin m → ℕ`, `a : Fin m → ℤ`, bare functions
`t j : TestFunction σ χ → (Fin (k j) → ℂ) → ℂ` and points `ν j`, all chosen from `P`
before any test function, with (1) for every centrally covariant `f`, every trace `c` of
`f` on `P` equal to `∑ a j * t j f (ν j)`; (2) for every centrally covariant `f`, each
`t j f` entire; (3) for each `j` and real `y`, finitely many tempered `Q i` with central
character `χ⁻¹`, chosen before `f`, such that for every centrally covariant `f` the
`Q i` have traces `b i` at `f` with `t j f (i y) = ∑ b i`. A `TestFunction σ χ` is smooth,
compactly supported on `normOne σ` and covariant under the positive scalars; it need not
be `K`-finite.

- *General results consumed*, for `R = harrisSimilitude D C`, which has connected real
  points (S3.2).
  - S8.2: the basic representations `π_j = π_{δ_j, ν_j}` and the integers `a_j`, chosen
    from `P` alone, each `π_j` with central character `χ⁻¹` on all of `Z(G)` (the
    expansion is restricted to the block of `χ⁻¹` through S2.4 and S8.4), and
    `tr P(f) = ∑ a_j tr π_j(f)` for *every* `f ∈ C_c^∞(G, χ|_{A_G})`, by additivity of
    traces on the Grothendieck group (S8.5). Clause (1) holds for all test functions,
    centrally covariant or not.
  - S9.1: entire dependence of `ν' ↦ tr π_{δ_j, ν_j^G + ν'}(f)` on
    `ν' ∈ (𝔞_j^* ∩ 𝔞_G^⊥)_ℂ` for every smooth `f ∈ C_c^∞(G, χ|_{A_G})`, by the
    compact-picture argument of S9.1: the action of Knapp 1986, (7.3a), p. 169, with
    the factor `σ(μ(g⁻¹k))⁻¹`, and the factorization `π_ν(f) = T_z π_ν(zf)` through a
    fixed `z ∈ Z(𝔨_ℂ)` (proof of Theorem 10.2, (10.1)–(10.2), Lemmas 10.3–10.4,
    pp. 334–335), with no `K`-finiteness and no character of `M`. S9.1 applies to
    `σ = δ_j` because D7.2 makes `δ_j` irreducible and unitary on `M` in its given
    norm. The traces themselves exist by S5.2 with S2.5.
    Here `ν_j = ν_j^G + ν_j^⊥` with `ν_j^G ∈ 𝔞_{G,ℂ}^*` fixed by `χ` and
    `ν_j^⊥ ∈ (𝔞_j^* ∩ 𝔞_G^⊥)_ℂ`; varying `ν'` does not change the central character:
    by S8.4 it is `z ↦ ω_{δ_j}(m(z)) exp(ν(log a(z)))` with `a(z) ∈ A_G(ℝ)⁰`, and `ν'`
    vanishes on `𝔞_G`. Clause (2).
  - S8.3: for real `y`, `π_{δ_j, ν_j^G + iy}` is the twist of a unitary basic
    representation by a positive character of `G` trivial on `⁰G` (characters of
    `A_G` extend to `G = ⁰G × A_G`, S1.4), hence unitary on `⁰G` and a finite orthogonal
    direct sum of irreducible representations tempered in the sense of D7.1 (on `⁰G`, as
    the Library's `RealRepresentation.IsTempered`), each with central character `χ⁻¹`;
    the summands depend only on `(j, y)`, and for every `f` the trace is the sum of the
    traces of the summands. Clause (3), with the order of quantifiers of the premise.
  - S5.3′ (the trace of `P` exists, `P` being irreducible admissible), S5.2 with S2.5
    (the traces of the `π_{δ_j, ν}` exist, for every complex parameter), S2.6
    (uniqueness, so that every trace `c` in (1) is `tr P(f)`), S1.9 (realizations).
- *Bridge B12.2.* `harrisAnalyticTraceExpansion_of_general`: the general statements
  imply `HarrisAnalyticTraceExpansionStatement D C`. The witnesses are: `m` and `a j`
  from S8.2; `k j = dim (𝔞_j^* ∩ 𝔞_G^⊥)` and a real basis of it; `ν j` the coordinates
  of `ν_j^⊥`; `t j f ν' = operatorTrace (π_{δ_j, ν_j^G + ν'}(f))`, a bare function of `f`
  and `ν'`; and for clause (3) the summands of S8.3 for `(j, y)`, realized as
  `RealRepresentation D C` in the universes of `P` by S1.9. The bridge proves the premise
  as stated, with its quantifier order (`m, k, a, t, ν` before `f`; `Q` before `f`), and
  nothing stronger is required of the general statements: the infinitesimal
  characters of S8.1 are not carried into it, and no basis property of the family of
  basic representations is used.

### 5.3 `HarrisPacketCohomologyStatement`

Same module. For a packet member (`IsPacketMember`: discrete series on `G₁`, central
character `χ⁻¹`, infinitesimal character of `ξ^∨`), `relativeCohomology` has dimension
`componentCount σ` in degree `n - 1` and vanishes in other degrees.

- *General results consumed.* S6.1 (discrete series of `⁰G` and their infinitesimal
  characters), S10.2 (i) and (iii) (concentration in degree `q₀ = n - 1` for the
  compact-centre pair of `⁰G`, and the component invariants for
  `K_∞ ∩ K ⊆ K`), S10.1, S1.5; the number `componentCount σ` comes from Kottwitz's
  calculation (S10.2′), not from S10.2 (iv).
- *Bridge B12.3.* `harrisPacketCohomology_of_general`, through S1.9′ (cohomology on
  `⁰G`; `q(⁰G) = n - 1`, the complex dimension of the Harris domain) and S10.2′ (the
  count `componentCount σ`).

### 5.4 `HarrisTemperedCohomologyVanishingStatement`

Same module. For tempered `P` with central character `χ⁻¹` that is not a packet member,
`relativeCohomology` vanishes in every degree.

- *General results consumed.* The central characters match by the consumer's own
  hypotheses (`P` has central character `χ⁻¹` and `ξ` has central character `χ`), so
  S10.1 is used only for a mismatch of infinitesimal characters, with
  `K' = K_∞ ∩ K` on the slice. S10.3 for `R` itself with `K' = K_∞ ∩ K`, the pair of the consumer
  (S1.9′), and the irreducible finite-dimensional `ξ` of the Harris data. If the
  cohomology of `(⁰𝔤_ℂ, K_∞ ∩ K)` is non-zero, then some irreducible summand `π_j` of the
  restriction of `P|_{⁰G}` to `L = (⁰G)⁰` is a fundamental principal series of `L`.
  `L` has a compact Cartan subgroup, so its fundamental parabolic is `L` itself,
  `l₀(L) = 0`, and `π_j` is a discrete series of `L`. The summands are conjugate under
  `K` (Borel–Wallach 2000, II.5.5), so all are discrete series, and `P|_{⁰G}` is a
  discrete series of `⁰G`, its coefficients being those of the `π_j` on the cosets of
  `L`. S6.1 and S1.5 are also used. The component step is S10.3 (3), for `K_∞ ∩ K`
  itself; vanishing for the pair with `K` would not suffice.
- *Bridge B12.4.* `harrisTemperedCohomologyVanishing_of_general` applies S10.3 with
  `K' = K_∞ ∩ K` and `ξ` finite-dimensional. The central characters match by
  hypothesis, and the three cases (wrong infinitesimal character, by S10.1; right
  infinitesimal character but not discrete series, by S10.3 as above; discrete series
  with the right infinitesimal character, hence a packet member) give the Library's
  statement, through S1.9 and S1.9′.

### 5.5 `Langlands.Shimura.ClozelRealPlace.NoncompactPlacePair`

Module `Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs`. For a regular weight
`κ` and the irreducible `(ξK, ξ)` of `U(n-1,1)` of highest weight `κ`, and Haar measures
`μG` on `GL_n(ℂ)`, `μU` on `U(n-1,1)`, it asks for smooth compactly supported `φ`,
`f`, bi-finite under `U(n)`, resp. `harrisUnitaryK n Unit ()`, with: (i)
`HasTwistedTracesOfWeight` for `φ`; (ii) `tr P(f) = c · EP(P ⊗ ξ)` with one `c ≠ 0` for
every `NoncompactRepresentation n`; (iii) `IsAssociated`; (iv)
`HasEllipticTwistedOrbitalIntegrals`.

The four conditions constrain *one* pair `(φ, f)`, for the given Haar measures: (i)
quantifies over every unitary irreducible `Π` of `GL_n(ℂ)`, tempered or not, and over
every nonzero intertwiner `A` of `Π` with `Π ∘ θ`; (ii) over every unitary irreducible
`P` of `U(n-1,1)`; (iii) is the Library's `IsAssociated` (Clozel 1991, (4.15)): absolute
convergence of the orbital and twisted orbital integrals at regular points, the matching
`SO_γ(f) = SO_{δθ}(φ)` at norms and `SO_γ(f) = 0` off the norms, and the vanishing of the
twisted orbital integrals of `φ` whose norm does not come from `U`, all for orbit
measures with one common trace-form density `c`; (iv) is the vanishing at non-elliptic
norms and the stable invariance at elliptic norms used in Clozel 1991, Lemma 4.5,
pp. 124–125. Existence of some associated pair and existence of some Euler–Poincaré
function separately would not give these simultaneous conclusions; the bridge uses the
specific witnesses of S11.7, multiples of an Euler–Poincaré function of `U(n-1,1)` and
of a Lefschetz function of `GL_n(ℂ)`, whose orbital integrals are explicit (S10.5′,
S11.1; Clozel–Labesse 1999, §A.1).

- *Witnesses*, for the given `μG`, `μU`: `f = ((-1)^{n-1} / n) f^EP`, with `f^EP` an
  Euler–Poincaré function of S10.5′ for `U(n-1,1)`, `μU` and `ξ_U`
  (`N = binom(n, n-1) = n`, `pq = n-1`), and `φ = ε (-1)^{n-1} 2^{-n} φ^EP`, with `φ^EP`
  a Lefschetz function of S11.1 for `μG` and an extension `θ_ξ` of `ξ` (dual to the
  representation of highest weight `wt`), and `ε = ±1` the sign of S11.7 (0) for
  `θ_ξ`; this is the pair of S11.7 for `(p, q) = (n-1, 1)`, `θ = θ_{n-1,1}`
  (`noncompactInvolution n`). The scalars are explicit; no intertwiner is normalized by
  a transfer. No further rescaling is needed: the matchings of `IsAssociated` hold for
  every `μG`, `μU` and every common density `c` (S11.7 (b)). Both are bi-finite with
  compact support: `φ` lies in `C_c^∞(GL_n(ℂ), U(n))` (S11.1), `f^EP` in
  `C_c^∞(U(n-1,1), K)` (S10.5′: `U(n-1,1)` is the connected group of real points of a connected reductive
  group, with compact centre `U(1)`;
  `K = harrisUnitaryK n Unit ()`).
- *General results consumed.* (i) For `Π` and `A ≠ 0`: by S11.3, `Π ∘ θ ≅ Π` and
  `A = a I_Π` with `a ≠ 0`, so by S11.1 (i), valid for all admissible `Π`,
  `tr(Π(φ) A) = ε (-1)^{n-1} 2^{-n} a · ep(θ, Π ⊗ ξ; I_Π, θ_ξ)` (traces exist by S2.5,
  `A` bounded). If `Π` does not have the infinitesimal character of weight `wt`, this
  is `0` by S11.4 (second case, the vanishing for every unitary irreducible `Π`; Wigner's
  lemma, S10.1); if it does, `Π ≅ π_κ` by S11.2 (2), `θ`-stable by S11.2 (3), and
  `ep(θ, π_κ ⊗ ξ; I_Π, θ_ξ) = ±2^n` (S11.4), so the trace is `±a ≠ 0`. Non-tempered
  unitary `Π` need no separate argument: S11.1 (i) holds for all admissible `Π`, and
  S11.4 covers every unitary irreducible `Π`. The temperedness of `π_κ` is not used.
  S11.5 is not needed: it says that `φ` is the twisted pseudo-coefficient
  `φ_{I₀}` for the intertwiner `I₀ = ±I_{π_κ}` with
  `ep(θ, π_κ ⊗ ξ; I₀, θ_ξ) = ε (-1)^{n-1} 2^n`. (ii) S11.7 (a), which is S10.5′ (i)
  multiplied by `(-1)^{pq} / N`:
  `tr P(f) = ((-1)^{pq} / N) ep(𝔲, K; P ⊗ ξ_U)` for every admissible `P` of finite
  length, in particular every unitary irreducible `P`, so `c = (-1)^{n-1}/n` for every
  `μU`. (iii) S11.7 (b), (d), (e), with the measures matched as in S11.7. (iv) S11.7
  (c): (c1) is the vanishing at non-elliptic norms, and (c2) gives one value
  `2^{-n} SO_γ(f)` at all stably `θ`-conjugate `δ`, `δ'` for each common density `c`,
  which is `HasEllipticTwistedOrbitalIntegrals`. S10.1, S10.5′, S11.1–S11.4 and S11.7
  are used for `(p, q) = (n-1, 1)`; S11.6 and S11.6′ are not used.
- *Bridge B12.5.* `noncompactPlacePair_of_general`, through
  `Bridge.clozelNoncompactRepresentation`, `Bridge.clozelComplexGroupRepresentation`
  (§1.5), the identification of `ClozelRealPlace.HasTrace action μ f A t` with the
  twisted trace of D11.1, of `HasInfinitesimalCharacterOfWeight` with the infinitesimal
  character of S2.4, of `NoncompactRepresentation.eulerPoincare` with
  `ep(𝔲, K; P ⊗ ξ_U)` of D10.1 (`ξ_U = (ξK, ξ)` of the consumer), of `IsTestFunction`,
  `IsBiFinite` with smooth compactly supported bi-`K`-finite functions, and of the
  Library's `OrbitMeasures` with corresponding measures (S11.7). The Lean statements
  S11.1–S11.4 and S11.7 are formulated on the Library's `RealReductiveGroup` structures
  and Harish-Chandra modules. The bridge supplies the following identifications, which
  are not stated as separate items:
  (B1) a structure `R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)` with
  `toUnits = id` and `dagger = compactInvolution n` (so `K = U(n)`), and the complexified
  differential `dθ` of `θ`;
  (B2) a coefficient system `(F, ξF, θ_F)` for `κ`, for example
  `F = ξ_κ ⊗ (ξ_κ ∘ θ)` on `W ⊗ W` with `θ_F` the flip (S11.7 (0)), from the holomorphic
  representation `ξ_κ` of `GL_n(ℂ)` with differential `ξ`, its Harish-Chandra module
  (`HarishChandraModuleExistsStatement`) and the restriction of `θ_F`;
  (B3) a `ComplexGroupRepresentation n` as a `HilbertRepresentation`. It is admissible
  (`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`, then `IsAdmissibleLC`) and
  has a Harish-Chandra module (`HarishChandraModuleExistsStatement`), which is irreducible
  (Wallach 1988, 3.4.11, pp. 85–86) and hence of finite length. Intertwiners with the
  twist by `θ` restrict to it because `θ(U(n)) = U(n)`;
  (B4) for `U(n-1,1)` (`unitaryGroup n (n-1)`), the hypotheses of S10.5′ (connected real
  points, `⁰G = G`), `ξK` as a `HilbertRepresentation`, the translation of its orbit
  measures and of elliptic regular elements to `OrbitMeasures` and
  `IsRegular ∧ IsElliptic`, of its smooth compactly supported bi-`K`-finite functions to
  `IsTestFunction` and `IsBiFinite (harrisUnitaryK n Unit ())`, and of its traces and
  `ep(𝔲, K; P ⊗ ξK)` to `HasTrace P.action μU _ 1 _` and `P.eulerPoincare ξK ξ`;
  (B5) `IsHarrisUnitaryDifferential ξK ξ` as `IsUnitaryDifferential (noncompactInvolution n)
  ξK ξ`, and `σ(X) = J X* J` with `J = signatureMatrix n (n-1)` for
  `noncompactInvolution n` and `J = 1` for `compactInvolution n`;
  (B6) linearity of `HasTrace` in the function and in the operator:
  `HasTrace action μ φ B t` gives `HasTrace action μ (a φ) (b B) (a b t)`.
  The module of S11.7 derives `NoncompactPlacePair` and `CompactPlacePair` clause by clause
  from S11.1–S11.4, S10.5′, S11.7 and (B1)–(B6).

### 5.6 `Langlands.Shimura.ClozelRealPlace.CompactPlacePair`

Same module, at a definite place: `f(u) = tr ξK(u) / μU(U(n))` is prescribed, and `φ`
must satisfy (i) and (iii) of 5.5 with this `f`.

- *The prescribed character fixes the scale.* By Schur orthogonality for the compact
  group `U(n)` (Knapp 1986, §I.5, pp. 14–23; the Library's
  `Langlands.Renard.CompactRepresentation.schurOrthogonality` is for totally disconnected
  groups and does not apply), `tr ρ'(f) = (1/μU(U(n))) ∫ tr ξK(u) tr ρ'(u) dμU(u)` is
  `1` for `ρ' ≅ ξK^∨` and `0` for every other irreducible `ρ'`. So the prescribed `f` is
  the trace-`1` pseudo-coefficient for `μU` of `ξK^∨`, the single member of `Π_ℝ`
  (`H⁰(𝔲, K; ρ ⊗ ξK) = Hom_{U(n)}(ℂ, ρ ⊗ ξK) ≠ 0` exactly for `ρ ≅ ξK^∨`; `ξ_U = ξK`,
  `N = 1`). The traces alone would not identify it with a given pseudo-coefficient (they
  do not determine the function, S11.7). S11.7 instead chooses exactly
  `f = tr ξ_U / μU(U(n))` for `U = U(n)` (there `N = 1` and `pq = 0`, so `f` is the
  Euler–Poincaré function itself), so its association (b) applies to the prescribed `f`
  itself, with the witness below.
- *Witness.* `φ = ε 2^{-n} φ^EP` for `μG`, with `φ^EP` a Lefschetz function of S11.1 for
  `μG` and an extension `θ_ξ`, and `ε = ±1` the sign of S11.7 (0) for `θ_ξ`; with no
  further constant. Any other multiple of `φ^EP` violates `IsAssociated` with the
  prescribed `f` (for `n = 1` this is the check after S11.7: `φ = φ^EP / 2`).
- *General results consumed*, for `(p, q) = (n, 0)`. (i) as in 5.5 for
  `compactInvolution n` (S11.1 (i), S11.2–S11.4, S10.1): the twisted traces are
  `ε 2^{-n} a · ep(θ, Π ⊗ ξ; I_Π, θ_ξ)` for `A = a I_Π`, non-zero exactly at `π_κ`.
  (iii) S11.7 (b), (d), (e) for `U = U(n)`. Source: S11.7, whose route uses the explicit
  orbital integrals of S11.1 (ii), (iii) and of the character `tr ξ_U`; Clozel 1991,
  Lemma 3.10, p. 118, with `N = 1`, is the association in Clozel's route, which is not
  used.
- *Bridge B12.6.* `compactPlacePair_of_general`, as in 5.5.

### 5.7 `HarrisCommonBasicTraceExpansionStatement`, the common basic trace expansion

Two Library statements ask for the same kind of expansion of a non-tempered `P` with
central character `χ⁻¹`. Each asks for tempered `Q i` with integers `a i`, and basic trace
families `B j` (`BasicTraceFamily`, module
`Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs`) at points `ν j` with integers
`b j`.

- `Langlands.Shimura.KottwitzReal.HarrisBiFiniteBasicTraceExpansionDataStatement` (module
  `Langlands.Shimura.PEL.HarrisBasicTraceTestRestriction`) gives
  `HarrisBasicTraceExpansionStatement` (module
  `Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs`) through
  `harrisBasicTraceExpansionData_of_biFinite` and `harrisBasicTraceExpansionReduction`
  (module `Langlands.Shimura.PEL.HarrisBasicTraceExpansionReduction`). Besides an identity
  of operator traces on centrally covariant bi-finite tests, it asks for two things. The
  `Q i` must have the scalar actions of `Z(𝔤_ℂ)` of `P`. Each family needs a polynomial
  detector: a central element, an injective coordinate of the real parameter `t` and a
  nonconstant polynomial such that, whenever the element acts on a constituent at `t` by a
  scalar, that scalar is the polynomial at the coordinate.
- `Langlands.Shimura.KottwitzReal.HarrisCompactBasicTraceExpansionStatement` (module
  `Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction`) asks, besides the
  trace identity on every left `K_∞`-finite test, for two relations of restricted
  `K_∞`-actions. First, the finite parts of the constituents of each family have the same
  sum at every real `t` as at `0` (`HarrisCompactFamilyEquivalent`). Second,
  `P − ∑ a_i Q_i − ∑ b_j B_j(0)` vanishes as a virtual `K_∞`-module, with each family
  represented by its constituents at `0` (`HarrisCompactVirtualZero`).

Both statements have the witnesses `m, Q, a, l, B, ν, b`. The trace clause of the second
implies that of the first. A bi-finite test is left-finite. A left-finite test acts on each
`Q i` by a trace-class operator (`isTraceClass_integratedTestFunction_of_isFiniteVector`).
`hasTrace_iff_integratedTestFunction` turns traces into operator traces. Otherwise neither
statement implies the other.

`Langlands.Shimura.KottwitzReal.HarrisCommonBasicTraceExpansionStatement` (module
`Langlands.Shimura.PEL.HarrisCommonBasicTraceExpansion`) is a Harris-specific
formulation that asks for all the clauses with one choice of witnesses. Its scope is that
of the two statements: a fixed central character, integration over the signed norm-one
slice `normOne σ`, and left `K_∞`-finite tests. Its clauses are:

1. each `Q i` is tempered, with central character `χ⁻¹` and the scalar actions of
   `Z(𝔤_ℂ)` of `P`;
2. a polynomial detector for each family;
3. `HarrisCompactFamilyEquivalent` for each family and each real `t`;
4. `HarrisCompactVirtualZero` for `P`, the `Q i` and the constituents of the `B j` at
   `0`, with coefficients `1`, `−a i` and `−b j`;
5. for every left `K_∞`-finite test `f` and all traces `c i` of `f` on the `Q i`, `P` has
   trace `∑ a_i c_i + ∑ b_j B_j.trace f (ν j)` at `f`.

The same module derives both statements from it:
`harrisBiFiniteBasicTraceExpansionData_of_common` and
`harrisCompactBasicTraceExpansion_of_common`. It also derives
`HarrisBasicTraceExpansionStatement` (`harrisBasicTraceExpansion_of_common`), and it shows
that the common statement implies `HarrisEulerPoincareTemperedExtensionStatement`
(`harrisEulerPoincareTemperedExtension_of_common`, through
`harrisEulerPoincareTemperedExtensionReduction`), which keeps its own hypotheses: an
irreducible coefficient with central character `χ`, and a left-finite test whose trace on
the tempered representations is the Euler–Poincaré characteristic. These five theorems
take the common statement as their premise; the module does not prove it. So
`HarrisCommonBasicTraceExpansionStatement` is the bridge target: the one bridge B12.7 serves
both consumers.

- *General results consumed*, for `R = harrisSimilitude D C`, which has connected real
  points (S3.2).
  - S8.2: the expansion of `P` in basic representations `π_j = π_{δ_j, ν_j}` with
    integers `a_j`, the witnesses of S8.1 restricted to the block of `χ⁻¹`. One choice
    gives the identity `[P] = ∑ a_j [π_j]` in `grothendieckGroup R` (S8.2 (a)), each `π_j`
    with central character `χ⁻¹` and the infinitesimal character of `P` (S8.2 (b)), and
    the trace identity `tr P(f) = ∑ a_j tr π_j(f)` for every `f` (S8.2 (c)). The
    `π_j` with `P_j = G` are discrete series or nondegenerate limits of discrete series
    of `⁰G`, hence tempered. They are the `Q i`, and clause 1 follows from the equal
    infinitesimal characters. The others come from the minimal parabolic. They are the
    points `ν j` of the families `B j`, and one free coordinate remains (§6, item 1).
  - S8.3: for real `t`, the constituents of `B j` at `t` are the summands of
    `π_{δ_j, ν_j^G + i t}`. They are tempered with central character `χ⁻¹`, and their
    traces add.
  - S9.1: `B_j.trace f` is the entire function `ν' ↦ tr π_{δ_j, ν_j^G + ν'}(f)`. Its
    value at `ν j` is the trace of `π_j`, which gives clause 5 from S8.2 (c).
  - S5.2: the compact picture of `normalizedInduction` does not depend on `ν`. With the
    decomposition of S8.3, which is `K`-equivariant, this gives clause 3.
  - S5.5: `π_{δ, ν}` has infinitesimal character `Λ_δ + ν`. So the Casimir element acts
    on the constituents at `t` by a polynomial of degree two in the free coordinate,
    which gives clause 2.
  - S8.6: clause 4 comes from the identity S8.2 (a) in `grothendieckGroup R`, not from
    the trace identity. The homomorphisms `n_τ` of S8.6 (a) give
    `n_τ(P) = ∑ a_j n_τ(π_j)` for every `K`-type `τ`. By S5.2 and S8.3, as in clause 3,
    `π_j` and the sum of the constituents of its family at `t = 0` have `K`-equivalent
    `K`-finite parts, so they have the same `n_τ`. S8.6 (c) then gives the
    `K`-equivalence of the positive and the negative terms of
    `P − ∑ a_i Q_i − ∑ b_j B_j(0)`. All terms have the central character `χ⁻¹`, so
    `A_G(ℝ)⁰` acts on both sides by the same scalars, and S1.9, which compares `K_∞` with
    `K_∞ ∩ K` for modules with a character of `A_G(ℝ)⁰`, turns this into the
    `K_∞`-equivalence of `HarrisCompactVirtualZero`.
  - S5.3′, S5.2 with S2.5, S2.6 and S1.9, as in §5.2.
- *Bridge B12.7.* `harrisCommonBasicTraceExpansion_of_general`: the general statements imply
  `HarrisCommonBasicTraceExpansionStatement D C`. The witnesses are as follows. `Q` and `a`
  are the terms of S8.2 with `P_j = G`. `B j` is the family of S8.3 and S9.1 for a
  term with a proper parabolic, `ν j` is its free coordinate and `b j` is its integer.
  All of them are realized as `RealRepresentation D C` in the universes of `P` by S1.9.

### 5.8 `HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement`

Module `Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction`, namespace
`Langlands.Shimura.KottwitzReal`. For a discrete series `P₀` with central character
`χ⁻¹`, a Haar measure `μ` on `G₁` and a centrally covariant `f : TestFunction σ χ` whose
trace is `s = (−1)^{n−1}` on `P₀` and `0` on every other tempered `P` with central
character `χ⁻¹`, it asks for a regular character `Θ` of `P₀`
(`RealRepresentation.IsRegularCharacterFunction`: continuous on the regular set,
centrally covariant, representing the trace on compact tests) such that at every regular
`γ` the orbital integral of `f` vanishes if `γ` is not elliptic and is
`s Θ(γ⁻¹) / vol(centralizer)` if it is, for the measures of `OrbitalMeasures`.

- *Reduction in the Library.* The module
  `Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientOrdinaryOrbitalReduction` proves
  `harrisRegularPseudoCoefficientOrdinaryOrbitalReduction`: the consumer follows from
  `HarrisNormOneDiscreteSeriesCoefficientStatement`, which asks for one normalized
  inverse coefficient `b` of each discrete series with its character pairings, the
  density of its orbital integrals with the compact tests in the span of the tempered
  character pairings, and its own orbital formula. The module
  `Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction` proves
  `harrisNormOneDiscreteSeriesCoefficientReduction` and
  `harrisRegularPseudoCoefficientOrdinaryOrbitalFromInputs`: that statement, and with it
  the consumer, follow from six analytic statements, the Harris specializations of
  WP13.
- *General results consumed.* S13.1 (the regular character),
  S13.2 (a), (b) (the pairings of `b` with tempered characters outside the discrete
  series; the Library's modules `Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesOrthogonality`
  and `Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCharacterPairing` prove Schur
  orthogonality and the pairings with discrete series), S13.3 (a)–(c) (the
  orbital integrals of `b`), rank-one S13.4 (density), and through them S6.7.
- *Bridge B13.1.* `harrisNormOneDiscreteSeriesCoefficient_of_general` derives the six
  statements for `R = harrisSimilitude D C`, through S1.9 and S3.2. The
  `harrisSimilitude` instance of D14.3 supplies the bound for rank-one S13.4.

### 5.9 `HarrisShelstadWeylNumeratorStatement`

Module `Langlands.Shimura.PEL.HarrisShelstadWeylDivision`. At an elliptic `γ₀` of
multiplier `c₀`, the collision product times the compact-form-signed weighted stable orbital
integral at the angular diagonal points near `γ₀` extends to a smooth function whose
derivative along the collision directions at `0` is the one of Shelstad's Lemma 2.9.3; with
`harrisShelstadEllipticLimit_of_weylNumerator` (same module) and
`harrisShelstadEllipticLimit_of_diagonal` (module
`Langlands.Shimura.PEL.HarrisShelstadCartanReduction`) this gives
`HarrisShelstadEllipticLimitStatement` (module
`Langlands.Shimura.PEL.HarrisShelstadEllipticLimit`).

- *General results consumed.* S13.5 (smooth extension of the stable orbital integral on the
  diagonal torus) and S13.7 (its value at a singular torus point), for
  `G = ∏_{τ : E →+* ℝ} U(p_τ, n − p_τ)`, with D13.4 and D13.5.
- *Bridge B13.2.* `harrisShelstadWeylNumerator_of_general`, through the identification of
  the multiplier-one part of `normOne σ` with `productUnitaryGroup` by `pointMatrices`, the
  matching of stable classes, measures and signs, and Leibniz's rule for the collision
  product.

### 5.10 `Langlands.NormalizedIntertwining.Archimedean.UnnormalizedAdjointStatement`

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointInputs`. This
consumer concerns `GL_N(ℝ)` and `GL_N(ℂ)`; the Harris notation and the two facts at the
head of this section do not apply to it. For a block shape `N = N_1 + ⋯ + N_m`,
irreducible admissible blocks `π_i` (`Langlands.NormalizedIntertwining.Archimedean.Block`:
spaces of smooth functions of moderate growth on `GL_{N_i}(F)` under right translation)
with positive definite `K`-invariant forms `h_i` on their `K`-finite functions, skew
under `𝔤𝔩_{N_i}(F)`, and a permutation `σ`, it asks for the adjoint identity of the
unnormalized intertwining integrals behind Mœglin–Waldspurger 1989, §I.1 (4), p. 607
(stated there for the normalized operators), on a cone `c < Re(s_i − s_j)`,
`(i, j) ∈ inv(σ)`: `∫_K H(g(k), (A f)(k)) dk = ∫_K H₀((A' g)(k), f(t k)) dk` for the
intertwining integrals `A` of `σ` at `s` and `A'` of `σ⁻¹` at `−σs̄`, and `K`-finite `f`,
`g` such that, at every point of `K`, the values (slices) of `f`, `g`, `A f` and `A' g` lie
in the algebraic tensor products of the `K`-finite functions of the blocks
(`kFiniteLeviProduct`). Here `t = w_{σ⁻¹} w_σ` is the product of the Weyl representatives (`weylRepresentative`)
of `σ⁻¹` for the shape `σB` and of `σ` for `B`. Forms are conjugate-linear in the first argument.

- *Why the general results are needed.* The forms `h_i` are given only on `K`-finite
  functions, and `H`, `H₀` only on products of them. `(A f)(k)` is the pointwise integral
  over `N_σ` of the values of `f` at `w_σ⁻¹ n(x) k`, which are Levi translates of
  `K`-finite vectors and need not be `K`-finite (they are when the blocks are
  finite-dimensional, for instance characters). The left
  side pairs `g(k)` with integrals of vectors on which no `h_i` is defined, so a proof
  needs the matrix coefficients of the blocks at arbitrary Levi elements, with the
  symmetry and the bound of a unitary representation. Over a non-archimedean field the
  blocks are smooth representations with group-invariant forms, and
  `Langlands.NormalizedIntertwining.unnormalizedAdjoint` (module
  `Langlands.Representation.NormalizedIntertwining.UnnormalizedAdjointProof`) needs no
  such input.
- *Bridge statement.* `BlockMatrixCoefficientStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficients`),
  for `F = ℝ` and `ℂ`. For a Haar measure on `K` and a finitely supported family `θ` of
  continuous functions on `K` indexed by the points of `GL_n(F)`, let
  `Λ_θ(φ) = ∑_y ∫_K θ_y(k) φ(y k) dk`, an integral over finitely many orbits `y K`. For
  every irreducible admissible block `b` of `GL_n(F)` with a form `h` as above and every
  Haar measure on `K`: (i) for every `K`-finite `u` there is `θ` with `h(u, v) = Λ_θ(v)`
  for every `K`-finite `v`; (ii) for `K`-finite `u`, `v`, any `θ_u`, `θ_v` as in (i) and
  every `x ∈ GL_n(F)`, `Λ_{θ_u}(R(x) v) = conj Λ_{θ_v}(R(x⁻¹) u)`; (iii)
  `|Λ_{θ_u}(R(x) v)| ≤ ‖u‖ ‖v‖` for the norms of `h`. (i) uses only admissibility (end
  of S2.11); (ii) and (iii) say that `Λ_{θ_u}(R(x) v)` is the coefficient
  `⟨e u, Π(x) e v⟩` of the unitary representation `Π` of S2.11, which is B12.8.
- *Reduction.* `unnormalizedAdjoint_of_blockMatrixCoefficient :
  BlockMatrixCoefficientStatement → UnnormalizedAdjointStatement` (module
  `Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAdjointReduction`,
  a proposal; Library commit `3b4c0218943e9e3d7aafc4a481826438b3ce2388` does not contain it).
  By (i), multiplied over the blocks, `H(g(k), ·)` agrees on `kFiniteLeviProduct` with an
  orbit functional on the Levi subgroup; it may be applied to `(A f)(k)` because the
  consumer assumes that this value lies in `kFiniteLeviProduct`. Exchanging it with the integral over `N_σ` needs only the integrability given
  by the consumer: the integrand involves `f` at right `K`-translates, and the right
  `K`-translates of the `K`-finite `f` span a finite-dimensional space of functions whose
  intertwining integrals converge. This writes the left side as
  `∫_K ∫_{N_σ} Ψ(w_σ⁻¹ n(x) k) dx dk`, with `Ψ(z)` the coefficient pairing of the value
  of `g` at `w_σ z` with the value of `f` at `z`, defined through Iwasawa decompositions
  and well defined by (ii). With `H₀(a, b) = conj H₀(b, a)` on `K`-finite products, (ii)
  also writes the right side as the reverse iterated integral of the same `Ψ`. `Ψ` is
  left covariant under the common Levi subgroup and invariant under the common radical of
  the two parabolic subgroups, and (iii) bounds it by the product of the two inducing
  characters, so both iterated integrals converge on a cone whose constant does not depend
  on `f` and `g`; the growth exponent of an individual `K`-finite function would. An
  archimedean exchange lemma for such functions, the counterpart of
  `Langlands.NormalizedIntertwining.integral_exchange_weylCoordinates` (module
  `Langlands.Representation.NormalizedIntertwining.WeylCovariantExchange`, for
  non-archimedean `F`, where `K` is open), equates the two iterated integrals.
- *General results consumed.* S2.10 and S2.11, through B12.8.

### 5.11 `HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement`

Module `Langlands.Shimura.PEL.HarrisTemperedOrbitalHaarScaling`, namespace
`Langlands.Shimura.KottwitzReal`. This statement is off the proof route for the regular
case of Kottwitz 1992, Lemma 3.1. The ordinary orbital formula
`HarrisRegularPseudoCoefficientOrdinaryOrbitalStatement` of §5.8 supplies the orbital
integrals directly. In the proof route to that formula, B13.1 uses S13.4 on
`φ + c b`.

### 5.12 `HarrisMultiplierOneWeylCharacterStatement`

Module `Langlands.Shimura.PEL.HarrisEllipticCharacterWeylReduction`, namespace
`Langlands.Shimura.KottwitzReal`. For an irreducible
coefficient `ρ` with central character `χ`, a packet member `P` and an irreducible
`(𝔤_ℂ, K_H)`-submodule `S` of its `K_∞`-finite vectors, the statement asks for a
regular character function `Ψ` of the action of `H` on the closure of `S`
(`IsMultiplierOneRegularCharacter`) and a Weyl element `e` with
`Ψ(g⁻¹) = harrisInverseWeylQuotient … e (d)` at every `g ∈ H` whose matrices are
diagonal with distinct entries `d`: the inverse Weyl quotient of the shifted
highest-weight monomial of `ρ`. The theorem `harrisEllipticCharacterWeylReduction` of
the same module proves `HarrisRegularEllipticCharacterSumStatement` from it.

- *General results consumed.* S13.1′ for `H`, as S13.1″.
- *Bridge B13.3.* The packet member `P` has the infinitesimal character of the dual
  coefficient, so in every block the Gelfand elements act on the summand `S` by the
  lower Verma character of `ν τ p = −lam(τ, p)`, the negative of the highest-weight
  coordinates of `ρ` (`harrisUnitaryBlockInfinitesimalCharacter`). The weight `ℓ τ` of
  S13.1″ is then `ℓ τ i = −lam(τ, n − 1 − i) + (n − 1 − i)`, the block reversal `s`
  sorting the strictly increasing `−lam(τ, p) + p`, so that the exponents of
  `harrisShiftedCoefficientMonomial` are `m τ = (n − 1) − ℓ τ ∘ s`, that is
  `m τ p = lam(τ, p) + (n − 1 − p)`. Evaluating the formula of S13.1″ at `g⁻¹` turns
  its exponents `ℓ τ ∘ e τ` into `−ℓ τ ∘ e τ`, and the identity
  `∏_{i<i′} (d_i⁻¹ − d_{i′}⁻¹) = (−1)^{n(n−1)/2} ∏_{i<i′} (d_i − d_{i′}) / ∏_i d_i^{n−1}`
  multiplies the numerator by the `W_K`-invariant `∏_i d_i^{n−1}`, giving the exponents
  `(n − 1) − ℓ τ ∘ e τ = m τ ∘ (s⁻¹ e τ)`. `harrisInverseWeylQuotient … E` substitutes
  `y ∘ E⁻¹` into the coefficient monomial, whose exponents become `m ∘ E`, and carries
  the sign `sgn(E)`. So the Weyl element of the consumer is `E τ = s⁻¹ e τ` in the
  convention of S13.1″, where the shifted parameter `λ + ((n − 1)/2)(1, …, 1)` is
  `ℓ ∘ e` (for the permutation `e′ τ = (e τ)⁻¹` moving `ℓ τ` to the chamber of `λ` it is
  `s⁻¹ (e′ τ)⁻¹`). The sign in each block is the
  reversal sign `(−1)^{n(n−1)/2}` times the chamber sign `sgn(e τ)`, which matches the
  sign `(−1)^{n(n−1)/2}` of the identity above.

### 5.13 `HarrisDiscreteSeriesPacketCountStatement`

Module `Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketCountStatement`, namespace
`Langlands.Shimura.KottwitzReal`. The Library declarations of this section were checked
at Library commit `eb821256727b58fcad0091482495ee6331796d4f`. The statement assumes
Harris's rank alternative (`3 ≤ n` or a real place other than `C.distinguished`),
irreducible `ξ` with central character `χ`, and a Haar measure `μ` on `G₁`. Let
`packet : Fin m → RealRepresentation D C` be a list of pairwise inequivalent packet
members (`IsPacketMember D C ρ μ χ`) that contains every member up to
`RealRepresentation.IsEquivalent`. Then `m = n`. This is Kottwitz's `|Π_∞⁰| = n` for
the discrete-series L-packet `Π_∞⁰` of `Π_∞` (Kottwitz 1992, printed p. 657; the packet
is indexed by the cosets of the real Weyl group in the complex Weyl group, printed
p. 659). `Π_∞` itself (S10.6) also contains members that are not discrete series, such
as `ξ^∨`.

- *Premise and reduction.* The premise is the Library's
  `HarrisOnePlaceDiscreteSeriesStatement` (module
  `Langlands.Shimura.PEL.HarrisOnePlaceDiscreteSeriesStatement`), the count for the
  single group `HarrisUnitaryGroup n Unit ()`, the unitary group of
  `signatureAdjoint n (n - 1)`. For `n > 0`, a Haar measure `μ` on it, a nonzero complex
  space `V₀` with a Lie action `ξ` of `HarrisUnitaryLieAlgebra n Unit`, a character `η`
  of the centre and an antitone `wt : Fin n → ℤ`, assume that every central element
  with matrix `t • 1`, `|t| = 1`, acts through `η` by `t ^ ∑ p, wt p`, and that the
  centre of the enveloping algebra of `𝔤𝔩_n` acts on `V₀`, through
  `harrisMatrixPlaceLie n Unit ()`, by `VermaShifted.character n (fun p => (wt p.rev : ℂ))`.
  Then `HarrisMatrixPacketClasses.{0,a,h} n Unit () μ η ξ ≃ HarrisWeylQuotient () hn`.
  The module `Langlands.Shimura.PEL.HarrisKottwitzOnePlaceReduction` proves
  `harrisOnePlacePacketCountReduction`: the premise implies the consumer. Its proof uses
  no general result. It passes from the packet classes to the norm-one classes
  (`harrisNormOnePacketComparison`) and to the matrix classes on
  `HarrisUnitaryGroup n I d` (`harrisNormOneMatrixPacketComparison`). It reduces to one
  class at each compact place (`harrisMatrixPacketDistinguishedBijection_statement`,
  with the eligible type of the dual coefficient from module
  `Langlands.Shimura.PEL.HarrisKottwitzCoefficientEligibleType`). It takes the weights
  `wt` from `harrisMatrixPacketParameters`, and it counts with `harrisWeylQuotientCard`,
  `harrisArchimedeanFactorReduction` and `harrisKottwitzComponentCount`.
- *The count for `U(n-1,1)`.* This is S6.1′ for the instance `clozelNoncompactUnitary n`
  (D3.2), whose carrier `(ClozelRealPlace.noncompactInvolution n).unitary` is by
  definition `HarrisUnitaryGroup n Unit ()`. Its compact Cartan subgroup `T` is the
  diagonal torus `U(1)^n`, with `X^*(T) = ℤ^n`, roots `e_p − e_q` and, for the positive
  system `p < q`, `ρ_p = (n-1)/2 - p` (`p = 0, …, n-1`). Here `W = S_n` and
  `W_K = S_{n-1} × S_1`, for `K = U(n-1) × U(1)`. The parameter `λ = wt + ρ` is
  regular, because its coordinates strictly decrease, and `λ − ρ = wt ∈ ℤ^n`, so it lies
  in the shifted lattice of S6.1′. The parameters with the infinitesimal character of
  `λ` form the orbit `Wλ`, which lies in `ρ + ℤ^n`, since `ρ − sρ` is a sum of roots.
  `W` acts freely on `Wλ`, so the map `W_K s ↦ W_K sλ` is a bijection from `W_K \ W`
  onto the `W_K`-orbits in `Wλ`. By S6.1′ there are therefore `n!/(n-1)! = n` discrete
  series with this infinitesimal character. `HarrisWeylQuotient () hn`, the right cosets
  of the stabilizer of the last index in the permutations, is the model of `W_K \ W`.
- *Bridge B12.9.* `harrisOnePlaceDiscreteSeries_of_general` derives the premise from
  S6.1′. S6.1′ as stated in WP7 is enough, for three reasons.
  (a) *Connectedness.* `clozelNoncompactUnitaryConnectedRealPoints` gives connected real
  points, and `connectedRealPointsInnerType` gives inner type (S1.7 (iii), S3.2). The
  centre of `U(n-1,1)` is the circle of scalars and is compact, so `𝔞_G = 0` and
  `⁰G = G`, which is connected. S6.1′ is stated for `⁰G` with its structure
  `zeroReductive` (D1.8), and the Haar measure lives on the group `⁰G` of that structure.
  The bridge identifies this group with `G`, as a topological group, and transports
  Haar measures along the identification.
  (b) *Central character.* By S6.1′ (iii) the centre acts in a discrete series of
  parameter `sλ` by `ξ_{sλ−sρ}`, where `sρ` is half the sum of the positive roots that
  make `sλ` dominant. On `t • 1 ∈ T` this is `t^k` with
  `k = ∑_p (sλ − sρ)_p = ∑_p wt(p)`, since `sλ − sρ = s · wt` and permuting the
  coordinates does not change their sum. The premise assumes that `η` is this
  character, so the central-character condition of the packet removes no class. (For this group (iii) also follows from (ii): the centre is the image
  of the central line `iℝ · 1` under the exponential.)
  (c) *Packet predicate and `IsDiscreteSeries`.* `IsHarrisMatrixPacketMember` (module
  `Langlands.Shimura.PEL.HarrisKottwitzMatrixPacket`) asks for
  `IsHarrisMatrixDiscreteSeries`: unitarity on all of `HarrisUnitaryGroup n Unit ()`,
  and square-integrability for `μ` of the coefficients of vectors finite for
  `harrisUnitaryCompact n Unit ()`. That subgroup is a maximal compact subgroup
  (`harrisUnitaryCompact_isMaximalCompact`). The maximal compact subgroup of
  `clozelNoncompactUnitary n` is `harrisUnitaryK n Unit ()`
  (`clozelNoncompactUnitary_maximalCompact`), and both are `U(n-1) × U(1)`; the bridge
  proves that they coincide. Since `⁰G = G`, the predicate is D7.1's `IsDiscreteSeries`
  on `⁰G` with the same Haar measure, without the comparison through `A_G` of S6.5.
  `HarrisMatrixRealRepresentation` also requires topological irreducibility and
  admissibility for the compact action. S6.1′ quantifies over irreducible
  representations, and an irreducible unitary representation is admissible
  (`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`, module
  `Langlands.Representation.RealReductive.UnitaryAdmissibility`). The bridge proves the
  analogue for `U(n-1,1)` of the realization fact of the introduction to §5, in any
  universe after transport along an isometry of separable Hilbert spaces: every discrete
  series of S6.1′ underlies a `HarrisMatrixRealRepresentation`, whose Lie action is the
  differential on `K`-finite vectors, which are smooth by S2.3. Bounded equivalence
  (`HarrisMatrixRealRepresentation.IsEquivalent`) is the equivalence of S6.1′ (i). The
  test `HasCommonInfinitesimalCharacter ξ R.lie` compares the scalars of
  `Z(U(𝔤_ℂ))` on `R` with those on `V₀`, and `V₀ ≠ 0` makes the scalars on `V₀`
  well defined. By S6.1′ (ii) these scalars on `R` are the infinitesimal character of
  the parameter of `R`, with the positive system that makes it dominant. Through the
  index-reversing place, `VermaShifted.character n (fun p => (wt p.rev : ℂ))` is the
  infinitesimal character of the finite-dimensional representation of highest weight
  `wt`, the character of parameter `λ = wt + ρ` (Borel–Wallach 2000, II.5.1, p. 40, as
  in S6.1′). `VermaShifted.character_action` computes the character on a vector of
  extreme weight, and `VermaShifted.character_eq_iff` (module
  `Langlands.Representation.Archimedean.LowerVermaShiftedCharacter`) shows that two
  such characters agree exactly when the shifted weights are permutations of each other.
  So the parameters of the packet members are the elements of `Wλ`.
- *Existence.* Under the rank alternative the consumer contains the existence of a
  packet member. The empty list (`m = 0`) contains every member exactly when there is no
  member, and then `m = n` fails because `n ≥ 2` (`C.rank_gt_one`). So under the rank
  alternative `HarrisDiscreteSeriesExistenceStatement` (§5.1) follows from S6.1′, through B12.9 and
  `harrisOnePlacePacketCountReduction`. The member is the tensor product of a discrete
  series of `U(n-1,1)` with the eligible type of the compact places
  (`harrisMatrixProductPacketEmbedding_statement`, module
  `Langlands.Shimura.PEL.HarrisKottwitzMatrixPacketBijection`), so no other construction
  of a packet member is needed. Outside the rank alternative existence is S10.6.

## 6. Real rank one

For `n ≥ 2` the real points of the derived group of the similitude group are
`SU(n-1,1) × SU(n)^{[E:ℚ]-1}`, of real rank one, and the split centre is one-dimensional;
the group `U(n-1,1)` of §5.5 has real rank one. The following are all the places where
the route could use it.

1. *Cuspidal parabolics and basic representations* (S8.1, S8.2, B12.2). In real rank
   one modulo the centre the parabolic subgroups are `G` and the minimal ones. A
   minimal parabolic subgroup is always cuspidal, since its `M` is compact (D6.1′).
   `G` itself, with `M = ⁰G`, is cuspidal exactly when `⁰G` has a compact Cartan
   subgroup (D6.1′; S6.1). This holds for the two unitary instances under discussion,
   `U(n−1,1)` and the Harris similitude group, but not for every group of real rank one
   modulo the centre. For example, `GL₂(ℂ)` has real rank one modulo the centre, but
   `SL₂(ℂ)` has maximal compact subgroup `SU(2)` of rank one, while its complexified
   Lie algebra `𝔰𝔩₂(ℂ) ⊕ 𝔰𝔩₂(ℂ)` has rank two. So `⁰G`, generated by `SL₂(ℂ)` and a
   compact central circle, has no compact Cartan subgroup, and `GL₂(ℂ)` has no discrete
   series (§2.6, *Specializations*; Borel–Wallach 2000, II.5.1, p. 40, and II.5.4,
   p. 41, for the passage to a compact central torus). So the basic representations are
   of at most two kinds (§2.8, *Specializations*). When `G` is cuspidal, those for
   `P = G` are the irreducible discrete series and the nondegenerate limits of discrete series of
   the compact-centre slice `⁰G`, extended to `G = ⁰G × A_G` by the prescribed split
   character; here `𝔞 = 𝔞_G`, and no free coordinate remains. For a minimal parabolic
   they are the principal series `π_{δ,ν}` with `δ` an irreducible representation of
   the compact `M` and `ν ∈ 𝔞_ℂ^*`. Here `dim 𝔞 = dim 𝔞_G + 1`: the split centre and the
   rank-one direction of the derived group. For the Harris similitude group `𝔞_G` is the
   one-dimensional multiplier direction, so `𝔞` is two-dimensional. For `U(n−1,1)` the
   centre is compact, `𝔞_G = 0`, and `𝔞` is one-dimensional. The part of `ν` on `𝔞_G`
   is fixed by the central character (§5.2), so in both cases one free coordinate
   remains. The general statement has the same proof (Vogan 1981, Proposition 6.6.7 is proved for every group of Vogan's class,
   which contains the real points of reductive groups) and is stated in general, in the
   scope *connected real points* (§1.7); the rank-one case is the specialization in
   which every `k j` of the premise is `0` or `1`. The Library's reduction already works with `Fin (k j) → ℂ`
   for arbitrary `k j` (`Langlands.Analysis.SeveralComplex.eqOn_zero_of_realSlice`), so
   nothing is gained by restricting.
2. *Holomorphy of induced traces* (S9.1). In rank one, with the central part of the
   exponent fixed, it is a one-variable statement,
   but the proof (in the compact picture, the factorization through a fixed element of
   `Z(𝔨_ℂ)` from Knapp 1986, proof of Theorem 10.2, pp. 334–335, uniformly in `ν`) is
   the same in every rank. Stated in general.
3. *Tempered representations* (S6.2, S8.3). In rank one the irreducible
   representations that are unitary on all of `G` and tempered are the discrete series
   (for `P = G`) and the summands of the unitary principal series of the minimal
   parabolic, whose `R`-groups have order at most two. The class of D7.1 asks for
   unitarity only on `⁰G` and is larger. Its predicates do not ask for irreducibility,
   and their conditions (unitarity on `⁰G`, coefficients of `K`-finite vectors on `⁰G`)
   pass to finite orthogonal sums. For example, for a discrete series `δ` of `⁰G` the
   sum `(δ ⊗ 1) ⊕ (δ ⊗ χ₊)`, with `χ₊ ≠ 1` positive and trivial on `⁰G`, restricts to
   the unitary sum `δ ⊕ δ` on `⁰G` and satisfies those conditions, while a positive
   element of `A_G` with `χ₊ ≠ 1` there acts with two different moduli. So it is
   neither a single twist of a unitary representation nor a basic representation. The twist description applies only to the *irreducible
   admissible* members of the class of D7.1. By S6.2 (b) each of them is a twist
   `π ⊗ χ₊` of one of the globally unitary representations above by a positive
   character `χ₊` of `G` trivial on `⁰G`. Each is a basic representation with exponent
   `ν` satisfying `Re ν(H) = log ‖ω(exp H)‖` for `H ∈ 𝔞_G` and `Re ν = 0` on
   `𝔞 ∩ 𝔞_G^⊥`, with orthogonality for the trace form (S6.2 (b)). Such a twist is
   unitary on `G` only when `χ₊ = 1`. Indeed, `A_G` is central and acts on `π ⊗ χ₊` by
   the character `ω`, and `|ω| = χ₊|_{A_G}` because `π` is unitary. So for `χ₊ ≠ 1`
   the twist is not a discrete series representation in the classical sense. That
   sense requires unitarity on all of `G` (Borel–Wallach 2000, 0.2.8, p. 4: unitary,
   irreducible, with coefficients square integrable modulo the centre). Nor is the
   twist a summand of a unitary principal series of `G`. It is still irreducible and
   tempered in the sense of D7.1. If `π` is a discrete series representation, the twist
   still satisfies the discrete-series predicate of D7.1. All conditions of that
   predicate concern `⁰G`: the `K`-finite vectors, the action of `⁰G` and its
   unitarity, and the square-integrable coefficients on `⁰G`. Since `K ⊆ ⁰G` and `χ₊`
   is trivial on `⁰G`, the twist leaves all of them unchanged. The same holds for the
   Harris predicate `Langlands.Shimura.KottwitzReal.RealRepresentation.IsDiscreteSeries`
   (unitarity and square-integrable coefficients on `normOne σ`), which D7.1
   generalizes. Its finite vectors are `K∞`-finite, and a twist by a character does
   not change the span of the `K∞`-translates of a vector. The rank-one
   list therefore applies to the irreducible representations of the Harris consumers
   only after the twist of S6.2 (b). The converse direction, the decomposition of a
   basic induction `π_{δ,ν}` with imaginary exponent off `𝔞_G` into finitely many
   irreducible summands of the class of D7.1, each with the scalar `A_G`-character of
   S8.4, is supplied separately by S8.3; it is the split-character variation used by
   Harris. The consumers use only
   that a unitarily induced representation from a tempered one is a finite sum of
   tempered representations with traces adding (S5.4, S8.3), never the `R`-group, and
   that holds in every rank with the same proof (Knapp 1986, §VII.11, property (2),
   p. 198; Clozel–Delorme 1990, §2.1, p. 198). Stated in general.
4. *Langlands classification* (S7.1). In rank one the non-tempered irreducible
   representations are Langlands quotients of principal series of a minimal parabolic
   with `Re ν > 0` in a half-line; the asymptotic analysis along one simple root is
   simpler than along several (Knapp 1986, §VIII.12–VIII.15). No consumer uses S7.1
   directly; it enters S8.1. Stated in general; a rank-one proof would not replace it,
   since S8.1 needs the classification of the Levi subgroups, which are compact
   modulo the centre for the similitude group but not for its general consumers.
5. *Cohomology of tempered representations* (S10.3, B12.4). Borel–Wallach 2000 treat
   real rank one separately (VI.3–VI.4, printed pp. 122–133, with `SU(n,1)`
   explicitly), but the route needs only III.5.1–5.2, which holds for every real
   reductive group and gives the vanishing for the similitude group at once because its
   fundamental parabolic is the group itself (equal rank). The general statement is no
   harder than the rank-one computation. Stated in general.
6. *Invariant Paley–Wiener theorem, Euler–Poincaré functions and pseudo-coefficients*
   (S10.3′, S10.4, S10.5, B12.1, B12.5).
   Clozel–Delorme 1985 and 1990 prove them in every rank for the groups of their
   setting (the real points of connected reductive groups, §1.7); rank one plays no
   role. The discrete series at the coefficient that the packet needs (S10.6) exist
   once `⁰G` has a compact Cartan subgroup, in any rank. Stated in general.
7. *Twisted inputs of Clozel's descent* (S10.5′, S11.0–S11.7). Clozel 1991, §3, works
   with `GL_n(ℂ)` and arbitrary real unitary groups `U(p,q)`; the rank-one group
   `U(n-1,1)` enters only as the group at the distinguished place. The statements are
   made for every signature `(p, q)`, as in the source, and specialized to the two
   signatures the consumers use, `(n-1, 1)` and `(n, 0)`, in B12.5 and B12.6; the
   arguments of Clozel 1991, §3, of Labesse 1991, of Clozel–Labesse 1999, §A.1, and of
   Badulescu–Renard 2010 used in S10.5′ and S11.0–S11.7 use no rank-one property, and
   S11.0 and the general statement of S11.1 are stated for the linear class. S10.5′ assumes
   `R.IsConnectedRealPoints`, `ConnectedSpace G` and `⁰G = G`. Its entry gives a
   counterexample for disconnected groups.
8. *Separation of regular orbital integrals* (WP14 and S13.4). The rank-one
   statements and their proofs precede the general proofs, in the order of
   D14.3. The Harris coefficient application uses the rank-one form of S13.4.

Every general statement is phrased for an arbitrary `RealReductiveGroup` in
its scope (§1.7), with the transports S1.5 and S1.5′ for a non-compact centre.
The rank-one cases in items 1–7 follow by instantiating the general results.

## 7. Feasibility

A Lean module outside the Library, compiled with the Library's Lean service against
Library commit `de9267f4…` and the pinned Mathlib, elaborates the proposed core types together with the
Library's notions with no error and no proof hole. It contains:

- `polynomialFunctions 𝔸` and the lemma that `x ↦ Φ x x` is a polynomial function for
  every bilinear form `Φ` on a finite-dimensional space (Mathlib
  `Module.finBasis`, `Module.Basis.sum_repr`, `Algebra.subset_adjoin`).
- The structure `RealReductiveGroup 𝔸 G` with the fields of §1.1, on
  `Langlands.Shimura.AlgebraInvolution` and `AlgebraInvolution.IsPositive` (the probe
  takes `𝔸` with a ring, algebra and topology structure only; no field needs the
  finite-dimensionality and module-topology parameters of §1.1);
  `cartanUnits` and `maximalCompact` as the comap of `MonoidHom.eqLocus`.
- The instance for `GL_n(ℝ)` on Mathlib's `GL (Fin n) ℝ` (the type of
  `Langlands.GeneralLinear n ℝ`): `† = AlgebraInvolution.ofStar` (transpose), with the
  positivity `Tr(L_{xᵀx}) = n · tr(xᵀx) > 0` proved from the standard basis of matrices,
  `Matrix.posSemidef_conjTranspose_mul_self` and
  `Matrix.trace_conjTranspose_mul_self_eq_zero_iff`; empty equations, `hull = ⊤`.
- The instance for `σ.Points ℝ`, for every `σ : AlgebraInvolution ℚ A` with `A` finite
  over `ℚ` and every `h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ)`:
  `𝔸 = (ℝ ⊗[ℚ] A) × ℝ` with the module topology; `† = h.twist × id`, positive by
  `LinearMap.trace_prodMap'` and the positivity certificate of `h`; equations
  `ℓ(x σ(x)) - r ℓ(1)`, polynomial by the lemma above; the embedding
  `MulEquiv.prodUnits.symm` composed with the inclusion of the similitudes, an embedding
  by `Homeomorph.prodUnits` and `Topology.IsEmbedding.subtypeVal`; the hull the image of
  `(σ.baseChange ℝ).similitudes`, characterized through
  `AlgebraInvolution.mem_similitudes_iff` and `Module.forall_dual_apply_eq_zero_iff`;
  stability under `†` from `ComplexHom.star_compatible`, `hom_I_mul_hom_neg_I` and
  `hom_neg_I_mul_hom_I`. Specialized to `σ = D.rationalInvolution` and
  `h = D.realPositiveKottwitzHom C` (with `D.finite_rat`), it gives the Harris
  similitude group as an instance.
- `HilbertRepresentation G` with `Langlands.Archimedean.IsContinuousRepresentation`,
  `HasIntegratedOperator π H μ f T` and `HasTraceOn π H μ f c` with
  `Langlands.Analysis.OperatorIdeals.IsTraceClass` and `operatorTrace`; the trivial
  representation on `ℂ` with its integrated operator `(∫_H f) · id` (Mathlib
  `integral_mul_const`), for `GL_n(ℝ)` on `⁰GL_n(ℝ) = ker(g ↦ det(g)²)`.
- The bridge to the Library's carrier: every `RealRepresentation D C` gives a
  `HilbertRepresentation (σ.Points ℝ)`; `P.HasTrace μ f c ↔ HasTraceOn P.action
  (normOne σ) μ f c` holds by `Iff.rfl`; and `P.integratedTestFunction μ f` is an
  integrated operator in the general sense, by
  `Langlands.Shimura.KottwitzReal.integrable_testFunction_action` and
  `RealRepresentation.integratedTestFunction_apply`.

The probe does not elaborate the Lie algebra, the exponential charts or Fréchet
carriers; their Library inputs (`Langlands.LinearLieGroup.lieSubmodule`,
`isExpLieAlgebra_of_isClosed`, `IsExpLieAlgebra.chartedSpace`) are stated for a normed
real algebra, which is why D1.3 begins with a normed-algebra structure inducing the
module topology. Nor does it elaborate the scope predicates of §1.7: `IsInnerType` needs
the Lie algebra and the Library's `IsExpLieAlgebra.adjoint`, and `IsConnectedRealPoints`
uses only `polynomialFunctions 𝔸`, the field `hull` and Mathlib's `connectedComponent`.

## 8. Sources

Registered sources (identifiers of the shared literature, with the SHA-256 fingerprint of each retained file) and the locations used:

- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
  Examples*, Princeton, 1986, `knapp-1986-representation-theory-semisimple-groups` (SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`)
  (scanned, PDF page = printed page + 14): §I.1, p. 3; §I.5, pp. 14–23; §II.5,
  pp. 35–39; §III.3–III.4, pp. 51–56; §V.4, p. 130, and Theorem 5.22, pp. 130–131;
  §V.5, pp. 132–133; §VII.1–VII.2, pp. 167–171
  ((7.2), p. 168; (7.3a) and the compact-picture action, p. 169; (7.5), p. 171); §VII.11, p. 198; §VIII.2, pp. 205–208 (Theorem 8.1,
  Proposition 8.4, p. 207); §VIII.3, from p. 209; §VIII.5–VIII.6, pp. 218–225; §VIII.9,
  p. 238; §VIII.14, pp. 258–266; §VIII.15, pp. 266–267; §X.1, pp. 333–336 (Theorem
  10.2, p. 334, and its proof, (10.1)–(10.2) and Lemmas 10.3–10.4, pp. 334–335;
  Proposition 10.5 and Theorem 10.6, p. 336); §X.3, pp. 347–349 ((10.20)–(10.23),
  Lemma 10.15, compared in §2.9, not used); Proposition 10.24 and Theorem 10.25,
  pp. 355–356; Theorem 10.36, p. 372; §X.9, pp. 374–379 (the Zuckerman tensoring
  functor: Proposition 10.41, and p. 378, the functors `p_λ`, `(·) ⊗ F`, `φ` and `ψ`);
  §XII.7, p. 460 (limits of discrete series, (12.59), Theorem 12.26); for D7.1‴: §VIII.5,
  pp. 218–221 (Lemma 8.17, (8.24)–(8.25), Theorem 8.18, and the Verma module on p. 221); for WP14, from the table of
  contents and the pages named: §V.6, pp. 137–141 (Proposition 5.27, the Weyl
  integration formula, as cited on p. 402); §X.3, pp. 347–353; §XI.4, pp. 401–403
  (p. 402: the functions `F_f^{G/T}`, Lemma 10.17, the jump formulas (11.36)), with
  Corollary 10.13, p. 343 (the character of `D_n^+ ⊕ D_n^−`); §XI.6, pp. 407–420; §XI.7, pp. 421–424; §XII.3, pp. 436–446; §XII.4, pp. 447–451; §XII.7,
  pp. 460–466; §XII.8, pp. 467–472; for S13.1′: Chapter IX, p. 310 (`W_K = W(B : G)`,
  before Theorem 9.20); Chapter X, p. 365 (the Weyl denominator `D_T`) and (10.57), p. 369
  (the numerator); Chapter XII, Theorem 12.7, pp. 436–437.
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988,
  `wallach-1988-real-reductive-groups-i` (SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`) (PDF page = printed page + 20): 0.5.1–0.5.3,
  pp. 10–11; 1.3.2, Lemma, p. 23; 1.3.3 (2), p. 24 (Schur orthogonality); 1.4.7–1.4.8, p. 28; 1.8.2, p. 39; introduction to Chapter 2, p. 41; 2.1.1–2.1.8, pp. 42–46;
  2.2.1–2.2.4, pp. 48–49; 2.2.6–2.2.7, pp. 50–51; 3.3.1–3.3.4, pp. 80–81 (isotypic
  decomposition of a `(𝔤, K)`-module, S8.6); 3.4.1, p. 82 (`Z_G(𝔤)`); 3.4.9–3.4.12,
  pp. 85–86 (analytic vectors, admissibility and irreducibility of Hilbert
  representations); Theorem 3.5.6, pp. 87–91 (for connected `G`); 4.1.1, p. 108;
  4.1.4–4.1.5, pp. 110–111 (the Jacquet module); Theorem 4.2.1, p. 112; 4.2.2 and
  Proposition 4.2.3, pp. 112–113 (the subrepresentation theorem for every real
  reductive group); Corollary 4.2.4 and 4.2.5, p. 113 (Hilbert realizations); 4.2.7,
  p. 114; Theorem 5.5.6, p. 155 (finitely many irreducible `(𝔤, K)`-modules
  with a given infinitesimal character); Lemma 6.A.4.1 and Theorem 6.A.4.2,
  pp. 220–224 (Harish-Chandra's theorem on infinitesimally unitary modules, for
  connected `G`); for WP14 and D7.1′: §2.3, pp. 56–59
  (Cartan subgroups); 2.4.4 (§2.4, pp. 60–64, the Weyl integration formula); 7.4.1,
  p. 243; Theorem 7.4.6, p. 247 (`F_f^T` for a compact Cartan subgroup, continuous from
  `𝒞(G)`); 7.4.8–7.4.10, pp. 248–250 (`F_f^H` for a general Cartan subgroup, under
  integrality of `ρ`); 7.A.4, pp. 277–281 (harmonic analysis on tori).
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de
  Lie réductifs*, Invent. Math. 77 (1984), pp. 427–453,
  `clozel-delorme-1984-invariant-paley-wiener` (SHA-256 `1c116dc1a70e6fd62ce5f3ccac35bb7d7816cbeb30f14313f17d8c32b5df5ac6`).
  See Theorem 1, p. 428, Proposition 1, p. 429, §1.5–1.6, p. 431, §2.1, pp. 432–433,
  and §2.3, p. 435.
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de
  Lie réductifs II*, Ann. Sci. ÉNS 23 (1990), `clozel-delorme-1990-invariant-paley-wiener-II` (SHA-256 `dd70f4069fdeec6fc31e44557f239080f5c169743dc8aa2de5b69659da594432`)
  (PDF page = printed page − 191). The introduction, pp. 193–195, gives the hypothesis
  `G = 𝐆(ℝ)` with `𝐆` connected on p. 193, relation (*) on p. 194 and Theorem 1 on p. 195.
  See §1.2–1.3, pp. 197–198, §2, pp. 198–203, §3, pp. 203–206, §5.1, pp. 211–212,
  §5.2, pp. 212–214 (Lemma 6 and Proposition 4 on p. 212, the Corollary and Theorem 3 on
  p. 213, and proof of Theorem 3 on p. 214), and Appendices C–D, pp. 217–226.
- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes réductifs
  réels*, C. R. Acad. Sci. 300 (1985), `clozel-delorme-1985-pseudo-coefficients-gallica` (SHA-256 `6ed796ac9bd89ac8762586333683f88f75493d89655f824f48d097d32e1c4ffc`)
  (scanned): Proposition 1.1 and Theorem 1.2, p. 385; remark, p. 387.
- D. Vogan, *Representations of Real Reductive Lie Groups*, Birkhäuser, 1981,
  `vogan-1981-representations-real-reductive` (SHA-256 `32dd344b307e26f05e45707df8470a223e9791da4ce1c76f0c26f829c447f55f`) (scanned, two printed pages per PDF page):
  Definition 0.1.2 and Example 0.1.4, pp. 2–3; Definition 4.1.3, p. 138 (induced
  representations, right covariance), Lemma 4.1.5, p. 139 (`K`-type multiplicities of
  principal series); §6.6, from p. 409: Definition 6.6.4, p. 413, Lemma 6.6.6, p. 414,
  Proposition 6.6.7, pp. 415–416; Definition 6.6.11, p. 418, Definition 6.6.13,
  p. 419, Theorem 6.6.14, pp. 419–420, Theorem 6.6.15, pp. 420–421.
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS, 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed` (SHA-256 `05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`) (PDF page = printed page + 19):
  0.2.1–0.2.8, pp. 3–4; 0.3.1–0.3.3, p. 5; I.4.1–4.2, p. 15; I.5, pp. 16–18;
  II.5.1–5.7, pp. 40–42; III.1.1, p. 59; III.5.1–5.2, p. 69; IV.3–IV.4, pp. 81–86;
  VI.3–VI.4, pp. 122–133.
- R. P. Langlands, *On the classification of irreducible representations of real
  algebraic groups* (1973; Math. Surveys Monogr. 31, 1989), UBC typeset version,
  `langlands-1973-classification-real-algebraic-groups` (SHA-256 `0198772d103ad0b8c6322d784c6500d1f347359ec110f89925f858debb98a78a`) (PDF page = printed page): the
  quotient `J(V) = I₀(V)/I₁(V)` and Lemma 3.13 (p. 52), Lemma 3.14 (pp. 52–53),
  Lemma 4.2 (p. 58); packets of complex groups are single classes (pp. 1–2); the
  conditions (i)–(vi) on the packets `Π_φ` (pp. 27–28).
- Harish-Chandra, *Representations of a semisimple Lie group on a Banach space I*,
  Trans. Amer. Math. Soc. 75 (1953), 185–243,
  `provided-3653f29ecd116fbb8becf37a078787d768f76f5b4bc4b075c85b5b9647628636` (SHA-256
  `c18c739a9344ee9d3860d6683ebf78997c7e0e3588d3156ece27491793cfa2d1`) (PDF page = printed
  page − 184): Theorem 8, p. 231; Theorem 9, p. 233.
- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), 605–674, `moeglin-waldspurger-1989-residual-spectrum` (SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`) (PDF page = printed
  page − 603): §I.1 (4), p. 607.
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116
  (1966), `harish-chandra-1966-discrete-series-ii` (SHA-256 `3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`) (PDF page = printed page): §1, pp. 2–4; Theorems 5
  and 6, p. 32; Lemma 26, pp. 35–36; Lemma 28, p. 37; Theorem 7 and its Corollary,
  pp. 38–39; Theorem 10, pp. 52–53; Lemma 64, p. 76; p. 77 (the definition of elliptic
  elements, Corollary 3 of Lemma 64, Lemma 65 and its Corollary 1); Theorem 11, p. 78;
  §39, p. 90 (acceptability of `G` assumed from there on); Theorem 16, p. 96, with its
  proof, pp. 96–100 (§41; Lemma 82, p. 96, Lemma 83, p. 98,
  and the definition of `Θ_λ` recalled on p. 99), for S13.1′; Lemma 23, p. 33 (the limit
  formula at a semisimple point of a compact Cartan subgroup), for S13.6.
- A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered
  representations of semisimple groups*, Ann. of Math. 116 (1982),
  `knapp-zuckerman-1982-tempered-classification` (folder; files `Knapp-Zuckerman--Classification of irreducible tempered representations of semisimple groups I--1982.pdf`, SHA-256 `639fdb34c6855564ac413af41762d5ef25bb77583610b3368dfbcaa4f95adca2`, and `…semisimple groups II--1982.pdf`, SHA-256 `f74e64836d3d9fc1b1d372484216d68480be3e26fca65fbc4d5e322df9089570`) (Part I, pp. 389–455; Part II,
  pp. 457–501, PDF page = printed page − 455): Part I, p. 389 (connected linear
  semisimple `G`), §1, p. 394 (`W(B : G)`); Part II, §12, p. 473 (nondegenerate data),
  Theorem 14.2, p. 483.
- D. Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for
  real groups*, in *Journées Automorphes*, Publ. Math. Univ. Paris VII 15 (1983),
  `shelstad-1983-orbital-integrals-realgroups` (SHA-256 `4ef2add05bf7e73cc0c46f44cf9117c486a9019a677cb89e7ce981dc15974700`) (reference [34] of Clozel–Delorme 1990;
  scanned, manuscript page `3.k` = PDF page `32 + k`): §3.6, (3.6.2)–(3.6.3) and
  Lemma 3.6.4, p. 3.12; the reflection condition and the uniqueness for minimal data,
  p. 3.13; §3.7, p. 3.22 (essential uniqueness referred to Knapp–Zuckerman or to
  parallel `L`-group arguments); §2.9 (manuscript page `2.k` = PDF page `4 + k`):
  (2.9.1), p. 2.18, Lemma 2.9.2 and the definition of `O^{st}`, p. 2.19, Lemma 2.9.3,
  p. 2.20, the constant `C_w`, p. 2.21, for S13.5–S13.7.
- A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*,
  1995, `knapp-vogan-1995-cohomological-induction` (SHA-256 `c41bc01a21f09a611f033a502dcdc3eceb34f4c854c274dbf3bfc7a8bc84d824`): (1.64), p. 67; (1.86), p. 75.
- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), `kottwitz-1992-lambda-adic-simple-shimura` (SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`):
  §1, pp. 654–655; p. 657; §3, pp. 658–659; §4, (4.1), p. 660.
- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. IHÉS 73 (1991), `clozel-1991-selfdual-galois` (SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`) (PDF page =
  printed page − 95): §3.2, the involution `θ`, p. 110, Proposition 3.5 with
  (3.10)–(3.12), pp. 110–111, and its
  proof with (3.13)–(3.14), pp. 111–113, (3.16),
  Propositions 3.6–3.7 and their proofs, pp. 113–116; §3.3, Lemmas 3.8–3.9,
  pp. 116–118; §3.4, (3.19), Lemma 3.10 and Corollary 3.11, pp. 118–119; §4.3, Lemma
  4.5 and its proof, pp. 124–125, with the sentence on twisted orbital integrals for
  non-trivial `ξ_v`, p. 125; (4.15), pp. 125–126.
- J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291
  (1991), 607–616, `labesse-1991-pseudo-coefficients-tres-cuspidaux` (SHA-256
  `dd9de6d6e201eba79be88239c926c698a815a3a1a4712f3308437b153fc7926a`) (PDF page =
  printed page − 606): the class of groups, p. 607, and §1, p. 608; Proposition 1,
  p. 609; §3, Arthur's multipliers, p. 610, and Propositions 4 and 5, p. 611;
  Proposition 6, p. 611; §6, Proposition 11, p. 614; §7, Proposition 12 and its proof,
  pp. 615–616 — for S10.5′, S11.0 and S11.1.
- L. Clozel and J.-P. Labesse, *Changement de base pour les représentations
  cohomologiques de certains groupes unitaires*, Appendice A of J.-P. Labesse,
  *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), 119–133,
  `clozel-labesse-1999-appendix-a-unitary-base-change` (SHA-256
  `3e5ba5854fd694b2344043845c5aa7bb7e9a5c6af1234fe38c4c30968e3de3e5`) (PDF page =
  printed page − 117): presentation, p. 119; §A.1, Euler–Poincaré and Lefschetz
  functions, p. 120; Théorème A.1.1 and its proof, pp. 121–122; Corollaire A.1.2 and
  the remark after it, p. 123 — for S10.5′, S11.1 and S11.7.
- L. Clozel and J.-P. Labesse, *Orbital integrals and distributions*, in *On Certain
  L-Functions*, Clay Math. Proc. 13 (2011), 107–115,
  `clozel-labesse-2011-orbital-integrals-distributions` (SHA-256 of the volume PDF
  `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`) (PDF page =
  printed page + 9): §3, Lemmas 3.1–3.2 and Proposition 3.3, pp. 110–112; §4,
  pp. 112–113; §5, Theorem 5.1 and the identity `trace F(δ) = trace E(γ)` for
  `F = E ⊗ E` with the flip, pp. 113–114 — for S10.5′ and S11.7.
- J. Arthur, *An introduction to the trace formula*, in *Harmonic Analysis, the Trace
  Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), the article beginning on
  p. 1,
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (SHA-256
  `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`): §20,
  pp. 118–119, with Theorem 20.4, p. 119, the statement of the multiplier theorem quoted
  from Arthur 1983, Theorem 4.2 — for S11.0.
- J. Arthur, *A Paley–Wiener theorem for real reductive groups*, Acta Math. 150 (1983),
  1–89 (reference [2] of Clozel 1991 and [A1] of Labesse 1991),
  `arthur-1983-paley-wiener-real-reductive` (SHA-256
  `0d882738d96405b7e715a1c74ac8307ad61c922fa7a18fe05358faa258093238`) (PDF page =
  printed page): §I.1, p. 8 (the groups treated); Theorem III.4.1, p. 85; Theorem
  III.4.2 and its proof, pp. 86–88; Corollaries 4.3 and 4.4, p. 88 — for S11.0.
- P. Delorme, *Multipliers for the convolution algebra of left and right K-finite
  compactly supported smooth functions on a semi-simple Lie group*, Invent. Math. 75
  (1984), 9–23 (reference [D] of Labesse 1991), `delorme-1984-multipliers-k-finite`
  (SHA-256 `0e079bc1880645cd0d66ea6789718cc896cc96d1347740a5c1d9143c56b72db9`) (PDF
  page = printed page − 8): Theorem 3, p. 21 (connected semisimple `G` with finite
  centre) — for S11.0.
- J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2 (2012),
  `waldspurger-2012-formule-traces-locale-tordue` (SHA-256
  `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`) (PDF page =
  printed page): §1.1, p. 3; §4.1, pp. 102–103 (the twisted Weyl integration formula) —
  for S11.1″.
- L. Clozel, *Changement de base pour les représentations tempérées des groupes
  réductifs réels*, Ann. Sci. ÉNS (4) 15 (1982), 45–115,
  `clozel-1982-changement-base-temperees-reels` (SHA-256 `6d138d17889eb39fd8f5fbdd37f08d6dd58c8cfd36780711a68b37de613810f4`) (PDF page =
  printed page − 43): Ch. 1, §2, p. 48 (inner forms have the same `L`-group); §3,
  Proposition 1.1 and the definition of base change by restriction of parameters,
  pp. 50–51; §6, Proposition 6.5, p. 93.
- G. D. Mostow, *Self-adjoint groups*, Ann. of Math. 62 (1955), 44–55,
  `provided-5f1e15cecfb548442c95672963225326a5c335720f06432665e0053e9be8aec7` (SHA-256 `d0e15b79cabf9ac988acf53366362740aa6d1ca36e7bbe10ec185737065b0bf8`) (PDF page =
  printed page − 42): Theorem 7.2, p. 55.
- A. Borel, *Linear Algebraic Groups*, 2nd ed., Springer, 1991,
  `borel-1991-linear-algebraic-groups-second` (SHA-256 `7c62e6b8fdb26c0490a3cce4afbd8c9d0c02fb90a1f03e21699bd21ecdfca16e`) (PDF page = printed page + 11): 8.5–8.7,
  pp. 114–115; §9, 9.2, from p. 127; Corollary 11.12,
  p. 152; Corollary 18.3, p. 220.
- A. I. Badulescu and D. Renard, *Unitary dual of GL(n) at archimedean places and
  global Jacquet–Langlands correspondence*, Compositio Math. 146 (2010),
  `badulescu-renard-2010-unitary-dual` (folder; journal PDF `Badulescu-Renard--Unitary dual of GL(n) at archimedean places and global Jacquet-Langlands--2010.pdf`, SHA-256 `a20178a93ca053f71ecbcd16ad779b74f597169b71208621c6173da2af808c8b`) (PDF page = printed page − 1113): §7.1,
  (7.1)–(7.3), and Theorem 7.2, pp. 1129–1131; Proposition 9.1, p. 1132; §9.2, (9.1),
  Remark 9.3 and (9.4), p. 1133.
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111, cited from arXiv:0812.1684v3,
  `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3` (SHA-256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`) (PDF page = printed page of the
  arXiv version): §1, p. 2, and §4, p. 20 (linear reductive groups); §2.1.1–2.1.2 and
  Lemma 2.1, pp. 5–6 (scale structures); Example 2.7, p. 8; §2.5, pp. 11–12 (`R(G)` and the
  Schwartz algebra `𝒮(G)`); Example 11.1 (a), p. 46; Proposition 11.2, pp. 46–47; §11.3, Theorems 11.5–11.7,
  pp. 48–49; the proof of Theorem 11.7 and Remark 11.8, p. 50 (for S5.7).

- J. Arthur, *The characters of discrete series as orbital integrals*, Invent. Math. 32
  (1976), 205–261, `arthur-1976-characters-discrete-series-orbital-integrals` (SHA-256
  `c950b49fa97214ab25d045c246a1aa8e9adc3e4d7ea302a5a10d62017a710e28`) (PDF page =
  printed page − 204): introduction, p. 205, formula (1); §1, pp. 207–208 (groups of
  Harish-Chandra's class); §9, p. 255.
- J. Arthur, *Harmonic analysis of invariant distributions*, in *Lie Theories and Their
  Applications*, Queen's Papers in Pure and Applied Mathematics 48 (1978), 384–393,
  `arthur-1978-harmonic-analysis-invariant-distributions` (SHA-256
  `2b4b9a2d9f3026ee9da78f72d62db77060ac3a5da66299b88b4fd267b400b309`) (PDF page =
  printed page − 383): p. 384 (`G` the real points of a reductive group over `ℝ`; the
  Schwartz space and tempered invariant distributions); Theorem 2 and its Corollary (a),
  p. 388 (the paper defers the proofs of Theorems 1 and 2 to a later publication,
  p. 388).
- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. École
  Norm. Sup. (4) 27 (1994), 573–609, `bouaziz-1994-real-group-orbital-integrals` (SHA-256
  `cfbb91a619bf7ca8de4972e9fa4b533bcaa32e52a52aefede77afa4e9d6ed833`) (PDF page =
  printed page − 571): §1.2, p. 576 (the groups treated); Corollary 3.3.2 (c), p. 582;
  §3.2, conditions I1–I4, pp. 579–581, Théorème 3.2.1, p. 581; §6, Théorème 6.2.1,
  p. 592, for S13.5; the orbital integral over `G/Z(G, γH⁰)`, §3.1, p. 579, the
  imaginary signature (*), p. 581, Théorème 3.3.1 and the
  attribution of Corollary 3.3.2 (c) to Arthur 1984 and the non-stable analogue of
  Shelstad 1979, Lemma 5.3, p. 582, for WP14.
- D. Shelstad, *Characters and inner forms of a quasi-split group over ℝ*, Compositio
  Math. 39 (1979), 11–45, `shelstad-1979-characters-inner-forms-quasi-split` (SHA-256
  `cf0552cd8b075b47165a2fa6b466df9b5b13e1a18ed50a2703485de35f29d26b`) (PDF page =
  printed page − 9): Lemma 5.3 and its proof, pp. 40–41 (for `f ∈ 𝒞(G)`; the proof
  refers to that of Lemma 5.1 for the use of the Weyl integration formula), and p. 13
  (the partial order on conjugacy classes of Cartan subgroups by inclusion of their
  split tori), for WP14.

Original sources for S6.6 unavailable in the shared literature:

- W. Schmid, *Some properties of square-integrable representations of semi-simple Lie
  groups*, Ann. of Math. 102 (1975), 535–564 (reference [97] of Borel–Wallach 2000) —
  for S6.6.
- H. Hecht and W. Schmid, *A proof of Blattner's conjecture*, Invent. Math. 31 (1976),
  129–154 (reference [57] of Borel–Wallach 2000) — for S6.6.

Sources needed and not readable in the shared literature (**missing**):

- D. Vogan, *The algebraic structure of the representations of semi-simple Lie groups
  II*, unpublished notes, Proposition 6.6.7 — the reference of Clozel–Delorme 1990,
  §5.2; Vogan 1981, Proposition 6.6.7 replaces it.
- A. Bouaziz, *Relèvement des caractères d'un groupe endoscopique pour le changement de
  base C/R*, Astérisque 171–172 (1989), 163–194 (reference [7] of Clozel 1991): the
  character identities of real base change for every tempered packet and the
  normalization of the transfer intertwiner — for S11.6 only, which B12.5 and B12.6 do
  not use.
- Harish-Chandra, *Harmonic analysis on real reductive groups I*, J. Funct. Anal. 19
  (1975), 104–204: characters and Schwartz spaces for reductive groups of
  Harish-Chandra's class — for S13.2 beyond the connected semisimple case.
- V. S. Varadarajan, *Harmonic Analysis on Real Reductive Groups*, Lecture Notes in Math.
  576, Springer, 1977, Part II (reference [V] of Bouaziz 1994): the invariant integral,
  its jump relations and the characters of discrete series — for S14.3, S14.4 and S14.9.
- J. Arthur, *On some problems suggested by the trace formula*, Lecture Notes in Math.
  1041 (1984), 1–49 (reference [A-2] of Bouaziz 1994), Theorem 1.1.1 — for S14.9.
- D. Shelstad's transfer and character results for real groups, as cited by Clozel 1991,
  §3.4 ([33]–[35] there): existence of associated functions and determination of stable
  orbital integrals by stable tempered characters — for Clozel's proof of Lemma 3.10,
  which the route of S11.7 does not use; no item of the note needs them.
