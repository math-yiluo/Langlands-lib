# A comparison scalar for cyclic automorphic induction that does not depend on the level

Let `L/K` be an extension of number fields in one universe, `l` a natural number, `b` a
`K`-basis of `L` indexed by `Fin l`, and `m` a natural number. Let `H = GL_m` over `L` and
`G = GL_{ml}` over `K`. For a place `i` of `K`, `E_i = K_i ⊗_K L` is the local base change
algebra. The module uses the local objects of `GeneralLinearInductionGlobalMatchingStatement`:

- `ι_i : GL_m(E_i) → GL_{ml}(K_i)`, the embedding `algebraRestrictionEmbedding` defined by the
  basis `1 ⊗ b_j`;
- `ω_i`, the restriction of a homomorphism `ω : G(𝔸_K) → S¹` to `GL_{ml}(K_i)`;
- `GL_m(L) → GL_m(E_i)`, the map induced by `L → K_i ⊗_K L`;
- `Φ_H : Res_{L/K} GL_m (𝔸_K) → H(𝔸_L)`, the identification by which functions on `H(𝔸_L)`
  are factorized over the places of `K`.

`GeneralLinearInductionGlobalMatchingStatement` (proved as
`generalLinearInductionGlobalMatching`) fixes a finite set `S` of places, local Haar measures
`μG i`, `μH i` and transfer factors `Δ_i`. It gives a scalar `c_S > 0` that compares the
geometric sides of the two simple trace formulas for all tests factorized at `S`. The scalar
depends on `S`. This module combines the global matching with
`generalLinearInductionTraceComparison` (`GeneralLinearInductionTraceComparisonStatement`).
It then shows that one scalar serves all levels containing a starting level `S₀`. The module
is the cyclic induction counterpart of `uniformMatchedConvolutionAcrossLevels` in
`UniformMatchedConvolutionTrace`, which does the same for base change. The orbital comparison
behind both statements is Henniart–Herb 1995, 7.7 (printed pp. 167–169).

## Unit sets

- `glUnitSet K n i` is `GL_n(O_v)` in `GL_n(K_i)` when `i` is the finite place `v`, and the
  whole group when `i` is infinite.
- `localUnitSet K L n i` is `GL_n(O_{E_v})` in `GL_n(E_i)` (with `O_{E_v}` the Library's
  `localIntegers K L v`) when `i = v` is finite, and the whole group when `i` is infinite.

At a finite place, `glUnitSet_indicator_comp` and `localUnitSet_indicator_comp` state that
their characteristic functions, read through `localGLEquiv` and `localPointsEquiv`, are the
characteristic functions of `glIntegralFamily` and `localIntegralFamily`, the subgroups used in
`IsAdelicFactorization`. Both hold by definition. The characteristic functions are continuous
(`continuous_glUnitSet_indicator`, `continuous_localUnitSet_indicator`) and have compact
support (`hasCompactSupport_glUnitSet_indicator`,
`hasCompactSupport_localUnitSet_indicator`): the subgroups are open, hence closed, and
compact.

## A uniform scalar from level scalars

`exists_uniform_pos_scalar_of_levels` concerns a predicate `Test S x` on finite sets `S` (the
levels) and elements `x`, a predicate `Ok`, and two functions `tH`, `tG` to `ℂ`. Assume that
`Test S x` implies `Test S' x` whenever `S ⊆ S'`. Assume also that for every level `S` there
is `c > 0` such that every `x` with `Test S x` satisfies `Ok x` and `tH x = c · tG x`. Then a
single `c > 0` does this for all levels. The proof compares two elements at the union of their
levels and applies `exists_common_pos_trace_scalar`.

## Tests at a level

`CyclicInductionLevelTests K L l b m hPDL hPDK hH TH iH hiH IH eH hcH hG TG iG hiG IG eG hcG ω
μG μH Δ S C` states that `C f φ` holds for every test at level `S`. Here `C` is a predicate on
pairs of functions on `H(𝔸_L)` and on `G(𝔸_K)`. The central split tori `iH`, `iG` and the
parabolic hypotheses `hPDL`, `hPDK` are those of the two trace formula statements. A test at
level `S` consists of the following data.

- Local functions `φ_i` on `GL_{ml}(K_i)` and `f_i` on `GL_m(E_i)`. For every `i ∈ S` they are
  continuous with compact support, and they match (`AreWeightedTransferMatching`) for `ι_i`,
  `ω_i`, `Δ_i`, `μG i` and `μH i`.
- A finite place `v₀ ∈ S` at which `φ_{v₀}` vanishes off the regular semisimple elements and
  `f_{v₀}` vanishes off the elements with regular semisimple image under `ι_{v₀}`.
- Functions `f₁`, `f₂` in `C_c(H(𝔸_L))` and `φ₁`, `φ₂` in `C_c(G(𝔸_K))`. Their cuspidal
  integrated actions are Hilbert–Schmidt, and `f₂`, `φ₂` integrate to zero along the
  two-sided translates of the unipotent radicals of the proper rational parabolics. The
  convolutions `f = f₁ * f₂` and `φ = φ₁ * φ₂` are taken for the Haar measures.
- A finite place `w` of `L` at which `f` is regular elliptic on its support, and a finite
  place `v` of `K` at which `φ` is regular elliptic on its support.
- The factorizations at `S` of `φ`, by the `φ_i` and `glIntegralFamily`, and of `f ∘ Φ_H`, by
  the `f_i` and `localIntegralFamily`.
- The vanishing of the average `f¹` of `f` over the positive real points of the torus on the
  conjugates of every rational point that comes from some `r' ∈ GL_m(L)` with
  `ι_b(r')` not regular semisimple.

The last condition is the extra hypothesis of `GeneralLinearInductionTraceComparisonStatement`.
The other conditions are those of the global matching and of the trace comparison.

`CyclicInductionTraceIdentity K L l m TH iH hiH IH eH hcH TG iG hiG IG eG hcG M c f φ` holds
when `f` and `φ` are integrable for the Haar measures and the operators `R_H(f)` and
`R_G(φ) ∘ M` on the `L²` spaces of the positive-rational quotients are trace class. It also
requires `tr R_H(f) = l · c · tr (R_G(φ) ∘ M)`.

## Results

- `cyclicInductionLevelTests_of_subset`: let `S ⊆ S'`, where `S` contains the infinite places
  and the characteristic functions of `glUnitSet` and `localUnitSet` match for `μG v` and
  `μH v` at every finite place `v ∉ S`. Then `CyclicInductionLevelTests … S' C` implies
  `CyclicInductionLevelTests … S C`. A test at `S` is a test at `S'` once its local functions
  are extended by these characteristic functions at the places of `S' \ S`. Those places are
  finite, and `IsAdelicFactorization.of_subset` carries the factorizations from `S` to `S'`.
- `cyclicInductionLevelTraceComparison`: fix `σ` with `IsCyclicAlgebra σ l`, a Hecke character
  `κ` with `κ.HasNormKernel L`, and `ω = κ ∘ det` continuous and trivial on the positive
  rational subgroup. Let `ωQ` be the function it induces on the quotient and `M` an operator
  acting almost everywhere as multiplication by `ωQ`. Fix also a level `S` containing the
  infinite places, `μG i` and `μH i` Haar measures for `i ∈ S`, and `Δ` with the product
  formula and the invariance at the infinite places of the global matching statement. Assume
  that at every finite `v ∉ S` the characteristic functions of `glUnitSet` and
  `localUnitSet` match for every pair of Haar measures giving these sets volume one. Then
  there is `c > 0` with `CyclicInductionLevelTests … S (CyclicInductionTraceIdentity … M c)`.
  The proof takes `c` from `generalLinearInductionGlobalMatching` at `S`. For each test the
  two orbital hypotheses of the global matching conclusion and the nonregular vanishing go
  into `generalLinearInductionTraceComparison` with the scalar `c`.
- `CyclicInductionUniformTraceComparisonStatement … S₀`, proved by
  `cyclicInductionUniformTraceComparison`, is an implication with the same data and a
  starting level `S₀`. Here
  `μG i` and `μH i` are Haar measures at every place, and they give `glUnitSet` and
  `localUnitSet` volume one at every finite place outside `S₀`. The unit matching is assumed at
  the finite places outside `S₀`. Then there is one `c > 0` such that
  `CyclicInductionLevelTests … S (CyclicInductionTraceIdentity … M c)` holds for every level
  `S ⊇ S₀`.

## Proof of the uniform statement

The proof applies `exists_uniform_pos_scalar_of_levels`. An element is a pair `(f, φ)`, and
`Test S (f, φ)` means that `S₀ ⊆ S` and that `C f φ` holds for every `C` with
`CyclicInductionLevelTests … S C`. `Ok (f, φ)` is the integrability and the trace class
property. `tH (f, φ)` is `tr R_H(f)`, and `tG (f, φ)` is `l · tr (R_G(φ) ∘ M)`; each is `0`
when the function is not integrable. Monotonicity in the level is
`cyclicInductionLevelTests_of_subset`. Its unit matching at the finite places outside a level
`S ⊇ S₀` comes from the unit matching outside `S₀`, applied to the volume-one measures
`μG v`, `μH v`. The scalar at each level `S ⊇ S₀` is that of
`cyclicInductionLevelTraceComparison`. A test at level `S ⊇ S₀` gives an element with
`Test S`. The common scalar then yields its trace identity.
