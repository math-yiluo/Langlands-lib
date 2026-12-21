# Quotient integration for central-character test functions

Lean module: `Langlands.TraceFormula.Ordinary.QuotientIntegration`, namespace
`Langlands.TraceFormula.Ordinary`. It imports `Langlands.TraceFormula.Ordinary.Products`
(`continuousTestSubmodule`, `IsEquivariant`, `HasCompactSupportModulo` and the pointwise
lemmas `IsEquivariant.one_apply`, `IsEquivariant.mul_conj`, `IsEquivariant.convolution_integrand`,
`IsEquivariant.convolution_integrand_mul`) and `Langlands.Analysis.Local.QuotientMeasure`
(`orbitAverage`, `quotientAverage`, `IsCompatible`, and through `Langlands.Group.LeftQuotient`
the quotient `LeftQuotient`, the descent `descend`, `leftQuotient_t2Space` and
`leftQuotient_isOpenQuotientMap`).

## Source

- J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002)
  (`arthur-stable-trace-formula-I`), §1, pp. 13–14 (author's version,
  math.toronto.edu/arthur/pdf/54.pdf). Here `Z` is a central induced torus of `G`, `ζ` is a
  unitary character of `Z`, and the Hecke algebra `H(G_V^Z, ζ_V)` of `ζ_V⁻¹`-equivariant
  functions is a subalgebra of the Schwartz space `C(G_V^Z, ζ_V)`. The product is convolution
  over `Z_V\G_V^Z`. The module proves the corresponding closure statement for continuous
  tests.
- The average `f ↦ f_ζ(x) = ∫_Z ζ(z) f(z x) dz` is not taken from this source. It is the
  standard map from compactly supported functions on `G` to `ζ⁻¹`-equivariant ones. The
  unfolding identity below follows directly from the Weil formula.
- G. B. Folland, *A course in abstract harmonic analysis*, 2nd ed., CRC Press (2015)
  (`folland-2015-abstract-harmonic-analysis-second`), §2.6. This is the Weil integral formula
  `∫_G f = ∫_{Z\G} ∫_Z f(z x) dz dν(Z x)`, which `IsCompatible` records for a given quotient
  measure.

## Scope and model

`G` is a topological group and `Z : Subgroup G` a subgroup. `ζ : Z →* Circle` is a unitary
character. `Z\G` is `LeftQuotient Z`, the quotient by the relation `x ~ z x`, and
`descend Z φ hφ` is the function on `Z\G` induced by a function `φ` with `φ(z x) = φ(x)`.
The test functions are the elements of `continuousTestSubmodule Z ζ`: continuous,
`ζ⁻¹`-equivariant (`f(z x) = ζ(z)⁻¹ f(x)`), and with closed support inside `Z C` for some
compact `C`. Measures on `G`, `Z` and `Z\G` are arbitrary
inputs. Each statement names the regularity it uses: Borel σ-algebras, right invariance of `μZ`,
finiteness on compacts or local finiteness of `ν`, compatibility in the sense of `IsCompatible`.
None of them constructs a Haar measure. Two Library theorems supply compatible quotient
measures: `compatibleMeasureExists` in `Langlands.Analysis.Local.QuotientMeasureExistence`
for a closed subgroup of a locally compact group, and `prodQuotientMeasure_isCompatible` in
`Langlands.Analysis.Local.QuotientProductCompatibility` for `Z₁ × Z₂ ⊆ G₁ × G₂`. The
convolution statements also require `Z` to be central (`hZ : Z ≤ Subgroup.center G`), as in
Arthur. For the locally constant tests `CentralCharacterTest Z ω` and a Haar measure on `G ⧸ Z`,
the convolution is `Langlands.Hecke.CentralCharacterTest.convolution` in the module
`Langlands.Representation.Hecke.CentralCharacterTest.Convolution`. The present module treats
the continuous tests and arbitrary measures with the stated regularity.

## Descent

- `continuous_leftQuotient_mk`: the projection `G → Z\G` is continuous.
- `descend_eq_zero_of_notMem_image`: if `φ` is `Z`-invariant and `support φ ⊆ Z C`, then the
  descended function vanishes off the image of `C`.
- `continuous_descend`: a continuous `Z`-invariant function descends to a continuous function.
- `hasCompactSupport_descend`: for closed `Z`, a `Z`-invariant function with
  `support φ ⊆ Z C`, `C` compact, descends to a function with compact support. The quotient is
  Hausdorff (`leftQuotient_t2Space`), and the support lies in the compact image of `C`.

## The pairing over `Z\G`

- `quotientMulConj f₁ f₂ : LeftQuotient Z → ℂ` is the descent of `x ↦ f₁(x) conj(f₂(x))`.
  This function is `Z`-invariant because `|ζ| = 1` (`IsEquivariant.mul_conj` gives
  equivariance for the trivial character). `quotientMulConj_mk` evaluates it on a coset.
  `continuous_quotientMulConj` holds for all `Z`, and `hasCompactSupport_quotientMulConj`
  holds for closed `Z`.
- `quotientPairing ν f₁ f₂ = ∫_{Z\G} f₁ conj(f₂) dν`.
- `integrable_quotientMulConj`: for closed `Z` and `ν` finite on compacts, the integrand is
  integrable.
- `conj_quotientPairing`: `conj ⟨f₁, f₂⟩ = ⟨f₂, f₁⟩`.
- `quotientPairing_add_left` (closed `Z`, `ν` finite on compacts) and
  `quotientPairing_smul_left`: the pairing is linear in `f₁`.

## The central average `f ↦ f_ζ`

Let `μZ` be a measure on `Z` for the Borel σ-algebra of the subspace topology.

- `centralAverage μZ ζ f x = ∫_Z ζ(z) f(z x) dμZ(z)`.
- `centralAverage_mul` and `isEquivariant_centralAverage`: if `μZ` is right invariant
  (`[MeasurableMul ↥Z] [μZ.IsMulRightInvariant]`), then
  `f_ζ(z x) = ζ(z)⁻¹ f_ζ(x)`. The proof substitutes `w ↦ w z` in the integral
  (`integral_mul_right_eq_self`).
- `hasCompactSupportModulo_centralAverage`: for closed `Z` and compactly supported `f`,
  `f_ζ` vanishes off `Z · tsupport f`, which is closed. So `f_ζ` is compactly supported modulo
  `Z` with `C = tsupport f`.
- `continuous_centralAverage`: if `G` is first countable and locally compact, `Z` is closed,
  `μZ` is locally finite, `ζ` is continuous, and `f` is continuous with compact support, then
  `f_ζ` is continuous. For `x` in a compact neighbourhood `N`, the integrand vanishes off the
  compact set `Z ∩ tsupport f · N⁻¹`. Continuity then follows from continuity of parametric
  integrals over a compact set (`continuous_parametric_integral_of_continuous`). This
  argument is the private lemma `continuous_integral_of_support_subset`.
- `centralAverage_mem_continuousTestSubmodule`: under these hypotheses and right invariance
  of `μZ`, `f_ζ` is a continuous test function.

## Unfolding

Let `μG` be a measure on `G`, `μZ` a right-invariant measure on `Z`, and
`ν` a measure on `Z\G`.

- `orbitAverage_mul_conj`: for a `ζ⁻¹`-equivariant `g`, the orbit integral of `f conj(g)` at
  `x` is `f_ζ(x) conj(g(x))`. Indeed `conj(g(z x)) = ζ(z) conj(g(x))`.
- `quotientAverage_mul_conj`: hence the quotient average of `f conj(g)` is the descent of
  `f_ζ conj(g)`.
- `integral_mul_conj_eq`: if `ν` is compatible with `μG` and `μZ` (`IsCompatible Z μG μZ ν`),
  `f` is continuous with compact support and `g` is a continuous test function, then
  `∫_G f conj(g) dμG = ∫_{Z\G} f_ζ conj(g) dν`. This is the Weil formula
  (`IsCompatible.integral_formula`) applied to `f conj(g)`, rewritten by
  `quotientAverage_mul_conj`.

## Convolution over `Z\G`

Let `Z` be central (`hZ : Z ≤ Subgroup.center G`).

- `convolutionIntegrand hZ f₁ f₂ x : LeftQuotient Z → ℂ` is the descent of
  `y ↦ f₁(y) f₂(y⁻¹ x)`. This function is `Z`-invariant because
  `f₁(z y) f₂(y⁻¹ z⁻¹ x) = ζ(z)⁻¹ ζ(z) f₁(y) f₂(y⁻¹ x)` for central `z`
  (`IsEquivariant.convolution_integrand`). `convolutionIntegrand_mk` evaluates it on a coset.
  `convolutionIntegrand_mul` gives
  `convolutionIntegrand hZ f₁ f₂ (z x) = ζ(z)⁻¹ convolutionIntegrand hZ f₁ f₂ x`.
  `continuous_convolutionIntegrand` holds for all such `Z`, and
  `hasCompactSupport_convolutionIntegrand` holds for closed `Z`.
- `quotientConvolution hZ ν f₁ f₂ x = ∫_{Z\G} f₁(y) f₂(y⁻¹ x) dν(Z y)`.
- `isEquivariant_quotientConvolution`: the convolution is `ζ⁻¹`-equivariant.
- `integrable_convolutionIntegrand`: for closed `Z` and `ν` finite on compacts, each
  integrand is integrable.
- `continuous_quotientConvolution`: if `G` is first countable and locally compact and `ν` is
  locally finite, then the convolution is continuous. Continuity of `(x, Z y) ↦ f₁(y) f₂(y⁻¹ x)`
  on `G × Z\G` follows because `id × (G → Z\G)` is a quotient map, being a product of open
  quotient maps. All integrands vanish off the image of the compact `C₁` with
  `tsupport f₁ ⊆ Z C₁`.
- `hasCompactSupportModulo_quotientConvolution`: for closed `Z`, if `tsupport fᵢ ⊆ Z Cᵢ`, then
  the convolution vanishes off `Z C₁ C₂`, which is closed. Centrality of `Z` gives
  `z₁ c₁ z₂ c₂ = z₁ z₂ c₁ c₂`.
- `quotientConvolution_mem_continuousTestSubmodule`: for closed central `Z`, first countable
  locally compact `G` and locally finite `ν`, the convolution of two continuous test functions
  is a continuous test function.
