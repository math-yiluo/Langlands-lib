# Comparison of two families of automorphic summands at Hecke tests

Let `F` be a number field and `G` a connected reductive group over `F` with totally
disconnected local points at the finite places. Let `U p` be compact open subgroups and `μp p`
Haar measures of the local groups `G(F_p)`, `μinf` a Haar measure of `G(F ⊗ ℝ)`, and
`einf : G(F ⊗ ℝ) ≃ₜ* GL_n(F ⊗ ℝ)` an isomorphism of topological groups.

## `Hecke.HeckeAlgebra.Corner.pullback_star`

For an isomorphism of topological groups `e : G ≃ₜ* H` preserving Haar measures and carrying
a compact open subgroup `K` onto `L`, the pullback `Corner.pullback` of Hecke algebras
commutes with the involutions `f*(x) = conj f(x⁻¹)`, because `e(x⁻¹) = e(x)⁻¹`.

## `heckeAdelicTest`

For a finite set `T₀` of finite places, local test functions `fs₀ p`, an archimedean test
function `finf` on `GL_n(F ⊗ ℝ)`, a finite set `T` of finite places off `T₀` and Hecke
elements `h x` of the Hecke algebras of `U x` (`x ∉ T₀`), `heckeAdelicTest einf U hU μp T₀ fs₀
finf T h` is the function on `G(𝔸_F)`

`y ↦ finf(einf(y_∞)) · ∏_{p ∈ T₀ ∪ T} φ_p(y_p)` if `y_p ∈ U p` for all `p ∉ T₀ ∪ T`, and `0`
otherwise,

where `φ_p = fs₀ p` for `p ∈ T₀` and `φ_p` is the function of `h p` for `p ∈ T`
(`heckeTestFamily`).

## `hasSum_summandTraces_heckeAdelicTest`

Let `P i` be irreducible summands of `L²([G])` with factorization data `D i`
(`SummandFactorization`), and suppose that off `T₀` the subgroups `U p` have volume one and
the `U p`-fixed vectors of the local components have dimension `0` or `1`. Let
`f = heckeAdelicTest …` be integrable, and suppose that the compressions of `R(f)` to the
`P i` are of trace class with traces of sum `t`. Then the family

`c_i · tr σ_i(finf ∘ einf) · ∏_{p ∈ T₀} Θ_{i,p}(fs₀ p) · ∏_{x ∈ T} χ_{i,x}(h x)`,

indexed by the `i` whose local components have a line of fixed vectors at every place off
`T₀`, has sum `t`. Here `σ_i(finf ∘ einf)` is `(D i).archimedeanOperator einf finf` and
`χ_{i,x}` is `(D i).heckeCharacter x`. This is `hasSum_summandTraces_heckeTestFamily` for the
archimedean factor `finf ∘ einf`; the archimedean operators are of trace class by
`ArchimedeanUnitaryTraceClassStatement` (Harish-Chandra), which is a hypothesis.

## `exists_hasSum_heckeArchimedeanFibre`

Let `G₁`, `G₂` be two such groups with data `(U₁, μp₁, μinf₁, einf₁)` and
`(U₂, μp₂, μinf₂, einf₂)`, and families of irreducible summands `P₁ i` of `L²([G₁])` and
`P₂ j` of `L²([G₂])` with factorization data `D₁ i`, `D₂ j`. Let `T₀` be a finite set of
finite places. Assume:

* the separation of archimedean characters in summable families,
  `ArchimedeanUnitaryCharacterSeparationStatement` (hypothesis `harch`);
* Harish-Chandra's trace class theorem for `GL_n(F ⊗ ℝ)`,
  `ArchimedeanUnitaryTraceClassStatement` (hypothesis `htc`);
* `einf₁` and `einf₂` carry `μinf₁` and `μinf₂` to the same measure on `GL_n(F ⊗ ℝ)`;
* off `T₀`, on both sides, the subgroups have volume one and the fixed vectors of the local
  components have dimension `0` or `1`;
* for every `x ∉ T₀` an isomorphism of topological groups `e x : G₁(F_x) ≃ₜ* G₂(F_x)`
  carries `μp₁ x` to `μp₂ x` and `U₁ x` onto `U₂ x`;
* for local tests `fs₁ p`, `fs₂ p`, a constant `cGT`, and for every `finf`, `T` and Hecke
  elements `h x` of `G₂`: the tests `f₂ = heckeAdelicTest einf₂ … fs₂ finf T h` and
  `f₁ = heckeAdelicTest einf₁ … fs₁ finf T (e^* h)` (Hecke elements pulled back by
  `Corner.pullback (e x)`) are integrable, the compressions of `R(f₁)` to the `P₁ i` and of
  `R(f₂)` to the `P₂ j` are of trace class, their traces have the sums `tr R(f₁)` and
  `tr R(f₂)`, and `tr R(f₁) = cGT · tr R(f₂)`.

Let `i₀` be an index of the first family with lines of fixed vectors off `T₀`. Then there is
a complex number `s` such that

* `s` is the sum of `c_i · ∏_{p ∈ T₀} Θ_{i,p}(fs₁ p)` over the `i` of the first family (with
  lines of fixed vectors off `T₀`) whose Hecke characters, read on the Hecke algebras of `G₂`
  through `e`, are those of `i₀`, and whose archimedean component, read on `GL_n(F ⊗ ℝ)`
  through `einf₁`, is unitarily equivalent to that of `i₀`;
* `s` is the sum of `cGT · c_j · ∏_{p ∈ T₀} Θ_{j,p}(fs₂ p)` over the `j` of the second
  family (with lines of fixed vectors off `T₀`) whose Hecke characters are those of `i₀`
  read through `e`, and whose archimedean component, read through `einf₂`, is unitarily
  equivalent to that of `i₀` read through `einf₁`.

The fibres do not depend on the tests `fs₁`, `fs₂`.

Proof. Apply `heckeArchimedeanFibreSeparation_two`, with the separation hypothesis `harch`,
to the Hecke algebras of `G₂` off `T₀`,
the measure `μinf₂.map einf₂ = μinf₁.map einf₁` on `GL_n(F ⊗ ℝ)`, the transported
archimedean components (`archimedeanTransport`, irreducible unitary, with integrated
operators `archimedeanOperator`), the characters `χ_{i,x} ∘ (e x)^*` and `χ_{j,x}`, and the
coefficients `c_i ∏ Θ(fs₁)` and `cGT · c_j ∏ Θ(fs₂)`. The characters are bounded by the `L¹`
norms of the Hecke elements (`norm_heckeCharacter_le`) and take `h*` to the conjugate
(`heckeCharacter_star`, `pullback_star`). The hypothesis on equal sums is
`hasSum_summandTraces_heckeAdelicTest` on both sides, each time with the trace class
hypothesis `htc`: the first family has sum `tr R(f₁)`, the second, multiplied by `cGT`, has
sum `cGT · tr R(f₂) = tr R(f₁)`.

This is the abstract form of the comparison of the spectral sides in
Deligne–Kazhdan–Vignéras 1984, §B.1.a–b, where the first group is the unit group of a
division algebra, the second is `GL_n`, and the proportionality of traces is the comparison
of the trace formulas.

## `tsum_heckeArchimedeanFibre_eq`

Same hypotheses as `exists_hasSum_heckeArchimedeanFibre`, including the archimedean
separation `harch` and trace class `htc` statements, and in addition a nonzero complex number
`c₁` such that:

- every constant `c_i` of the first family equals `c₁` (hypothesis `hD₁`);
- `cGT · c_j = c₁` for every constant `c_j` of the second family (hypothesis `hD₂`).

Conclusion: the sums (`tsum`) of `∏_{p ∈ T₀} Θ_{i,p}(fs₁ p)` over the fibre of `i₀` in the
first family and of `∏_{p ∈ T₀} Θ_{j,p}(fs₂ p)` over the matching fibre in the second family
are equal. The fibres are those of `exists_hasSum_heckeArchimedeanFibre`.

Proof. Both families of coefficients of `exists_hasSum_heckeArchimedeanFibre` have the same
sum `s` (`HasSum.tsum_eq`). After the substitutions `c_i = c₁` and `cGT · c_j = c₁`, both
sides are `c₁` times the sums of the products of characters (`tsum_mul_left`). Cancelling
`c₁ ≠ 0` gives the equality.

In the comparison of a division algebra with `GL_n`, `SummandFactorization.c_eq` supplies
`hD₁`, and `constant_mul_eq_of_cuspidalComparison` (module
`Langlands.TraceFormula.ComparisonConstant`) supplies `hD₂`. The identity is then the equality
of the two spectral sides of Deligne–Kazhdan–Vignéras, §B.1.b, before the isolation of single
representations at the places of `T₀`.
