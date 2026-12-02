# The trace of a summand at Hecke test functions

Module `Langlands.TraceFormula.SummandTraceAtHeckeTests`.

## Setting

Let `F` be a number field, `G` a connected reductive group over `F`, `P` an irreducible closed
invariant subspace of `L²([G])`, and suppose the trace of the compression of `R(f)` to `P`
factorizes exactly, with constant `c`, exceptional set `Ebad`, local components `ρ_p` and
archimedean component `σ`, for restricted tensor products whose set of places contains `Ebad`
(the hypothesis `hform`, which is the last clause of
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`). Let `T₀ ⊆ S` be finite sets of finite
places, and let

`f = f_∞ ⊗ ⊗_{p ∈ S} f_p ⊗ ⊗_{p ∉ S} 1_{U_p}`

be a restricted tensor product whose factor at each `p ∈ S \ T₀` is the test function of an
element `h_p` of the Hecke algebra of `U_p`-bi-invariant functions.

## Results

* `operatorTrace_compression_heckeTests_of_fixedLines`. Suppose `vol(U_p) = 1` for `p ∉ T₀`, and
  for every `p ∉ T₀` the `U_p`-fixed vectors of `ρ_p` form a line on which the Hecke algebra acts
  by a function `χ_p`. Then

  `tr (R(f) | P) = c · tr σ(f_∞) · ∏_{p ∈ T₀} Θ_p(f_p) · ∏_{p ∈ S \ T₀} χ_p(h_p)`.

* `operatorTrace_compression_heckeTests_of_finrank_eq_zero`. Suppose `ρ_{p₀}` has no nonzero
  `U_{p₀}`-fixed vector at a place `p₀ ∈ Ebad`, `p₀ ∉ T₀`. Then `tr (R(f) | P) = 0`. Here `S` need
  not contain `T₀`.

## Proofs

Both start from `operatorTrace_compression_of_factorization`, which gives for an arbitrary
finite set `S`

`tr (R(f) | P) = c · tr σ(f_∞) · ∏_{p ∈ S} Θ_p(f_p) · ∏_{p ∈ Ebad \ S} vol(U_p) · dim ρ_p^{U_p}`.

In the first case every factor of the last product is `1 · 1`, since `Ebad \ S` avoids `T₀`; the
product over `S` splits into the products over `T₀` and `S \ T₀`, and at `p ∈ S \ T₀` the
character value `Θ_p(h_p)` is the trace of `h_p` on the line of fixed vectors, which is
`χ_p(h_p)` (`Character.distribution_cornerTestFunction_of_finrank_eq_one`).

In the second case, if `p₀ ∈ S` the factor `Θ_{p₀}(h_{p₀})` is the trace of an endomorphism of the
zero space (`Character.distribution_cornerTestFunction_of_finrank_eq_zero`); if `p₀ ∉ S` then
`p₀ ∈ Ebad \ S` and the factor `vol(U_{p₀}) · dim ρ_{p₀}^{U_{p₀}}` vanishes.

## Origin

These are the two shapes in which the summands of the spectral side enter the comparison of
`GL_n` with a division algebra (Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales
simples p-adiques*, B.1.b–d): outside a fixed finite set of places only unramified components
contribute, through the characters of the spherical Hecke algebras.
