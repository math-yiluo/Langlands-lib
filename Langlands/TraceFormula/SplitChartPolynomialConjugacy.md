# Polynomials in matching elements under a splitting chart

Let `F` be a field, `A` an `F`-algebra, `K` a field extension of `F` and
`σ : K ⊗_F A ≃ M_n(K)` an isomorphism of `K`-algebras (a splitting chart).

* `aeval_units_inv_conj`: in any algebra over a commutative semiring, for a unit `u`, an
  element `m` and a polynomial `P`, `P(u⁻¹ m u) = u⁻¹ P(m) u`. It is the Library's
  `Langlands.GroupScheme.CenterQuotient.aeval_units_conj` applied to the unit `u⁻¹`.
* `chart_one_tmul_aeval`: `σ(1 ⊗ P(a)) = P(σ(1 ⊗ a))` for `a ∈ A` and `P ∈ F[X]`, because
  `a ↦ σ(1 ⊗ a)` is a homomorphism of `F`-algebras.
* `map_aeval_matrix`: the image in `M_n(K)` of `P(m)`, for `m ∈ M_n(F)`, is `P` evaluated at
  the image of `m`.
* `conj_map_aeval_eq_chart`: if `H ∈ GL_n(K)` satisfies `H⁻¹ r₀ H = σ(1 ⊗ r₀')` for
  `r₀ ∈ M_n(F)` (viewed in `M_n(K)`) and `r₀' ∈ A`, then `H⁻¹ P(r₀) H = σ(1 ⊗ P(r₀'))` for
  every `P ∈ F[X]`. It follows from the three statements above.
* `charpoly_chart_one_tmul`: if `A` is central simple of finite dimension and the
  characteristic polynomial of `r₀` is the reduced characteristic polynomial of `r₀'`, then
  `σ(1 ⊗ r₀')` and the image of `r₀` in `M_n(K)` have the same characteristic polynomial, by
  `reducedCharpoly_map_chart_fintype`.

These local algebraic facts are derived in the Library; they are not quoted from a source.
They compare the centralizers of corresponding rational elements of `GL_n` and of a division
algebra at the places where the algebra splits. That comparison is used for the global orbital
integrals in the trace comparison of Deligne–Kazhdan–Vignéras, *Représentations des algèbres
centrales simples p-adiques*, 1984, §B.1.a (printed p. 78).
