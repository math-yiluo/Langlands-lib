# Conjugating rational centralizers outside the division places

Let `F` be a number field, `A` a finite-dimensional `F`-algebra, `G = GL_n` and `D` the unit
group scheme of `A`. Let `p₁ ≠ p₂` be finite places and `C` a
`DivisionAlgebraAwayCharts A n p₁ p₂`, with its isomorphism
`C.awayHomeomorph` from the group `D(𝔸)^{away}` of adelic points of `D` that are trivial at
`p₁` and `p₂` onto the corresponding group `G(𝔸)^{away}`. Write `x ↦ x^{away}` for the
projections `awayTwoFinitePlaceProjection` of the full adelic groups onto these subgroups.

## Coordinates

* `adele_ext`: two adeles with the same coordinates at all places are equal.
* `affinePointsEquiv_atPlace_rational`: at every place `j`, the coordinate of a rational point
  `z'` of `D` is `1 ⊗ z'` in `F_j ⊗_F A`.
* `exists_placeChart`: at every place `j ∉ {p₁, p₂}` there is an algebra chart
  `σ : F_j ⊗_F A ≃ M_n(F_j)` such that the matrix coordinate at `j` of `C.awayHomeomorph x` is
  `σ` applied to the coordinate of `x` (the finite chart of `C`, or the specialization of its
  infinite chart).
* `localGLEquiv_conj_awayProjection_rational` and
  `localGLEquiv_awayHomeomorph_awayProjection_rational`: for `j ∉ {p₁, p₂}`, the matrix
  coordinate at `j` of `h⁻¹ z^{away} h`, for a rational point `z` of `G`, is
  `h_j⁻¹ z h_j`; the matrix coordinate at `j` of `C.awayHomeomorph (z'^{away})` is
  `σ(1 ⊗ z')`.

## Results

* `conj_awayProjection_rational_aeval`. Let `r`, `z` be rational points of `G` and `r'`, `z'`
  rational points of `D` with `z = P(r)` and `z' = P(r')` for a polynomial `P ∈ F[X]`. If
  `h ∈ G(𝔸)^{away}` satisfies `h⁻¹ r^{away} h = C.awayHomeomorph (r'^{away})`, then
  `h⁻¹ z^{away} h = C.awayHomeomorph (z'^{away})`.

  Proof. Both sides are trivial at `p₁` and `p₂`. At every other place the hypothesis reads
  `h_j⁻¹ r h_j = σ(1 ⊗ r')`, and `conj_map_aeval_eq_chart` gives
  `h_j⁻¹ P(r) h_j = σ(1 ⊗ P(r'))`.

* `charpoly_awayHomeomorph_awayProjection_rational`. Let `A` be central simple. If the
  characteristic polynomial of a rational matrix `r₀` is the reduced characteristic polynomial
  of `z'`, then at every place `j ∉ {p₁, p₂}` the matrix coordinate of
  `C.awayHomeomorph (z'^{away})` has the characteristic polynomial of `r₀`
  (`charpoly_chart_one_tmul`).

* `exists_awayConjugator`. Let `A` be central simple, `r` a rational point of `G` with
  separable characteristic polynomial and `r'` a rational point of `D` whose reduced
  characteristic polynomial is the characteristic polynomial of `r`. Then there is
  `h ∈ G(𝔸)^{away}` with `h⁻¹ r^{away} h = C.awayHomeomorph (r'^{away})`.

  Proof. Let `y` be the adelic point of `G` with the coordinates of `r` at `p₁`, `p₂` and
  equal to `C.awayHomeomorph (r'^{away})` elsewhere. Its adelic matrix has the characteristic
  polynomial of `r`: this is checked coordinate by coordinate with `adele_ext`, using the
  previous statement outside `p₁`, `p₂`. By `adelicRationalConjugacyOrbit_eq_charpolyFiber`
  there is an adelic `g` with `g⁻¹ r g = y`; take `h = g^{away}`.

These statements are derived in the Library; they are not quoted from a source. At the places
where the algebra splits, corresponding rational elements of `GL_n` and of the division algebra
become conjugate. This is what makes the global orbital integrals at such elements comparable
away from the two division places. That comparison is the geometric input of the global trace
comparison of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, §B.1.a (printed p. 78).
