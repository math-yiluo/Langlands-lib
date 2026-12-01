# Away coordinates of partner rational points

Let `F` be a number field, `A` a nontrivial finite-dimensional `F`-algebra in which every
nonzero element is a unit, `D` its unit group scheme, assumed connected reductive, and
`G = GL_n` with `n > 0`. Let `p₁ ≠ p₂` be finite places, `C` a
`DivisionAlgebraAwayCharts A n p₁ p₂`, and `q_D`, `q_G` canonical norm-one projections. Write
`Φ₁ = C.normOneAwayHomeomorph hn hD hdiv q_D q_G` for the isomorphism between the norm-one
away groups of `D` and `G`, `π_G = normOneAwayProjection F G p₁ p₂ q_G` for the norm-one
projection of the away group of `G`, and `a_G(c)`, `a_D(c')` for the away coordinates
(`normOneAwayFactor`) of norm-one points.

`DivisionAlgebraAwayCharts.normOneAwayHomeomorph_symm_conj_awayFactor` proves: let `r`, `z` be
rational points of `G` and `r'`, `z'` rational points of `D` with `z = P(r)` and `z' = P(r')`
for a polynomial `P ∈ F[X]`, and let `h` in the away group of `G` conjugate the away
component of `r` to the image under `C.awayHomeomorph` of the away component of `r'`. Then

`Φ₁⁻¹ ( π_G(h)⁻¹ · a_G(z) · π_G(h) ) = a_D(z')`,

where `z` and `z'` are viewed in the norm-one groups by `rationalNormOne`.

Proof. By `conj_awayProjection_rational_aeval` the element `h` conjugates the away component
of `z` to the image of the away component of `z'`. Apply the homomorphism `π_G`: the away
coordinate of a rational norm-one point is the norm-one projection of its away component
(`normOneAwayFactor_rationalNormOne`), and `π_G ∘ C.awayHomeomorph = Φ₁ ∘ π_D`
(`normOneAwayHomeomorph_projection`).

For `z = r`, `P = X` this gives the element conjugating the away coordinate of `r` to that of
`r'`; for general `P` it shows that the same conjugation followed by `Φ₁⁻¹` carries the away
coordinates of the rational centralizer of `r` to those of the rational centralizer of `r'`.
This is derived in the Library; it is not quoted from a source.
