# Finite-place factorization of compressed adelic coefficients

`unitSpace_coefficient_product` proves `UnitSpaceCoefficientProductIdentity`.
Let `G` be an affine group scheme locally of finite type over a number
field `F`. Let `π` be an isometric action of `G(𝔸_F)` on a complex
Hilbert space with continuous orbit maps. At each finite place `p`,
choose an open subgroup `U_p` of `G(F_p)` and a Haar measure on its
Borel sigma algebra.

At each finite place take an irreducible admissible model `ρ_p` and a
smooth rank-one operator `v ↦ ψ_p(v) w_p` with `ψ_p(w_p) = 1`. Assume
occurrences of these models separate the operators on the adelic Hilbert
space. For a finite set `S` of finite places, write `L` for the product over
`S` of the associated local operators. Put `P = tailProjection U π S`,
the orthogonal projection onto vectors fixed by the subgroup of adelic
points trivial at `S` and at infinity, with components in `U_p` at the
other finite places. Put `Q = L P`. For `Q x = x`, the matrix coefficient `⟪Q†y, π(g)x⟫`
is the product of the coefficients `ψ_p(ρ_p(g_p) w_p)` over `S` times
the same matrix coefficient evaluated at the complementary component of `g`.

The local scalar identity is `localProd_sandwich`. The local operators
commute with the complementary group element because that element is
trivial at all places in `S`. The tail projection commutes with both `L`
and the inserted local group elements. These commutations put the local
operators together, so applying `localProd_sandwich` at the local tuple
and at identity gives the factorization of the compressed operators.
Taking their inner products and using the adjoint identity gives the
coefficient formula. The complement may contain arbitrary archimedean
points and finite points outside `S`.
