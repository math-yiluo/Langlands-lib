# Unipotence passes from a limit to the element

The group-scheme limit argument applies over a field in any universe. The block matrix calculation uses the original finite matrix indices.

Module `Langlands.TraceFormula.GeometricKernel.UnipotentLimit`.

Let `F` be a field, `G` a group scheme over `Spec F` and
`χ : 𝔾_m ⟶ G` a cocharacter. A rational point `g` of `G` *has the limit* `l`
(`Dynamic.HasLimit χ g l`) when the conjugation orbit `t ↦ χ(t) g χ(t)⁻¹`
extends from `𝔾_m` to the affine line `𝔸¹` with value `l` at `t = 0`. A
rational point is unipotent (`IsUnipotentSection`) when its matrix minus the
identity is nilpotent in every finite-dimensional algebraic matrix
representation `ρ : G ⟶ GL_r`.

## Main results

- `isUnipotentSection_of_hasLimit`: if `Dynamic.HasLimit χ g l` and `l` is
  unipotent, then `g` is unipotent.
- `isUnipotentSection_mul_of_mem_unipotent`: if `u` is a unipotent rational
  point of the centralizer `Z(χ)` (`Dynamic.centralizer χ`) and `w` is a
  rational point of `U(χ)` (`Dynamic.unipotent χ`), then `u * w` is unipotent.
  For a standard parabolic subgroup `P = M N` defined by a cocharacter, this says
  that a unipotent element of the Levi factor `M(F)` stays unipotent after it is
  multiplied by an element of the unipotent radical `N(F)`.

Neither result needs `G` to be reductive, affine or of finite type, or `F` to
be a number field.

Two matrix lemmas are proved on the way:

- `charpoly_blockDiagonalPart`: over a commutative ring, a matrix that is block
  upper triangular for the weight blocks of `e : n → ℤ` (the entry `(i, j)`
  vanishes when `e i < e j`) has the same characteristic polynomial as its block
  diagonal part `GeneralLinear.blockDiagonalPart`. Both characteristic polynomials
  are the product of those of the diagonal blocks (Mathlib's
  `Matrix.BlockTriangular.charpoly`), and the two matrices have the same
  diagonal blocks.
- `isNilpotent_sub_one_of_blockDiagonalPart`: over a domain, if such a matrix
  `M` has block diagonal part `D` with `D - 1` nilpotent, then `M - 1` is
  nilpotent.

## Proof

Fix `r` and a representation `ρ : G ⟶ GL_r`. The composite cocharacter
`χ ≫ ρ` of `GL_r` is conjugate over `F` to a diagonal cocharacter
`t ↦ diag(t ^ e i)`
(`GeneralLinear.exists_innerIso_comp_eq_diagonalCocharacter`): there is
`B ∈ GL_r(F)` with `(χ ≫ ρ) ≫ Int(B) = diag(t ^ e)`. Let `ρ'` be the
representation `ρ ≫ Int(B)` (`MatrixRepresentation.conjugate`). Limits are
functorial (`Dynamic.HasLimit.comp_hom`), so `ρ'(g)` has the limit `ρ'(l)`
for the diagonal cocharacter. The limit computation for diagonal cocharacters of
`GL_r` (`GeneralLinear.diagonalCocharacterLimit`, Conrad–Gabber–Prasad,
*Pseudo-reductive groups*, Lemma 2.1.5 and Proposition 2.1.8(2)) shows that the
matrix `ρ'(g)` is block upper triangular for the weights `e`, and that `ρ'(l)` is
its block diagonal part. The matrices are moved from `Γ(Spec F, ⊤)` to `F`
along `Scheme.ΓSpecIso`, which keeps both properties.

Since `l` is unipotent, `ρ'(l) - 1` is nilpotent. The matrix lemma above gives
that `ρ'(g) - 1` is nilpotent: by `charpoly_blockDiagonalPart` applied to
`ρ'(g) - 1`, its characteristic polynomial equals that of `ρ'(l) - 1`, which is
`X ^ r` because that matrix is nilpotent (`Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent`
over the reduced ring `F[X]`). The Cayley–Hamilton theorem then gives
`(ρ'(g) - 1) ^ r = 0`. Finally `ρ'(g) = B ρ(g) B⁻¹`
(`MatrixRepresentation.conjugate_pointMatrix`), so
`ρ'(g) - 1 = B (ρ(g) - 1) B⁻¹`, and `ρ(g) - 1` is nilpotent
(`isNilpotent_sub_one_of_conj`).

For the product statement, `u ∈ Z(χ)` has the limit `u`
(`Dynamic.hasLimit_of_mem_centralizer`) and `w ∈ U(χ)` has the limit `1`
(`Dynamic.mem_unipotent`). Multiplying the two orbit extensions gives an orbit
extension of `u * w` whose value at `0` is `u * 1 = u`, so `u * w` has the
limit `u` and the first result applies.
