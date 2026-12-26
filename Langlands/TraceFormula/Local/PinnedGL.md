# The pinned twist of `GL₂` over a field

The module `Langlands.TraceFormula.Local.PinnedGL` defines the general linear
group `GL₂` over a field `F` with its pinned outer automorphism
`θ(g) = J ᵗg⁻¹ J⁻¹`, `J = [[0, 1], [-1, 0]]`, and the matrices used to
describe its twisted conjugation. The module
`PinnedGLStatement` evaluates the Library's p-adic twisted objects on this
twist.

## Objects

All in the namespace `Langlands.TraceFormula.Local.PinnedGL`, for a field `F`
given explicitly.

- `group F` is the general linear group scheme `GL₂` over `F`
  (`GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)`).
- `locallyOfFiniteType F` and `isAffine F` (theorems, proved in the module)
  record that `group F` is locally of finite type over `F` and that its
  underlying scheme is affine. The proofs use the Library's
  `GeneralLinear.smoothStatement` and `GeneralLinear.isAffine_groupScheme`.
  `ParabolicHeights` and `equisingularJ` require these instances.
- `points F : rationalPoints (group F) ≃* GL (Fin 2) F` is the Library's
  `GeneralLinear.rationalPointsEquiv`: a rational point is an invertible
  `2 × 2` matrix over `F`.
- `J F` is the invertible matrix `[[0, 1], [-1, 0]]`, with inverse
  `[[0, -1], [1, 0]]`.
- `twist F : group F ≅ group F` is
  `adjointAt (GeneralLinear.contragredientIso …) ((points F).symm (J F))`: the
  contragredient automorphism `g ↦ ᵗg⁻¹` of the group scheme followed by the
  inner automorphism of the rational point `J`.
- `upper F b` is the unipotent matrix `[[1, b], [0, 1]]`, for `b ∈ F`.
- `centralPoint F c` is the rational point with matrix `c · 1`, for `c ∈ Fˣ`.

## Mathematical content

For an invertible `2 × 2` matrix `x` one has `x J ᵗx = det(x) J`, so
`J ᵗx⁻¹ J⁻¹ = det(x)⁻¹ x`: on `GL₂` the pinned twist is `g ↦ det(g)⁻¹ g`. It
is not inner, since it inverts the centre, and it is trivial on `SL₂`. These
facts are not proved in this module; `PinnedGLStatement` states the
consequences for twisted conjugation and twisted centralizers.

## Mathematical origin

Arthur (*The endoscopic classification of representations: orthogonal and
symplectic groups*, 2013, §1.2, (1.2.1), printed p. 9) defines the
automorphism `θ̃(N)(x) = J̃ ᵗx⁻¹ J̃⁻¹` of `GL(N)`, where `J̃ = J̃(N)` is the
antidiagonal matrix with entries `1, -1, …, (-1)^{N+1}` read from the top
right corner downwards, and notes that it stabilizes the standard splitting.
For `N = 2` this matrix is `J = [[0, 1], [-1, 0]]`. The objects are those of
the real module `Langlands.Stabilization.Local.WeightedReal.PinnedGLCheck`,
over an arbitrary field instead of `ℝ`.
