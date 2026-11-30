# Spherical Hecke operators on `L²([GL_n])` in two coordinate systems

Let `F` be a number field and `p` a finite place. The Library describes the local group
`GL_{r+1}(F_p)` in two ways.

- As the local points `PlaceGroupPoints F G (.inr p)` of the group scheme
  `G = GL_{r+1}`. The canonical `L²([G])` is restricted to these points by
  `canonicalL2RightAction … ∘ ofPlace`.
- As the matrix group `FiniteLocalGL F (r + 1) p` with the canonical `p`-adic topology
  (`canonicalGeneralLinearTopology`). The spherical Hecke algebra `SphericalHeckeAlgebra` lives
  here, with the Haar measure `sphericalHaar` of mass one on `GL_{r+1}(O_p)`, and the restriction
  of `L²([G])` to it is `Automorphic.DiscreteHeckeIsolation.canonicalL2LocalAction`.

The module compares the two descriptions.

## Results

- `canonicalLocalGLHomeomorph F p n` is the isomorphism of topological groups from the matrix
  group with the canonical `p`-adic topology to the local points. Its underlying map is
  `(localGLEquiv F n (.inr p)).symm`. It is continuous in both directions because the canonical
  topology is the topology of the completion (`FiniteAdelicGL.localGL_topology_eq`), for which
  `localGLHomeomorph` is a homeomorphism.
- `mem_glIntegralSubgroup_iff_sphericalOpenSubgroup`: a local point lies in
  `glIntegralSubgroup F (r + 1) p` (that is, `GL_{r+1}(O_p)`) exactly when its matrix lies in
  `sphericalOpenSubgroup`. This follows from `FiniteAdelicGL.localIntegral_eq_sphericalSubgroup`.
  `canonicalLocalGLHomeomorph_mem_glIntegralSubgroup_iff` and `canonicalLocalGLHomeomorph_mem_iff`
  state the same for the image of a matrix, and for an open subgroup `U` of the local points with
  `U = glIntegralSubgroup F (r + 1) p`.
- `sphericalCornerTransfer F p r U hU hUeq ν a` carries a spherical Hecke function `a` to the
  Hecke algebra `Hecke.HeckeAlgebra.Corner ν U hU` of such a `U`, for any Haar measure `ν` on the
  local points. It is the function `g ↦ a (d⁻¹ g)` for `d = canonicalLocalGLHomeomorph F p (r+1)`.
  It is bi-`U`-invariant because `d⁻¹` maps `U` into `sphericalOpenSubgroup`.
  `sphericalCornerTransfer_apply` evaluates it at `d g`.
- `exists_sphericalHecke_eigen_of_cornerCharacter`: let `X` be a set of vectors of `L²([G])` and
  `χ` a character of `Corner ν U hU`. Suppose every element `h` acts by `χ h` on every `U`-fixed
  smooth vector of the local-points restriction whose underlying vector lies in `X`. Then every
  spherical Hecke function `a` acts by one scalar `c` on every `GL_{r+1}(O_p)`-fixed smooth vector
  of `canonicalL2LocalAction F r p` lying in `X` (`smoothSphericalHeckeAction`). The scalar is
  `c = haarScalarFactor (d_* sphericalHaar) ν · χ (sphericalCornerTransfer … a)`.

## Proof of `exists_sphericalHecke_eigen_of_cornerCharacter`

The matrix-model restriction is the pullback of the local-points restriction along `d`. The two
restrictions agree definitionally on `g` and `d g`. `Hecke.cornerAction_pullback`
(`Langlands/Representation/Hecke/CornerActionPullback.lean`) applies to `d`, the subgroups
`U` and `sphericalOpenSubgroup`, the measures `sphericalHaar` and `ν`, and the functions `a` and
`h = sphericalCornerTransfer … a`. It writes the spherical action of `a` on `y` as
`haarScalarFactor (d_* sphericalHaar) ν` times the corner action of `h` on the transferred
vector. That vector has the same underlying vector as `y`, so it lies in `X`, and `h` acts on it
by `χ h`.
