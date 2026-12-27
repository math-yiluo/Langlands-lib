# Minimal sections along a line of coroot coordinates

`minimalHeightFamily` takes an adelic function $\psi$, an affine line $b+t v$
in relative coroot coordinates for the minimal parabolic, and automorphy of the
sections at the corresponding heights. It returns a family in `inducingForms`
for `InducingParabolic.ofStandard`.

The construction uses two internal observations.

* For any parabolic index, `heightSection_equivariant` proves split covariance
  without assuming automorphy of $\psi$. If the translating point for $xg$ is
  $y$, the translating point for $g$ is $yx$ by additivity of the parabolic
  height. The factors in the normalized action then differ by $x^{\rho_P}$.
* At the minimal index, the norm-one Levi rational quotient is compact. An
  automorphic section is continuous and invariant under the parabolic quotient
  subgroup. `integrable_normOneLeviSquare_bot` therefore gives integrability of
  the absolute square on the norm-one slice. With split covariance the norm-one
  criterion in `AdelicSquareIntegrableInducedNormOne` proves membership in the
  inducing submodule. Alternatively a finite height expansion in square-integrable
  inducing forms supplies automorphy by `heightSection_automorphic_of_expansion`.

`minimalHeightFamily_boundary` gives the pointwise formula with the square root
of the relative split density. `minimalHeightFamily_right` preserves periods in
the given compact. `minimalHeightFamily_radial` assumes in addition that the
original $\psi$ is automorphic on the parabolic quotient and that the intersections
of the compact with the standard Levis are maximal compact. Applying the
parabolic exponent theorem along the line yields common distinct rates and a
degree bound. The assumptions on the original function and its sections are
separate. The module gives no differential equation for the family.
