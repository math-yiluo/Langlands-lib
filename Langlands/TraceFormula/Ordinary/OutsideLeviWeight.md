# Restriction of a central weight to the dual Levi

The determinant for a weight in the outside product in Arthur, *A stable trace
formula I*, §3, pp. 42–45, accounts for its entire weight space. If several
roots index a single restricted weight, counting its determinant at every index
would introduce a spurious power. This module derives a way to retain unused
indices in a chamber while assigning them the determinant of a zero space.

`Adjoint.onLevi` retains the surjective central character of an `AdjointTest R`
and uses `R.dual` as the ambient group. The normalizer condition follows by
conjugating elements of the kernel of the projection to the Weil group. The
twist and its inverse also preserve this kernel by the twist axioms.

`Adjoint.ad_fixed_on_levi` differentiates a curve in the dual Levi. Conjugation
by a fixed central element preserves the curve pointwise, so it fixes the
velocity. On the specified weight space an element mapping to $-1$ also acts
by negation, forcing the velocity to vanish over $\mathbb C$. This proves
`Adjoint.onLevi_space`.

`Satake.Weight.onLevi` performs this restriction place by place, preserving the
nonzero scale. The Euler polynomial of the resulting zero space is one, and
`Satake.denominator_onLevi` includes the places where the factor is omitted.
`Satake.hasL_onLevi` identifies the resulting product with `PartialL.unitProduct`,
the constant one at that scale. Its finite order follows by presenting it as
$1/1$. The choice of indices representing distinct central weights is separate.
