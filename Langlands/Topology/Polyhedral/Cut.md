# The geometric subdivision by one affine form

`Langlands.Topology.Polyhedral.Cut` defines `Complex.cut K f` for a real
affine form `f` and proves `Complex.cut_refines` and `Complex.cut_balanced`.
Names are relative to `Langlands.Topology.Polyhedral`. This construction is
the single-form case underlying `SubdivisionStatement` in `Subdivision`.
It is derived directly from the closed cells and relative-interior criterion
in `Basic`.

## The cells

For `s : Side`, `s.block` is the closed half-line or singleton corresponding
to `s.stratum`. The new closed cells are precisely the sets
$$F\cap f^{-1}(s.\mathrm{block})$$
for which the old relative interior meets the prescribed open sign stratum
(`Face.Meets`). This test omits empty pieces and contacts confined to the
boundary of the old cell. The old boundary faces participate separately.

`Face.Meets.interior` identifies the relative interior of a retained piece
with the old open region intersected with the sign condition. For one
inclusion, extend the ray from a witness of the sign condition through the
new interior point. The open segment stays in the old relative interior and
keeps the strict sign or the equality. Conversely, extend from some relative
interior point of the new piece through the given old interior point with the
specified sign. The ray stays in the piece for a short continuation, by
relative openness in the old cell and either continuity of a strict inequality
or affinity on the zero hyperplane. The open-segment property in the new
piece gives the assertion.

The closed pieces are compact and convex. Extremality of intersections
follows by projecting an open segment both to the original complex and to
the real line (`Side.extreme`). Each point lies in its original open face
and has one sign. The interior description thus proves coverage, equality of
supports and the carrier description (`cut_carrier`).

## The signed sum

`Face.Meets.direction` perturbs a point in an allowed direction inside the
old affine span. Every direction is allowed for a strict sign. For the zero
sign the direction space is precisely the intersection with the kernel of
the linear part (`span_wall`). If a positive point also exists, the linear
part on the old direction space is surjective, so rank-nullity gives a drop
of one (`dim_wall`).

`Face.cut_cases` proves the dichotomy on the old relative interior. Opposite
signs give a zero by connectedness. If a point of strict sign and a zero
occur, extend the segment through the zero and move partway towards the
extended endpoint to obtain the other strict sign in the relative interior.
Thus either all points have the same sign or all three signs occur.

`Face.sum_pieces` reindexes the carrier fibre by the signs actually met. In
the single-sign case the interior identity and density give equality of the
closed piece with the old cell. This includes a point and a cell contained
in the wall. With three signs, `cut_balanced` combines two copies of
$(-1)^d$ with one copy of $(-1)^{d-1}$. All dimensions are intrinsic.
