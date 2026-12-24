# Finite hyperplane cuts and the relative Euler identity

Import `Langlands.Topology.Polyhedral.Subdivision`. In namespace
`Langlands.Topology.Polyhedral`, `SubdivisionStatement` states the following
three assertions for the finite geometric complexes of `Basic` in any
finite-dimensional real normed vector space.

1. For a finite set of real affine forms there is a subdivision whose open
   cells are exactly the nonempty intersections of old open cells with sign
   conditions on the forms.
2. Two complexes with the same support have such a subdivision in common,
   for the **same** finite family of affine forms on both sides.
3. For every subdivision `h : Refines L K` and every `F : K.Face`,
   $$\sum_{C\in L,\;h.\mathrm{carrier}(C)=F}(-1)^{\dim C}=(-1)^{\dim F}.$$
   The sum is in the integers. The exponent is the dimension of the direction
   space of the closed cell. A point has exponent zero. There is no ambient
   full-dimension assumption.

`Side.stratum` uses the negative half-line, the singleton zero and the positive
half-line. As these partition the line, `SameSigns H x y` tests equality of
all signs by requiring each sign at `x` also at `y`. In `Refines.ByCuts` the
condition on every `x` of a new open cell identifies that cell with the whole
sign piece through `x` inside its carrier. The support and open-face partition
properties ensure that every nonempty piece occurs. A constant form or a form
vanishing identically on one face is permitted. `Refines.Balanced` is the
third assertion for a fixed subdivision. This file states the proposition.

## Mathematical origin

This internal formulation uses `Complex.Face.dim` and `Refines.carrier` from
`Langlands.Topology.Polyhedral.Basic`. Its geometric motivation is the
additivity of the alternating dimension sign under cutting an open convex
cell. In a transverse cut the two open sides have dimension $d$ and the open
section has dimension $d-1$, giving $2(-1)^d+(-1)^{d-1}=(-1)^d$. A cut with
only one nonempty sign leaves the cell intact. The common refinement statement
is formulated so the same additivity, summed over carrier fibres, can compare
a subdivision with its original complex.
