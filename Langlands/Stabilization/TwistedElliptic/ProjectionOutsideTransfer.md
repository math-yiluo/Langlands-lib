# Transferring an outside slice through a commutative square

To compare projections, the outside box of a subgroup $S$ may be identified
with a box in the adelic image of a closed inclusion $i:I\to P$.
`OutsideEquiv.pullSubgroup` sends a subgroup $C$ of the outside part of
$S$ through this identification and takes its preimage in the outside
factor of $I$. This is the subgroup that appears when a box in the
ambient group is measured on $I$.

`outside_adelicImage_lift` lifts an outside point of the image to an
outside point of $I$. An adelic lift exists by membership in the image.
At each exceptional place its component maps to the identity, so the
monomorphism property forces that component to be the identity.

Given an analogous identification for a second inclusion $j:J\to Q$,
suppose the projections on outside points and on $I\to J$ agree after
these identifications. `pullSubgroup_image` proves that taking the
preimage in this way commutes with taking the projected subgroup. One
inclusion follows by applying the square to an element of the subgroup.
For the other, lift the source image point as above and use injectivity
of $j$ to identify its projection with the prescribed point of $J$.

If the source identification also intertwines two maps from the same
kernel group, `pullSubgroup_kernel` gives equality of the inverse images
on outside kernel points. This follows by injectivity of the identification
and the membership criterion `mem_pullSubgroup`. Together these identities
allow `hasSlice_subgroup` to use the original slice for the second projection.

For two identifications outside the same finite set,
[`OutsideEquiv.trans`](TraceDensityCommonTarget.md) composes the equivalences
and their support equalities.
