# Special projection measures from local slices

## Local statement

`SpecialProjectionLocalSlicesStatement` is a geometric input to the common
projection argument. Over any number field, take a connected reductive group,
a twist and a twisted inner form, enlargements $P,Q$ at points identified by
$y$, inner models $Y,Z$, an inner projection $f$, related sections and
representatives $x,z$ of them. For each comparison $c$ of the rational images,
the statement asks for matched representations of the two inner models and
their ambient groups, of respective degrees $n,m$, working simultaneously at
every place. At each place the data `c.LocalSlices` of `SpecialProjectionSlices`
must exist. These include the source and target trace ratios $a_p,b_p$, the
ratio $a_p/b_p$ from the target rational subgroup to the comparison image,
and local projection slices using the same neighborhood in the torus for
all sufficiently small positive radii, with compact closure.

The module states this input and proves its sufficiency together with the
connected Tamagawa, connected trace product, central integration, inner
transport test and density, and projection comparison statements. These
hypotheses are explicit in `specialEnlargementProjection_of_local`.

## Reduction

For the rational projection, [`CentralSequence.isOpenMap`](EnlargementIndependenceReductionProof.md)
gives openness on adeles using the smooth, geometrically connected torus kernel.
Choose compact identity neighborhoods independently in the ambient groups
for the inner projection and the rational projection to $c.J$. With $s$
sufficiently large, `ProjectionEventualSlice` gives the desired outside slices
for both maps. At the places of $s$, use the given local slices. The two
constructions `inner_boxes` and `rational_boxes` apply `fiberBox_of_slices`
to these factors. Measurability comes from the eventual sigma compactness
of the local chart tubes and compactness of the outside cuts. Both formulas
use the very same torus rectangle.

Write $n,n'$ for the inner box masses, $d,d'$ for the corresponding rational
masses and $j$ for the mass on the rational comparison image. Central fiber
integration gives $d=wj$ with $w$ the torus rectangle mass. For all large $s$,
the transport hypotheses give limiting ratios $n/d$ and $n'/d'$ equal to the
products of $a_p$ and $b_p$ over $s$. The two target rational groups have
equivalent geometric character modules by inner descent. Thus
`Cut.connected_limits` compares $d'/j$ with the product of $a_p/b_p$ times a
factor tending to one as $s$ grows. Applying `tendsto_cut_cancel` proves
$wn'/n\to 1$ in the iterated limit, first shrinking the radius to zero from
above, then enlarging $s$.

`specialProjectionKernel_of_local` applies `sameKernel_of_fiberTest` with
these boxes and this limit. Central integration for the ambient projection
uses the same torus measure. Finally `specialCommonEnlargement` supplies the
third enlargement, and `specialEnlargementProjection_of_kernel` applies the
kernel identity to both projections with a single pair of measures upstairs.
