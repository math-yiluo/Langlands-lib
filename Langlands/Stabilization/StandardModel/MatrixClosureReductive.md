# Reductivity of the closure scheme

`MatrixClosure.reductive` starts with a complex matrix group $H$ satisfying
`Reductive H` and `neutral H = H`. Its rational point closure in the general
linear group is smooth and affine. Its inclusion has matrix image exactly
$H$ by algebraicity. The equality with the neutral component gives classical
connectedness, hence connectedness of the closure scheme.

`radical` adapts the argument of `QuasiSplitRealization.radical_of_matrices`
to the matrix criterion that tests only connected algebraic subgroups.
For each smooth connected unipotent normal closed subgroup, its composite
embedding into the general linear group is closed. `algebraic_range` passes
from affine points to rational points and uses the polynomial description
of that embedding together with elimination of inverse entries.
`neutral_range` uses classical connectedness of the complex points of a
smooth connected affine group. Normality specializes to complex points,
and unipotence makes every matrix in the image unipotent.

The criterion for $H$ therefore forces the image to be trivial. The closed
embedding is injective on complex points and these points detect containment
in the trivial subgroup scheme because the source is smooth over the
algebraically closed field. This proves triviality of the unipotent radical.
Over $\mathbb C$ pseudo-reductivity then gives connected reductivity.
