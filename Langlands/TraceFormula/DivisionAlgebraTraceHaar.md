# Local Haar measures for the matching spectral expansions

`matrixTraceHaar` pushes the normalized local Haar measure on the affine points
of `GL` to the matrix completion model used for matching. `divisionTraceHaar`
pulls back the two matching Haar measures at the division places and the
normalized matrix measures at the split places.

Outside the exceptional set, the two local subgroups correspond to the
same spherical subgroup. `sphericalChart` identifies their Hecke corners
with the spherical corner using these measures, and
`pullback_sphericalMatrixTest` checks that the split matrix factor in the
matching test is the corresponding corner function.
