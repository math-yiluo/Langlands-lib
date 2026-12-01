# Common integral levels at the split places

The rational basis has finitely many multiplication coordinates. The regular-trace
dual basis has finitely many coordinates in the same basis. Every one of these
scalars is integral at almost all finite places. Remove the places where integrality
fails and the two designated places. For every other place, `integralSplitChart`
changes a split matrix chart so that integrality of matrix entries is equivalent
to integrality of the basis coordinates.

`exists_compatibleSplitLevels` pulls the integral matrix subgroup back through the
adjusted chart. Testing both a unit and its inverse is equivalent to testing the
coordinates of the two matrices. These levels are compact and open in the actual
local topology. At the finitely many exceptional places the construction uses the
integral level of a fixed closed linear embedding. The criterion in tensor-unit
coordinates gives uniform integrality and shows that each adelic point meets the
levels at almost every finite place.

`divisionRing_of_divisionChart` transports the domain property from a division
scalar extension along the injective scalar inclusion. A finite-dimensional domain
over a field is a division ring with its original ring operations.
