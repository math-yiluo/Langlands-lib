# Local Haar measures for cyclic trace comparison

`CyclicTraceLocalHaarStatement` extends any two prescribed families of infinite Haar
measures to `CyclicLocalHaarData`. The lower finite measure is normalized on the actual
integral subgroup. The upper finite measure is the product of the corresponding normalized
Haar measures over the places above the base place, transported through the completed
tensor coordinates.

`finiteIntegralHaar` uses `normalizedCompactOpenHaar`. The map equation
`finiteWeilProductHaar_map` identifies the upper measure in the matrix coordinates
`finiteTensorGLCoordinates`. The integral-subgroup comparison
`mem_integralSubgroup_localIntegers_iff` identifies the preimage of the upper integral
subgroup with the product of the integral subgroups of the completions. Evaluating the
product measure on this set gives mass one, as recorded in `finiteWeilProductHaar_self`.
