# Unramified spherical tests on the completion groups

`finiteSphericalTest` and `finiteTowerSphericalTest` read spherical Hecke
functions as Schwartz–Bruhat functions in the actual completion topologies.
Their values are unchanged. The tower form uses the residue-prime index of
the base place.

`localUnramifiedSphericalTests` establishes concordance for these actual
upper factors and the lower product of their Satake transfers, assuming the
field fundamental lemma. It first identifies the normalized lower measure
with spherical Haar measure in the canonical p-adic model, since both give
the integral subgroup mass one. It applies
`localUnramifiedSphericalConcordance` in that model and transports the result
through the equality of the canonical and completion topologies.
