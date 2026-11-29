# Regular matching for pure finite tensors

`RegularMatchedFiniteTensorStatement` starts with a σ-regularly supported test in the
local scalar extension and a linear functional that detects it. It gives a concordant pair
with a pure upper tensor in the actual completion coordinates, a regularly supported lower
factor, and a nonzero value of the functional on the upper tensor.

The proof pulls the upper test and functional into the completed matrix product and applies
`schwartzBruhatLocalizedTensor`. The smaller support preserves σ-regularity. The first clause
of `regularTransfer` then gives the lower factor. For an irreducible admissible local
representation with a σ-intertwiner,
`exists_regularMatchedFiniteTensor_twistedDistribution_ne_zero` applies this construction
assuming `TwistedTraceRegularNonvanishingStatement`. This argument applies to all finite
places, including split places.

If there is a single place above the base place, the completed matrix product has one
factor. `exists_finiteWeilProductTest_eq_of_unique` realizes every upper test as a pure
product at such a place. In particular this operation preserves the original test and its
support. `upperFiniteTestFamily` assembles the chosen factors at all finite base places
of a common level into the family used by the adelic tensor. The formula for
`finiteWeilLocalTensorTest` recovers each original product from this family.
