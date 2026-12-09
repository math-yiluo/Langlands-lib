# Transport of local cyclic induction tests at a unique upper place

Let `L/K` be a finite extension of number fields in a common universe
and let `w` be the only place above the finite place `v`.
`finiteTensorUniqueMatrixEquiv` is the group isomorphism from matrices
over the completed tensor algebra to matrices over the completion at
`w`. It evaluates the canonical tensor coordinate at `w`. It carries
`finiteWeilProductHaar` to `finiteIntegralHaar`, and carries the tensor
restriction embedding to the restriction embedding in the completed
global basis.

`CyclicInductionUniquePlaceTensorMatchingStatement` uses a Galois
extension and its given automorphism. It pairs the completed global
basis with the circle-valued local component of the unitary Hecke
character and the completed value of the global transfer scalar.
With these parameters, field-level matching implies weighted
matching for the adelic cyclic transfer factor after pulling the
upper test and measure back to the tensor algebra. The lower test
and measure use the original completion coordinates.

## Proof and provenance

The Haar pushforward is evaluation at the only index of the product
measure, so there are no other measure factors. The basis at the
upper completion is the image of the scalar-extended basis under
the tensor isomorphism. The basis coordinate formula therefore
identifies restriction matrices before and after the change of
coordinates.

`cyclicInductionMatchingRingEquiv` transports the orbital-integral
identity through the identity on the lower field and the tensor
isomorphism on the upper side. The isomorphism intertwines the
global tensor automorphism and the completed automorphism. The
absolute value in the adelic factor is the residue-normalized
absolute value by `cyclicInductionPlaceAbs_eq_finiteCompletionResidueAbs`.
The same expression for the transfer factor
applies in the field and tensor coordinates. This is the
coordinate form of the matching of Henniart–Herb, *Automorphic
Induction for GL(n)* (1995), §3.6, for the local factors of the
adelic matching in §7.7.
