# Inert spherical matching in the completed tensor algebra

`CyclicInductionInertSphericalTensorMatchingStatement` uses a finite cyclic
Galois extension `L/K` of number fields in a common universe, with cyclic
automorphism `σ` of degree `l + 1`. It takes a finite place `v` with one
place `w` above it. The upper rank is `m + 1`, and the lower rank is
`(m + 1) * (l + 1)`. It assumes the cyclic induction fundamental lemma,
ramification index one, and residue characteristic above the lower
rank. The completed basis must detect integrality by its coordinates.
The nonzero transfer-factor scalar must satisfy the sign equation and
its image and inverse must be integral at `w`.

The result gives an algebra homomorphism `A` from the lower spherical
Hecke algebra to the canonical upper spherical Hecke algebra at `w`.
For every lower spherical test `φ`, the upper function on the completed
tensor algebra is `A φ` evaluated at the matrix coordinate at `w`. It
matches `φ` for the determinant weight from the unitary norm-kernel
Hecke character and the adelic transfer factor. The measures are
`finiteIntegralHaar` on the lower group and `finiteWeilProductHaar` on the
upper group. Given lower and upper Satake characters `ω` and `η`,
`η.comp A = ω` if the lower Euler denominator is the upper Euler
denominator with its variable raised to the power `l + 1`.

## Proof and provenance

`cyclicInductionInertSphericalInsertion` gives the map and its Satake
identity, together with matching in the local field models. The
circle-valued component of the Hecke character has the local norm group
as its kernel by `HeckeCharacter.finiteComponent_ker_eq_localNorm`.
At a finite place the absolute value in `cyclicInductionPlaceFactor`
agrees with the residue-normalized absolute value of the completion by
the valuation formulas for both absolute values.

The lower matrix map uses the identity on the coefficient field. Its
Haar pushforward is the canonical spherical Haar measure because the
local integral subgroup is the spherical subgroup. The upper matrix
map is induced by `tensorUniqueCompletion`, which intertwines the
completed automorphisms. A matrix lies in the preimage of the upper
spherical subgroup exactly when it is integral in the completed tensor
algebra. Here `mem_integralSubgroup_localIntegers_iff` tests integrality
at all the upper completions and there is only one. The pushforward is
therefore the Haar measure of mass one on the upper spherical subgroup.

`cyclicInductionMatchingRingEquiv` transports the matching relation
through these maps. The transported basis is the global basis after
scalar extension and passage to the unique completion. The Satake
identity is the one supplied by the inert insertion. This is the inert
spherical operation of Henniart–Herb, *Automorphic Induction for GL(n)*
(1995), §7.8, p. 170, expressed with the actual tensor coordinate and
Haar measures used in the global transfer factor.
