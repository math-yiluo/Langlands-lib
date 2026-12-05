# Character twists of a multiplicity-one Hilbert sum

In the weighted trace comparison of Henniart–Herb, *Automorphic induction for
GL(n)*, §7.7 and §8.10, the character multiplier on the cuspidal spectrum
permutes the irreducible summands. Consequently only fixed summands
contribute to the diagonal trace expansion.

`hilbertSumCharacterTwistPermutation` proves the permutation for a unitary
operator satisfying the character intertwining equation on a multiplicity-one
Hilbert sum. It extends the original action to the product with the unit
circle by scalar multiplication. This preserves the invariant subspaces, their
irreducibility and their unitary equivalences. The character intertwining
operator then intertwines the extended action with its pullback by the
product group automorphism `(g, z) ↦ (g, z · ω(g))`. Applying
`hilbertSumTwistPermutation` yields the claimed permutation and identifies
the image of each summand.
