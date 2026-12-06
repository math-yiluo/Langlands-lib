# A cuspidal summand detected at the prescribed places

`CyclicInductionAuxiliaryGlobalSummandStatement` assumes a number field
with compact additive adèle quotient and a tensor test on
\(\mathrm{GL}_{r+1}\) whose operator on the positive scalar quotient is
trace class with cuspidal image and nonzero trace. In particular it applies
to the upper tensor test of `CyclicInductionAuxiliaryGlobalTestStatement`
under the compactness assumption. One cuspidal representation with
unitary central character and irreducible admissible finite local
components then has nonzero character distribution on every finite factor
prescribed in the tensor, for a Haar measure at each place.

Use `exists_irreducibleSummand_compressedTrace_ne_zero` to choose a single
irreducible Hilbert summand whose compression has nonzero trace. Realize
that summand by cuspidal forms and take a presentation with irreducible
admissible components. For any prescribed place, remove its factor from
the product defining the tensor. The remaining exterior factor is invariant
under right insertion at that place. Apply
`GlobalizationIdentification.exists_distribution_ne_zero_of_compressedTrace`
to the same summand with this factorization. This implements the passage
from a nonzero global cuspidal trace to one cuspidal representation with
nonzero traces at the prescribed places in Henniart–Herb, §8.7 (p. 175).
