# Transferring the two defects

`rationalFactorReduction` proves the implication in `AlignedFactorization`.
Assume its geometric hypotheses and take a factorization of a representative
of the given adelic coset. The product hypothesis supplies a factorization
of a corresponding special point. The proof computes the two new defects
on this factorization.

For the stable defect at \((\sigma,\tau)\), multiply the image under \(a\)
of the old defect by the stable commutator on the input \(s_\tau\) and by
the diagonal stable defect at the base point. The stable conjugation and
cover factor formulas from `Product` allow `stable_change` to verify the
equation. For the ambient defect at \(\sigma\), use the image under \(b\),
the ambient commutator on \(t\) and the diagonal ambient defect. The two
terms on the left of the ambient equation contain actions of the same
toral factor. Combining those actions by multiplicativity puts the
equation in the form proved by `ambient_change`.

The two `Equation_of_twist` lemmas use the graph property of lifted
conjugation to supply the witnesses in `StableEquation` and
`AmbientEquation`. Projection removes the two diagonal factors. The
remaining factors have the required classes by `Induces` and
`Commutators`. With the quotient identity from `Product`, these are
the hypotheses of `Transfers.of_defects`. This calculation uses only the
defect equations of the original factorization, so the additional cycle
hypothesis in `RationalFactorTransferStatement` is unnecessary here.
