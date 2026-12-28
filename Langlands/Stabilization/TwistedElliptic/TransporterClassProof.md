# Existence and independence of the class of a transporter

`transporterClassStatement` proves `TransporterClassStatement` from
`ObstructionClass`. The construction is the transporter calculation in
J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, IV.2,
pp. 513–514.

Fix a transporter \(x\) for a special point. The proof applies
`TransporterConcrete.transporterClassStatement_of_statements` to seven
geometric results. They enter the argument in three places.

1. **Existence of a factorization.** `geometricCoverFactorization` splits
   each value of the inner twisting cochain into a cover point and a
   central point. `enlargementAdelicFactorization` splits \(x\) and the
   stable part of the transporter discrepancy into cover and torus points.
   Choosing the factors as functions of the values preserves local
   constancy of the cochains.
2. **The two defect equations.** `enlargementToralLift` gives local lifts
   of torus points. `enlargementCoverKernel` makes the resulting
   conjugations independent of the lifts and permits descent.
   `enlargementStablePreimage` identifies the stable torus preimage,
   and `enlargementCentre` controls the central factors.
   `coverGaloisContinuity` gives local constancy of the Galois orbits on
   the two covers. With these facts, `TransporterClassConcrete` realizes
   the hypotheses of the abstract computation in `TransporterClassAlgebra`.
3. **The common class.** In that computation each factorization admits
   solutions of the two equations. Uniqueness gives local constancy for
   every solution, and the identities for the defects give a total
   cocycle after passage to adelic classes. Changing the factorization
   multiplies this cocycle by a total coboundary. Thus each factorization
   represents exactly the same element of `R.ClassH0`. Existence of a
   factorization ensures that this element is unique.
