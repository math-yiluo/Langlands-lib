# Finite interpolation at the inverse images of one inducing class

The theorem `weylIsolation` proves `WeylIsolationStatement` of `RGroupWeylIsolation`. It uses the evaluations `packetSummand_at` and `packetSummand_off` of the extended comparison sections from `RGroupWeylPacketProof`: the summand of a lift is its normalized smooth comparison at the target orbit and zero at every other orbit.

For a lift $n$ suppose the conjugate of a representative $B$ is equivalent to the specified $A$. In `summand_eval`, the isomorphism first gives equality of discrete-series classes and hence of the target orbit with the original orbit. Coherence of `packetSummand` then gives its value at $A$ by transport from the conjugate of $B$. At this conjugate the value is given by `packetSummand_at` and `smoothComparison_apply` applied to $v(B)$.

For each lift, `finite_constraints` needs at most one vanishing condition on $v$.

* If $n$ fixes the class of $A$, use $B=A$ and the chosen equivalence. No vanishing condition is needed.
* If $n$ carries the source orbit to a different orbit, the term already vanishes there by extension by zero.
* In the remaining case, recenter $A$ in the conjugate orbit and use `conjugateRepresentative_cover` to obtain $B$ whose conjugate is equivalent to $A$. If $B$ and $A$ were equivalent, conjugating the equivalence and composing would contradict the failure to stabilize the class. Thus we may impose $v(B)=0$. The evaluation formula gives zero at $A$.

Finally `weylIsolation` takes the finite union of these constraints. The finite-index valuation hypothesis gives a finite discrete-series stabilizer and hence a finite unitary self-twist group. `exists_productInducedSmoothOrbitSection_finiteClasses` now gives a coherent smooth section with the prescribed value and all the required zeros. Applying the individual equalities and summing proves the stated evaluation of `packetSection`.
