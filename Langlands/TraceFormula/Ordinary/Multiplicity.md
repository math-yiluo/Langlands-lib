# Ordinary multiplicity traces

Arthur, *The invariant trace formula II. Global theory*, §4, pp. 516–517,
passes from the regular intertwining terms of (4.3) to the characters
of (4.4). This module computes one isotypic contribution to this passage
in the ordinary case. It concerns a single representation and commuting
unitary before applying the Weyl and determinant factors.

Let `M` be a `UnitaryModel H` with ambient representation $\rho$, irreducible
copy $W$ and point $w_0$. Let $U$ be a unitary on the ambient Hilbert space
commuting with $\rho(H)$. The multiplicity space is realized by the values
$T w_0$ of bounded intertwiners $T$ from $W$ into the ambient representation.
`multiplicityOperator` specializes `TwistedDiscrete.twistedMultiplicityOperator`
to trivial twisting character, identity automorphism and identity on $W$.
`multiplicityOperator_apply` proves that the operator takes $T w_0$ to
$U T w_0$ by undoing and reapplying evaluation at the unit vector.
`multiplicityTrace` is its operator trace.

For a continuous compactly supported test $f$, `ambient` is $\rho(f)$ and
`isotypicOperator` is the compression of $\rho(f) U$ to the isotypic part
of $W$. `isotypicTrace_eq` assumes this compression is trace class and proves
traceability of the unitary class $\pi$ of $W$ together with

$$
\operatorname{tr}((\rho(f)U)_{[W]})=
\operatorname{tr}(U_{\mathrm{mult}})\,\operatorname{tr}\pi(f).
$$

The proof uses `SelectedTrace.action_bicommutant` for the integrated action,
then `TwistedDiscrete.fixedIsotypicTrace` and the invariance of the character
on passing to the class of a model. If $\pi(f)\ne 0$ as an operator,
`multiplicityOperator_traceClass` proves traceability of the second operator
on the multiplicity space from the same compression hypothesis. For zero
$\pi(f)$ the product vanishes independently of that trace. No claim of
unconditional traceability of $U_{\mathrm{mult}}$ is made here.

When $U$ is the identity, `multiplicityTrace_refl` and `mainTrace_eq`
replace the coefficient by `Module.finrank` of the multiplicity space.
This is the ordinary dimension at finite multiplicity. In infinite dimension
the identity trace and `finrank` both take the formal value zero, so the
algebraic identity alone does not imply finite multiplicity.
