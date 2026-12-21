# Continuing an integral comparison to zero

`InducingParabolic.expansion_zero_of_integral_sum` treats one source
expansion and finitely many comparison expansions with possibly different
lengths and holomorphy domains. The comparison uses a complex linear
isomorphism \(e\) of parameter spaces. In a sufficiently regular chamber,
assume the operators agree with the expansions at the chosen points and
the integrals satisfy
\[
 z I_X(v,s,x)=\sum_i \exp(\ell_i(e s)) I_Y(u_i,e s,y).
\]
Such exponential weights allow for a finite decomposition by differences
of Iwasawa heights, as in `AdelicEisensteinFamilyCompactChange`.
The lemma proves equality of the resulting sums of expansion values at
zero. It assumes the integral comparison and the common convergence region.

First `integral_eq_twisted_sum` uses
`IsIwasawaCompact.parameterTwist_intertwiningOperator` to recover each
integral by multiplying the expansion by the target height power.
The logarithm in that exponential is a complex linear form in the source
parameter because both the Weyl parameter map and the pairing at a fixed
height are linear.

`meromorphic_twisted_sum` uses the scalar finite sum lemma of
`MainTermOrigin` and `IsMeromorphicInCoordinatesOn.mul_exp`. The same
exponential lemma absorbs each \(\ell_i\), and `comp_linearEquiv`
pulls the comparison terms back along \(e\). Finite intersections give
a common open dense domain in coordinates, including for empty sums.
The assumed chamber equality now gives equality on the common domain by
`ParabolicRootPresentation.eqOn_of_regularParameter`. Every expansion
domain contains zero since it contains the imaginary axis. Evaluating
there removes the height powers and the additional weights, all of which
equal one.
