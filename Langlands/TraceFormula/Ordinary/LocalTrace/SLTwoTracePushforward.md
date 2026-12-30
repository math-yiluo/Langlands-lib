# Additive change of variables for split traces

Let $F$ be a nontrivially normed locally compact ultrametric field with additive
Haar measure $\mu$. Write $p(u)=u+u^{-1}$ and let $S$ be the set of split
traces, including the traces with repeated roots. This set is measurable as
the projection of the sigma-compact zero set of $u^2-zu+1$ in $F^2$.

`traceJacobian` is $J(u)=|(u-u^{-1})u^{-1}|_F$, with the Haar scaling
absolute value of `SLTwoFieldDensity`. At zero the formula uses the field's
total inverse with $0^{-1}=0$. The measure identity `map_traceJacobian` is

$$p_*(J\,d\mu)=2\,\mu|_S.$$

Equivalently, `lintegral_fieldTrace` gives for measurable nonnegative $f$

$$\int_F |u|_F^{-1}|u-u^{-1}|_F f(p(u))\,d\mu(u)
  =2\int_S f(z)\,d\mu(z).$$

For the proof, `fieldTrace_hasStrictDerivAt` identifies the derivative on the
regular eigenvalue domain. At each such point $u$ the derivative is invertible.
The theorem `local_map_restrict_eq_of_hasStrictFDerivAt` supplies a closed ball
on which $p$ is injective and additive Haar pushes forward like multiplication
by the derivative. Shrink the ball so it stays in the regular domain and the
norm of the derivative is constant, using openness of nonzero ultrametric
spheres. Hence $J$ is constant there and cancels the inverse scaling of Haar
measure. Compactness and continuity give a measurable embedding on the ball,
which is also open. Now `map_restrict_eq_smul_of_locally` combines these local
formulas with `card_fieldTrace_fiber`. The finite exceptional set of eigenvalues
and the exceptional traces from `ae_fieldTrace_image` are null. This derives
the factor two from the regular fiber multiplicity.
