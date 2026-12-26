# Diagonal defects for the Langlands obstruction

Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2,
pp. 513–515, tests whether the obstruction set contains the identity.
`one_mem_obs_iff_diagonalDefects` expresses that condition by a choice of
transporter and factorization. It is a calculation with the cochains
of `ObstructionClass` and `CriterionCochains`, prior to globalization.

## The condition

For a factorization \(A\) of \(x\) and a class \(z\) of the original
ambient complex, `A.HasDiagonalDefects z` asks for a cycle \(Z\) of that
complex representing \(z\). Write \(W_\sigma,T_Z\) for its last two
coordinates. There must be locally constant geometric cochains
\(d_0,w_0\) and a geometric point \(v_0\) such that

\[
 d_{\sigma,\tau}=\Delta d_0(\sigma,\tau),\qquad
 w_\sigma=W_\sigma\Delta w_0(\sigma),\qquad
 v_1(t)=v(T_Z)\Delta v_0 .
\]

Here \(\Delta\) is diagonal extension, and \(d,w\) must satisfy the
stable and ambient equations of \(A\). The ambient complex has geometric
adelic coefficients. Only the displayed diagonal factors are required
to come from geometric points.

## Refactorization

Suppose \(A\) represents the image of \(z\). By
`diagonalComparison_of_represents`, the three equations hold with
additional factors
\(\sigma(a_\tau)a_\sigma/a_{\sigma\tau}\) in the first and
\(f(a_\sigma)\) in the second, for one locally constant cochain
\(a\) of \(S_{\rm sc}\). The third equation already has the required
form.

Write \(r_\sigma=s_{\rm sc}(a_\sigma)\) in the stable simply connected
cover and \(\pi_I\) for its projection into the enlargement.
`exists_stableTorus_image` uses the two factorizations of this projection
and \(S_1=I_1\cap T_1\) to lift \(\pi_I(r_\sigma)\) to \(S_1\).
Choose such lifts as a function of \(a_\sigma\) to keep them locally
constant. In `exists_adjustment` replace \(k_\sigma\) by
\(k_\sigma r_\sigma\) and multiply \(s_\sigma\) by the inverse lift.
These changes cancel in the discrepancy. The transporter, its factors
\(X,t\), the twisting cochains \(U,z_\sigma\) and the central factor
\(b_\sigma\) stay fixed.

In `stableEquation_adjust` the new conjugate of the Galois translate
of \(k_\tau r_\tau\) is
\(r_\sigma^{-1}(y\,\sigma(r_\tau))r_\sigma\), where \(y\) is the old
conjugate. This is `adjust_stable_conj` from `CriterionStableLift`.
Multiplying on the left by \(k_\sigma r_\sigma\) and on the right by
the image of \(\Delta d_0\) gives \(k_{\sigma\tau}r_{\sigma\tau}\)
by the first comparison equation.

In `residual_adjust` the new ambient conjugator is the old one
multiplied on the left by \(\pi_I(r_\sigma)^{-1}\), since
`commute_stableCover` allows this factor to pass the image of
\(b_\sigma\). In the ambient cover put \(l_\sigma=\mathrm{lift}(r_\sigma)\).
`adjust_ambient_conj` changes the old conjugate \(v\) to
\(l_\sigma^{-1}v l_\sigma\). The first \(l_\sigma^{-1}\) cancels the
change of \(k_\sigma\), and the last \(l_\sigma\) is the torus image
of \(f(a_\sigma)\). This gives `ambientEquation_adjust`.

Thus `exists_hasDiagonalDefects` gives a factorization with the stated
defects at the same transporter and for the same ambient class.
Conversely, taking \(a=1\) in `represents_ambient_iff` shows that any
such factorization represents the ambient image. Applying both directions
under the existential quantifiers in `one_mem_obs_iff` proves the result.
