# Diagonal cochains in the Langlands criterion

In Labesse, *Stable twisted trace formula, elliptic terms* (2004),
§IV.2, pp. 513–515, the Langlands obstruction is a set in a cokernel.
`Enlargement.one_mem_obs_iff_diagonal` gives an equivalent test for
membership of \(1\) using equations on geometric adeles. It is a
cochain calculation derived from `TotalZero`, `AdelicCohomology` and
`ObstructionClass`. The calculation precedes the arithmetic argument
that produces a global prenorm.

## The equations

Write \(B=\overline F\otimes_F\mathbb A_F\) and \(\Delta\) for the
diagonal on points over \(\overline F\). Fix a transporter factorization
\(A\) and an ambient class \(z\). Let \(t\) be the toral coordinate of
\(A\) in the enlargement. `Enlargement.Factorization.DiagonalComparison`
requires locally constant defects \(d,w\) satisfying `StableEquation`
and `AmbientEquation` for \(A\). It asks for an ambient cycle
\(Z=(1,W,T_0)\) representing **the given \(z\)**, a locally constant
cochain \(a\colon\operatorname{Gal}(\overline F/F)\to S_{\mathrm{sc}}(B)\),
and geometric factors satisfying
\[
\begin{aligned}
d_{\sigma,\tau}
 &= \sigma(a_\tau)a_\sigma a_{\sigma\tau}^{-1}
    \,\Delta(d^0_{\sigma,\tau}),\\
w_\sigma
 &= W_\sigma f(a_\sigma)\,\Delta(w^0_\sigma),\\
v_1(t)
 &= v(T_0)\,\Delta(v^0).
\end{aligned}
\]
Here \(d^0,w^0\) are locally constant cochains with values in
\(S_{\mathrm{sc}}(\overline F),T_{\mathrm{sc}}(\overline F)\),
respectively, and \(v^0\in V(\overline F)\). The differential \(f\)
is the map of simply connected tori. The maps \(v_1,v\) take the
enlarged and original tori to the same quotient \(V\).

## Proof

`TorusResolution.classOf_eq_ambient_iff` first compares cycles in
adelic-class coefficients. If the two classes agree, the ratio of
their cycles is the boundary of a pair \((\bar a,\bar b)\). Lift
\(\bar a\) by choosing a representative for each value, so the lift
\(a\) stays locally constant. Choose a lift \(b\in T_{\mathrm{sc}}(B)\)
of \(\bar b\). The differential is multiplicative, and the boundary
of \((1,b)\) already comes from a boundary for the original ambient
complex. Multiplying the ambient representative by this boundary
preserves \(z\) and leaves only the boundary of \((a,1)\) in the
relative calculation. Conversely that boundary projects to a boundary,
giving equality of the two classes.

`TorusResolution.comparisonCycle` multiplies the image of the adjusted
ambient cycle by the boundary of \((a,1)\) over \(B\). Discreteness of
the actions from `adelicCoefficient` makes these boundaries continuous
cycles. The three coordinates of the product are the factors preceding
\(\Delta\) in the display. Equality after projection means each ratio
is diagonal. For the first two coordinates a geometric preimage may be
chosen as a function of the ratio, which proves local constancy.

In the other direction, projecting the three equations removes the
geometric factors. This proves that the triple computed from \(A\) is
a cycle, being the projection of `comparisonCycle`, and gives its class.
Thus `Enlargement.Factorization.represents_ambient_iff` holds for each
fixed \(A,z\). Applying `Enlargement.one_mem_obs_iff` from
`CriterionReduction` now yields the stated test with an existential
choice of transporter, factorization and ambient class.
