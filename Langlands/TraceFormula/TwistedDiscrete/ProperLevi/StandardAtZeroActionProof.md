# Equivariance of the standard operator at zero

`standardAtZeroAction` proves [the action statement](StandardAtZeroAction.md)
for the global factor $M_{P\mid u.P}(0)$ in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205. In that application the source is $X=u.P$ and the target
is $Y=P$. The proof works for any compatible pair $X,Y$ with the same
embedded Levi. Let $T$ be the given unitary satisfying `IsStandardAtZero`.
The two actions are strongly continuous and preserve norms. At zero
they act by right translation on classes of square-integrable inducing
forms, including residual forms.

## Representatives of averages

Use a left-finite test function $\phi$ on $G(\mathbb A)$ with the Haar
measure used for normalized convolution. Each weighted orbit is continuous
and compactly supported. If a square-integrable inducing form $v$
represents $x$, then the integral $\int \phi(y)\rho_X(y)x\,dy$ has
representative

$$
g\longmapsto\int \phi(y)v(gy)\,dy.
$$

Indeed, the inclusion into the ambient $L^2$ commutes with the Bochner
integral. The restricted integrand on the product with the compact group
and the rational Levi quotient is continuous by rational invariance and
descent to the quotient. The right action identifies each fibre with
the weighted translate almost everywhere for the restriction measure
of $X$. The Fubini lemma `coeFn_integral_l2_ae_eq` gives the claimed
representative for this measure. The same argument works with
the measure of $Y$. For a finite sum of forms, `Represents.eq_sum`
first recovers a sum of Hilbert vectors using square integrability.
Linearity of each translation and of convolution then gives the formula
term by term. No individual translate needs to be compact finite.

## Comparing the two averages

Choose a regular expansion of the standard family on $v$ by
`Compatible.expansion`. At zero it represents $Tx$ by the defining
agreement. `normalizedConvolutionFiniteSpan_of_imaginarySpan` applied
to `normalizedConvolutionImaginarySpan` provides finite convolution
expansions for $v$ and for each form in the target expansion. Expand
the standard family also on every source form in the convolution of
$v$. At imaginary parameter zero the equality of the two resulting sums
is exactly `continuedIntertwining_integral_translate` for the identity
on the common Levi. This proves

$$
T\int \phi(y)\rho_X(y)x\,dy
=\int \phi(y)\rho_Y(y)Tx\,dy
$$

by equality of representatives in the target $L^2$.

## From averages to translations

For $f(y)=T\rho_X(y)x-\rho_Y(y)Tx$, the weighted averages vanish.
For any fixed $g$, apply `eq_zero_of_forall_leftFiniteTestFunction`
to the continuous function $y\mapsto\langle f(y),f(g)\rangle$.
Conjugate linearity in the first argument supplies the conjugate of
the test function in the pairing. Evaluating at $g$ gives $f(g)=0$.
Both actions at $g$ are bounded linear maps by norm preservation,
so `ext_on_forms` gives the identity on the whole completion.
In fact `IsStandardAtZero.intertwine` gives this identity for every
bounded complex linear map with the prescribed agreement. For the
given unitary this is `IsIntertwiner`. Twisting both actions by a
character $\xi$ multiplies both sides at $g$ by $\xi(g)$, since
$T$ is complex linear. This step requires no continuity of $\xi$.
