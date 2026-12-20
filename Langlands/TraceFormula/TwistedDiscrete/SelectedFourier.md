# Shifts and the Fourier coefficient of a discrete trace

The conventions come from Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, p. 1206. The calculation below derives the integral and class expansion under explicit convergence hypotheses. It uses the same selected isotypic parts throughout and moves the parameter into the test.

## Character shift

With a chosen point on the twisted space, `shift χ z f` is the function \(g\mapsto z\chi(g)f(g)\). The character \(\chi\) is unitary and \(z\) is a complex scalar. Shifts compose by multiplication. They preserve integrability for almost everywhere strongly measurable characters and preserve left \(K\)-invariance when \(\chi|_K=1\). For a group height \(b\) valued in an additive commutative monoid \(A\), written multiplicatively in Lean, and a real additive functional \(p\), `heightCharacter` gives \(\chi(g)=\exp(i p(b(g)))\). If the chosen point has height \(x_0\), `shift_height` gives the factor \(\exp(i p(x_0+b(g)))\) with \(z=\exp(i p(x_0))\). `shift_height_add` verifies addition of parameters and `shift_height_zero` recovers the test at the zero functional.

For a norm-preserving representation with measurable orbits in the almost everywhere strong sense, `action_shift` gives
\[
  \rho(\operatorname{shift}(\chi,z,f))U v
   = z\int f(g)\chi(g)\rho(g)U v\,d\mu(g).
\]
The character thus acts on the group factor of the representation. `normalize` proves that replacing \(z\) with \(dz\) multiplies the compressed trace by \(d\) and preserves trace class. This allows the inverse absolute central determinant to be supplied as \(d\) and absorbed in the test, independently of the phase of the chosen point.

## Class sum and separation

For parameter \(l\), let \(T(l)\) be `traceAt`, the trace on the full selected subspace for the shifted test. Write \(F_E(l)\) for `seriesTerm`, the corresponding trace on the \(K\)-fixed vectors of a selected class \(E\) stabilized by \(U\). Assume left Haar invariance in the form `IsMulLeftInvariant`, measurable multiplication, twist covariance, left \(K\)-invariance of the test, and triviality on \(K\) of each shift character. If `HasTranslateEstimate` holds for each shifted test, `hasSum_shift` applies `SelectedTrace.hasSum_fixed` with `discreteTwistedTrace` to obtain \(\sum_E F_E(l)=T(l)\) unconditionally at each parameter. `separation` turns an expansion \(I(l)=d\sum_E F_E(l)+R(l)\) into `DiscreteTermSeparation` with the scalar in the integrated operator. This keeps the proper Levi remainder separate.

For `levelSelectedParts` in `CanonicalSelectedTerm`, use the outside subgroup as \(K\). The character for a real linear functional \(p\) on `RealCharacterDual F G` is `heightTwist F G p` in `CanonicalSelectionShift`, obtained here by taking `characterLogHom F G` as the height and forgetting linearity of \(p\) to additivity. Its triviality on a compact \(K\) follows from `heightTwist_eq_one_of_isCompact`. The central scalar is the inverse of `centralDeterminant` from `SelectionNormalization`, cast to \(\mathbb C\).

## Evaluation at the origin

With the dual measure \(\eta\) and the pairing supplied as real additive functionals \(p_l\), `coefficient` uses the kernel \(\exp(-i p_l(X))\). `AbsoluteConvergence` asks for integrability of each \(F_E\) and
\[
  \sum_E\int |F_E(l)|\,d\eta(l)<\infty.
\]
`absolute_of_bound` reduces this to measurability and a majorant \(b_E r(l)\) with summable weights and one integrable function. These analytic estimates remain hypotheses for the specific automorphic family.

For countably many fixed classes `exchange` proves integrability of the sum. Finite partial sums converge pointwise, giving almost everywhere strong measurability. The extended norm of the sum is bounded by the sum of extended norms. Tonelli and the displayed bound make its integral finite. The integral series identity then follows from `hasSum_integral_of_summable_integral_norm`. At \(X=0\) the kernel is one, so `fourier_zero` proves integrability of \(dT\) and
\[
   \widehat{d T}(0)=\int d T(l)\,d\eta(l)=\sum_E d\int F_E(l)\,d\eta(l).
\]
Here evaluation at zero still integrates over the entire parameter space. Evaluating a shift at the zero functional instead gives the original test. The complementary Fourier inversion calculation in `SelectionFourierCoefficient` uses the convention \(p_l(X)=-2\pi\langle X,l\rangle\) on a real inner product space. It identifies such an integral with a trace on a slice under its product and integrability hypotheses.
