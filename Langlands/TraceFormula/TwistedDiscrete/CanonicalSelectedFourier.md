# The coefficient at zero on the selected automorphic subspace

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1203–1206, distinguish the discrete spectrum from the larger discrete contribution. On p. 1206 they use the selection by \(\nu,c^V\), shift by a unitary character and take a Fourier coefficient. This module applies the class expansion and integration argument of `SelectedFourier` to the canonical right regular action and the actual selection in `CanonicalSelectedTerm`.

## The normalized test

Let \(A=\operatorname{Hom}_{\mathbb Z}(X^*(G)_F,\mathbb R)\) be `RealCharacterDual F G`. Write \(H_G\) for `characterLog F G`. The data are a family \(p_l\) of continuous real linear forms on \(A\), the height \(x_0\) of a chosen point of the twisted space and a linear map \(\theta_a\) on \(A\). Put
\[
   D=|\det(1-\theta_a\mid A/\ker(1-\theta_a))|^{-1}.
\]
The determinant is `centralDeterminant` from `SelectionNormalization`. In the finite-dimensional case with \(\theta_a\) of finite order, `centralDeterminant_pos` ensures a nonzero denominator. The identities are algebraic in this scalar and use Lean's total inverse.

For \(f\) on \(G(\mathbb A)\), `normalizedTest_apply` gives
\[
  f_l^{\rm norm}(g)=D\exp(i p_l(x_0+H_G(g)))f(g).
\]
The group character is `heightTwist` from `CanonicalSelectionShift`. Its continuity gives almost everywhere strong measurability for each parameter. `integrable_normalizedTest` follows from integrability of \(f\) by the norm calculation for shifts. `normalizedTest_ordinary` recovers \(f\) for \(\theta_a=1\) and \(p_l=0\).

## Class expansion

Use `restrictedAdelicTest` for \(f\), with the indicator of the level outside \(V\), Haar measure on the adelic group, and `levelSelectedParts` for \(S\). The subgroup \(K\) is `CanonicalSelectedTrace.outside`. Its compactness ensures that every `heightTwist` is trivial on it. Thus the left \(K\)-invariance of the prescribed test persists after shifting. The family keeps the selection on the original representation and moves the shift into the test. This convention permits all the selected discrete classes, including residual ones.

Write \(F_E(l)\) for `SelectedFourier.seriesTerm` with the factor \(\exp(i p_l(x_0))\), before multiplying by \(D\). It takes the trace on the \(K\)-fixed vectors of a selected class \(E\) fixed by the covariant unitary \(U\). Let \(N(l)\) be the trace of the compression of `canonicalIntegratedAction` for \(f_l^{\rm norm}\) composed with \(U\) to the closed span of the full selected classes.

Assume integrability of \(f\) and `HasTranslateEstimate` for the shifted tests before multiplication by \(D\). Given
\[
  I(l)=D\sum_E F_E(l)+R(l),
\]
`separation` applies `SelectedFourier.separation` and `CanonicalSelectedTrace.action_eq` to obtain `DiscreteTermSeparation`. In particular the compression is trace class and \(I(l)-R(l)=N(l)\).

## Integration over the parameters

`countable_isotypicParts` chooses one unit vector in each isotypic part. Orthogonality makes the open balls of radius \(1/2\) about those vectors disjoint, hence countably many in a separable Hilbert space. `countable_canonical` supplies separability using the Borel structure and second countability of the canonical quotient and its finite invariant measure. Passing to selected classes and then to twist-fixed classes preserves countability.

For the supplied parameter measure \(m\), `AbsoluteConvergence` requires integrability of every \(F_E\) and summability of their \(L^1(m)\) norms. Under these hypotheses `coefficient_zero` proves integrability of \(N\) and the unconditional sum
\[
  \widehat N(0)=\int N(l)\,dm(l)=\sum_E D\int F_E(l)\,dm(l).
\]
It uses `SelectedFourier.normalize` to pull the determinant factor out of the trace and `SelectedFourier.fourier_zero` for the exchange. No expansion of \(I\) is needed for this equality. With the displayed class expansion `coefficient_zero_of_expansion` gives the same formula for \(I-R\) without requiring \(I,R\) separately integrable.

The choice of dual parameters and measure, their relation to the automorphism, the translate estimates and absolute convergence remain inputs. The calculation uses the Fourier kernel \(\exp(-i p_l(X))\) at \(X=0\). It does not identify the adelic group with a product or evaluate the integral by Fourier inversion.
