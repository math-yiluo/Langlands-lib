# Haar conversion and the normalized elliptic expansion

Labesse (2004), Proposition V.1.2 on pp. 523–524, puts $J(L)$ in front of the rational expansion. Theorem V.4.2 on pp. 528–529 uses $a(E)$ for the corresponding stable sum. This module translates these two formulas using the coefficient conventions of Kottwitz–Shelstad (1999), §7.4 pp. 114–115, and Mœglin–Waldspurger (2016), vol. 2, VI.5.1 p. 693 and VI.6.2 p. 706. It is a conditional comparison of the expansions with the same functions and orbital measures.

## Moving measure

Let $V$ be the real rational-character dual modulo its fixed subspace. In any linear coordinates $e$ on $V$ with values in a finite-dimensional real normed space, `MovingHaar.difference` is the conjugate $d$ of the operator induced by $\theta-1$. Assume `SplitRegular θ`. For any additive Haar measure $\nu$ in those coordinates, `MovingHaar.ratio` computes the scalar factor of $d_*\nu$ relative to $\nu$. The change of variables formula for linear maps and invariance of determinant under conjugation give

$$d_*\nu=J(L)^{-1}\nu.$$

`ratio_eq` proves this value of the scalar factor and `change_integral` proves the resulting integration formula. Multiplying the actual `EllipticMeasures.ellipticTrace` by that factor cancels its Jacobian, leaving precisely the sum of the rational terms, as proved in `MovingHaar.trace`. This conversion on the moving quotient is separate from the conorm measure ratio on the fixed centre in Labesse V.4.

## Two convergent expansions

`NormalizedExpansion.Family` provides a matrix datum and a global centre model for each representative in a set $Q$ of elliptic endoscopic data. It uses a common ambient twisted matrix group and allows the cocycle representative to vary. `Compatible` specifies the reductive model, diagonal Cartans, rational pairings, Tamagawa and outer-order comparisons, and the index identity of `CoefficientConversion`. These hypotheses must be verified separately. The family alone makes no assertion that its data correspond to the representatives.

Given `Compatible`, `SplitCentreStatement`, `EllipticIndexStatement`, split regularity, summability of the rational terms and `EndoscopicExpansion.Identity`, `convert` proves `NormalizedExpansion.Identity`. It retains convergence of each stable sum and proves convergence and equality for both outer sums

$$T_e(f,\omega)=\sum_{A\in Q}\iota_{\rm KS}(A)\,ST_A(g_A),\qquad
\sum_{p\in\Gamma} M.\mathrm{term}(\omega,f,p)=\sum_{A\in Q}i_{\rm MW}(A)\,ST_A(g_A).$$

The first equality rewrites each coefficient by `ks_iff`. For the second, `mw_iff` expresses each summand as the old one multiplied by the same $J(L)^{-1}$. Scalar multiplication preserves summability and commutes with the sum. `Identity.with_moving_haar` identifies the second left side with the original trace multiplied by the computed Haar factor. The transfer witnesses and the central averages used by the two sums are unchanged. The argument does not require $Q$ to be nonempty.
