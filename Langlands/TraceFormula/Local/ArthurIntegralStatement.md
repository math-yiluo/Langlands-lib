# One integral for the corrected sum

The first rewrite of (6.1) in J. Arthur, *The local behaviour of weighted
orbital integrals* (1988), §6, p. 250, brings the finite sum of weights
inside a single orbital integral. `ArthurIntegralStatement` gives a
single-place version with the twisting character of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2(2),
pp. 185–186. The expansion of the weights and the local factorization
of the discriminant below are further deductions. Arthur's displayed
calculation there uses the trivial character.

Let \(F\) be a characteristic-zero nonarchimedean local field
(`F : Type`). Use affine group schemes \(G,M\) locally of finite type
with affine structure morphisms, twists \(\theta,\tau\) and `ArthurData`
\(X\) with `HasAdjointWeights`. Take the Borel measurable structure on
the finite-dimensional Euclidean root space \(E\). For a rational
twisted Levi point \(p\), fix Jordan data \(J\) with semisimple coordinate
\(s\), a centralizer model \(C\) in the Levi, and an `ArthurCorrection` \(Q\).
Assume that the orthogonal projection of each coroot of \(Q\) to the
Levi space \(a\) is a multiple of the projected root. Write \(j\) for
`X.A.point`, and \(H\) for `X.stabilizer C`, the image of the neutral
Levi centralizer on rational points.

The filter \(t\to1\) off the restricted root walls is nontrivial.
There is a fixed list \(\alpha_1,\ldots,\alpha_n\) of nonzero restricted
roots, with repetition allowed, of length
\[
 n=\dim_F\ker(1-\operatorname{Ad}(j(s)\theta))-
   \dim_F\ker(1-\operatorname{Ad}(s\tau)).
\]
Here the adjoint operators are the differentials of the twisted actions.
There is also a function \(q:a\to\mathbb R\) such that
\(q(\xi)\xi\) is the sum of the projected
\(\rho^{\rm Art}(\beta,u)\check\beta\) over indivisible roots of \(Q\)
projecting to \(\xi\).

Write \(S_L\) for the set of distinct nonzero projections to \(a\) of
roots of \(R\) perpendicular to \(L\). Put
\[
\begin{aligned}
 d(t)&=\left|\prod_{k=1}^n(1-\chi_{\alpha_k}(t))\right|_F^{1/2},\\
 b_\xi(t)&=|\chi_\xi(t)-\chi_\xi(t)^{-1}|_F,\\
 c_L(t)&=\sum_{\substack{B\subseteq S_L\\|B|=\dim a-\dim L}}
       \operatorname{vol}_{\rm Gram}(B)
        \prod_{\xi\in B}\frac{q(\xi)\log b_\xi(t)}{2}.
\end{aligned}
\]
The absolute value is residue-normalized. The Gram volume is the square
root of the determinant of the matrix of inner products. The sum uses
both signs of the restricted roots and the half from Arthur's argument
\(\lambda/2\).

For all sufficiently near \(t\) off the walls, the following holds for
every Haar measure on \(G(F)\), compatible `OrbitMeasure` \(m\), continuous
character \(\omega:G(F)\to\mathbb C^\times\) and Schwartz–Bruhat test \(f\).
Let \(O_t(Hx)=\omega(x) f(x^{-1}j(\operatorname{cen}(t)p)\theta(x))\)
when \(\omega\) is trivial on \(H\), with \(O_t=0\) otherwise. Write \(v_L\)
for `X.quotientWeight C L`. Then
\[
 X.\mathrm{arthurSum}(J,Q,C,m,\omega,f,t)
 =d(t)\,D^{\widetilde G}(j(s)\theta)^{1/2}
 \int_{H\backslash G(F)} O_t(z)\sum_L c_L(t)v_L(z)\,dm.\nu(z).
\]
The integrand is absolutely integrable. The quotient measure is fixed as
\(t\) varies. The assertion gives no uniform integrable bound or limit
at \(t=1\).
