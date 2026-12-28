# Arthur's correction coefficients at spectral parameter zero

`ArthurSpectralStatement` concerns the coefficients of `ArthurData.arthurSum`
in the nonarchimedean local setting of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.2, printed pp. 185–186, formula (2).
The expansion below is a consequence of the chamber calculation in
`Expansions.RootExpansionStatement` with the original Arthur family.

Take a characteristic-zero nonarchimedean local field \(F\), affine group
schemes \(G,M\) locally of finite type over \(F\) with automorphisms
\(\theta,\tau\), and `ArthurData` \(X\) on the root set \(R\) and Levi
space \(a\) of a finite-dimensional real inner product space \(E\).
Fix a rational Levi point \(p\), its Jordan data \(J\) for \(X.A\), and
`ArthurCorrection` \(Q\) for \(J,R,a\). Write \(\pi\) for orthogonal
projection to \(a\). Assume for every root \(\beta\) of \(Q\) that
\(\pi(\check\beta)\in\mathbb R\pi(\beta)\), including when \(\pi(\beta)=0\).
This hypothesis is explicit because `RankOneTest` stores a coroot vector
without imposing this relation.

Then there is a single \(q:a\to\mathbb R\) satisfying
\[
  q(\alpha)\alpha =
  \sum_{\substack{\beta\in Q.\mathrm{roots}\ \mathrm{indivisible}\\
                  \pi(\beta)=\alpha}}
      \pi\bigl(\rho^{\mathrm{Art}}(\beta,u)\check\beta\bigr).
\]
For every torus parameter \(t\) and every \(L\) in `leviSpaces R a`, put
\(U=\{\beta\in R:\pi_L(\beta)=0\}\), \(n=\dim a-\dim L\),
\(S=\pi(U)\setminus\{0\}\) and
\(b_\alpha=|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F\) with the residue-normalized
absolute value. The product \(r=X.\mathrm{arthurFamily}(Q,t)\) satisfies
`IsFamily U a`. The filter of regular parameters tending to zero is
nontrivial, and on it the chamber sum `cM U a r` tends to
\[
  \mathrm{leviCorrection}(R,a,L,r) =
  \sum_{\substack{B\subseteq S\\|B|=n}}
  \sqrt{\det(\langle\alpha,\alpha'\rangle)_{\alpha,\alpha'\in B}}\,
  \prod_{\alpha\in B}\frac{q(\alpha)\log b_\alpha}{2}.
\]
Here the real factors are viewed in \(\mathbb C\). Both signs of each
restricted root occur in \(S\). Each half comes from the argument
\(\lambda/2\) of the individual root factors. At rank zero the empty
subset contributes one. Lean uses `Real.log 0 = 0` on walls. The orbital
limit uses the formula off the walls, where all these bases are positive.
This result concerns the spectral parameter alone and leaves convergence
as \(t\to1\) of the weighted sum of orbital integrals separate.
