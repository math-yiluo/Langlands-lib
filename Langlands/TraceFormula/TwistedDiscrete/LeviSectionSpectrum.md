# Discrete support of a normalized Levi section

`ProperLevi.InducingParabolic.LeviSectionSpectrumStatement` concerns a number field,
a connected reductive group with induction data, and any inducing parabolic with
Levi $M$. For every square-integrable inducing form $\varphi$ and every $k$ in
the fixed adelic maximal compact, the class `leviSection` of
\[
  m\longmapsto \delta_P(m)^{-1/2}\varphi(mk)
\]
on the canonical Levi quotient belongs to `discreteSpectrum F M` for the
canonical right action. Here the embeddings of $M$ into $P$ and $G$ are implicit,
and the quotient removes the positive split component and rational points.
The assertion is pointwise in $k$ and concerns an $L^2$ class in $m$.

This is a derived support lemma for the discrete inducing spaces used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, pp. 1204–1206. It relates the square-integrable automorphic form model
of induction to the closed discrete subspace on which one can compress a
Levi convolution operator. It assumes no trace estimate on that subspace.
