# Recovery of the equisingular integral from Arthur's limit

`Langlands.TraceFormula.Local.ArthurRecoveryStatement` is the sentence of
Mœglin–Waldspurger II.1.2, p. 186: "dans le cas où \(M_\gamma=G_\gamma\), on
retrouve celle donnée plus haut". At an equisingular point, Arthur's limit
`ArthurData.arthurWeightedJ` (module `ArthurWeighted`) equals
`ParabolicHeights.equisingularJ` (module `EquisingularJ`).

## Setting

Take a nonarchimedean local field \(F\) of characteristic zero and
`X : ArthurData θ τ R a T`. Let `J` be a Jordan decomposition \(p=us\) of a
rational point of the Levi space, with image \(\gamma\) and semisimple part
\(\eta\). Let `Q : ArthurCorrection J R a` be rank-one data. Fix two models:

- \(C\) (`PointCentralizer τ p`) of the twisted centralizer of \(p\) in \(M\);
- \(B\) (`PointCentralizer θ (X.A.point p)`) of the twisted centralizer of
  \(\gamma\) in \(G\).

Assume `hs : X.A.EquisingularAt B`, that is \(G_\gamma\subseteq M\). Assume
also `h`, which says that the rational points of the identity component of
\(B\) are `X.stabilizer C`, the image of \(M_\gamma(F)\). Through `h`, an
`OrbitMeasure` \(m\) for `X.stabilizer C` is one for \(G_\gamma(F)\), written
`h ▸ m`.

`ArthurData.PerturbedDomination X ω C ν`, defined in this module, is a
uniform bound on the weights. For every compact \(K\subseteq G(F)\) there is
a nonnegative \(\nu\)-integrable \(\Phi\) on \(M_\gamma(F)\backslash G(F)\)
with
\[
 |\omega(x)|\,|v_L(x)|\le\Phi(M_\gamma(F)x)
\]
for all Levi spaces \(L\), all \(t\) near \(1\) off the root walls, and all
\(x\) with \(x^{-1}(\operatorname{cen}t\cdot\gamma)\theta(x)\in K\).
Here \(v_L\) is `ArthurData.weight`.

## Statement

Assume `Q.roots = ∅`. For every Haar measure \(dg\), `OrbitMeasure` \(m\) and
Schwartz–Bruhat test \(f\), write \(J_0\) for `equisingularJ` with the
Euclidean volume and `h ▸ m`. Then:

1. there is a Levi space \(L\) with \(L=a\) such that
   `X.arthurSum J Q C m ω f t = X.perturbedJ J C m ω f t L` for every \(t\);
2. `X.arthurSum J Q C m ω f 1` equals \(J_0\).

Assume moreover that:

- \(\chi_\alpha\neq0\) for every nonzero restricted root \(\alpha\);
- \(\omega\) is continuous;
- every `X.quotientWeight C L` is measurable;
- \(D^{\tilde G}(\operatorname{cen}t\cdot\eta)^{1/2}\) tends to
  \(D^{\tilde G}(\eta)^{1/2}\) as \(t\to1\) off the root walls;
- `PerturbedDomination` holds for \(m.\nu\).

Then, for every \(f\):

3. `X.arthurSum J Q C m ω f` tends to \(J_0\) as \(t\to1\) in
   `offRootWalls R a F X.χ`;
4. `X.arthurWeightedJ J Q C m ω f` equals \(J_0\).

## The hypotheses

**No roots.** In the source, the roots of the data are
\(\Sigma^{\mathrm{ind}}(A_{M_\eta})\), the indivisible roots of the split
centre of \(M_\eta\) in \(G_\eta\). By II.1.2(1)
(`EquisingularCriterionStatement`), \(G_\gamma\subseteq M\) gives
\(G_\eta=M_\eta\), and this set is empty. `ArthurCorrection` takes its roots
as data and does not tie them to \(G_\eta\), so the statement assumes their
absence.

**Items 1 and 2.** With no roots, every factor of `ArthurData.arthurFamily`
is an empty product, so the family is the constant \(1\). Its coefficient
`leviCorrection R a L` is \(1\) for \(L=a\), where there is a single chamber.
For \(L\neq a\) it is \(0\), because the roots of \(L\) give chambers of
positive dimension and \(\sum_S\theta_S(\Lambda)^{-1}=0\). At \(L=a\) the
weight uses the heights of `X.A`. At \(t=1\) the perturbed point is
\(\gamma\) itself, since `X.cen 1 = 1`, and both integrals use the same
measure and the discriminant \(D^{\tilde G}(\eta)^{1/2}\).

**Items 3 and 4.** The weighted orbit of \(f\) at \(\operatorname{cen}t\cdot\gamma\)
tends pointwise to that at \(\gamma\), since \(f\) is locally constant and
the maps are continuous. `PerturbedDomination` for \(K\) the support of \(f\)
dominates the densities by \(\|f\|_\infty\Phi\). With the measurability of the
weights, dominated convergence gives item 3. Item 4 follows because the
filter is nontrivial (`ArthurApproachStatement`).

Geometrically, the domination is the uniform form of the convergence of the
weighted orbital integrals near an equisingular point, where the weights grow
polynomially in the heights. The discriminant limit holds because, for
\(t\) near \(1\) off the walls, the twisted centralizer of
\(\operatorname{cen}t\cdot\eta\) has the Lie algebra
\(\mathfrak m_\eta=\mathfrak g_\eta\). The abstract `ArthurData` records none
of these estimates, so the statement assumes them. The real analogue is
`Stabilization.Local.WeightedReal.EquisingularLimitStatement`.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, chapter II, §1.2, printed pp. 185–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`). The limit is that of
J. Arthur, *The local behaviour of weighted orbital integrals*, Duke Math. J.
56 (1988) (`arthur-1988-local-behaviour-weighted-orbital-integrals`), for
\(\omega=1\).

This file states the result and does not prove it.
