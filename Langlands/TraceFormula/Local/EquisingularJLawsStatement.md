# Laws of the equisingular weighted orbital integral

`Langlands.TraceFormula.Local.EquisingularJLawsStatement` lists the basic
analytic properties of `ParabolicHeights.equisingularJ` (module
`EquisingularJ`). That integral is the first case of the weighted orbital
integral of Mœglin–Waldspurger II.1.2.

## Setting

Take a nonarchimedean local field \(F\) of characteristic zero, parabolic
height data `D` for a twisted Levi space as in `ParabolicHeights`, and an
additive Haar measure `dV` on the real space \(V\) of projected heights.
Let \(p=us\) be a Jordan decomposition `J` of a rational Levi point, with
image \(\gamma\). Let \(C\) be a model of the full twisted centralizer of
\(\gamma\) in \(G\), with `hs : D.EquisingularAt C`, so that the identity
component \(G_\gamma\) lies in \(M\). Fix a Haar measure \(dg\) on \(G(F)\),
an `OrbitMeasure` \(m\) for the rational points of \(G_\gamma\) (a Haar
measure \(m.dh\) and the compatible quotient measure \(m.\nu\)), and a
character \(\omega\) of \(G(F)\) with continuous complex values. Write
\(\eta\) for the image of \(s\). Then
\[
 J(f)=D^{\tilde G}(\eta)^{1/2}\int_{G_\gamma(F)\backslash G(F)}
 \omega(g)\,f(g^{-1}\gamma\theta(g))\,v_{\tilde M}(g)\,d\nu(g),
\]
with \(v_{\tilde M}(g)\) the `dV`-volume of the convex hull of the negated
heights \(-H_P(g)\). The convention is \(J=0\) when \(\omega\) is nontrivial on
\(G_\gamma(F)\).

## Statement

For a continuous \(\omega\):

1. **Convergence.** For every Schwartz–Bruhat test \(f\), the density
   `D.centralizerDensity dV C hs ω f` is integrable for \(m.\nu\).
2. **Linearity.** Some complex linear form on Schwartz–Bruhat functions
   agrees with \(f\mapsto J(f)\).
3. **Continuity.** For every compact set \(S\subseteq G(F)\) there is a
   constant \(c\) with \(|J(f)|\le c\,b\) whenever \(f\) vanishes off \(S\)
   and \(|f|\le b\) everywhere. This is the continuity of \(J\) on the tests
   supported in \(S\) for the supremum norm.
4. **Haar measures.** If \(dg'=c\,dg\) and \(m'.dh=d\,m.dh\) with \(d>0\),
   then \(J\) computed with \(m'\) is \(c/d\) times \(J\) computed with \(m\).
5. **Vanishing.** If some \(z\in M(F)\) fixes \(p\) under twisted conjugation,
   so \(z\) lies in the full twisted centralizer \(Z_M(\gamma;F)\), and
   \(\omega(z)\neq1\), then \(J(f)=0\) for every \(f\).

The relation of \(J\) to `ParabolicHeights.semisimpleJ` at semisimple points
is the theorem `ParabolicHeights.semisimpleJ_eq_equisingularJ` of
`EquisingularJ`, and is not repeated here.

## Mathematical origin

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.1–2, printed pp. 184–186
(`moeglin-waldspurger-2016-twisted-stabilization-1`), assume \(\omega\)
unitary on p. 184. They define \(J\) by the displayed integral and set
\(J=0\) when \(\omega\) is nontrivial on \(M_\gamma(F)\). Their weight
uses the full family of parabolic spaces, an appropriate special maximal
compact subgroup, the natural projection and the prescribed Euclidean
measure, as in `EquisingularJ`. The Remarque on p. 186 gives vanishing
when the restriction to the full \(Z_M(\gamma;F)\) is nontrivial.
The comment on extending Arthur's argument on that page concerns the limit
of the sum in (2).

For the first case with \(\omega=1\), J. Arthur, *The local behaviour of
weighted orbital integrals*, Duke Math. J. 56 (1988), §2, pp. 233–234,
(2.1)–(2.1*) (`arthur-1988-local-behaviour-weighted-orbital-integrals`),
gives convergence using Lemma 2.1 and invariant orbit measures. For unitary
\(\omega\) trivial on \(M_\gamma(F)\) the absolute density is unchanged.
For nontrivial restriction to \(M_\gamma(F)\) the density is zero by
convention.

Item 1 for arbitrary continuous characters and general projected hulls is
an internal strengthening. Two estimates motivate it. When the character
descends, one expects to bound \(\log|\omega(g)|\) on the inverse image of
the test support using the logarithmic character map \(H_G\). Indeed,
the twisted orbit argument has height
\(H_G(\gamma)+(\theta-1)H_G(g)\) in the chosen chart. Compact support
bounds the second term. To use this bound one needs the factorization of
\(\log|\omega|\) through \(H_G\) and vanishing of the corresponding linear
form on the fixed subspace, using the fixed split center in the neutral
centralizer.

For the weight, Arthur's Lemma 2.1 (pp. 231–233) gives compact containment
modulo the neutral centralizer of the semisimple part. The proposed
deduction for the projected hulls is as follows. One needs this containment
for the conjugating classes meeting the test support, and the criterion
\(G_\eta\subseteq M\). By `height_levi_mul` the height differences then
descend modulo \(G_\eta(F)\). Right invariance under the common open compact
subgroup makes them locally constant, so on that compact set they take
only finitely many values. Translating one vertex to zero now gives only
finitely many possible hull volumes. This file does not prove the required
estimates or the extension of convergence.

The other items are internal consequences.

- Linearity follows from item 1.
- Item 3 follows by bounding \(|f|\) by \(b\) times the characteristic
  function of a compact open neighbourhood of \(S\).
- Item 4 holds because the compatible quotient measure scales by \(c/d\).
- For item 5, left translation by \(z\) preserves the weight
  (`ParabolicHeights.height_levi_mul` with `arthurWeight_add_const`) and the
  orbit, and multiplies \(\omega\) by \(\omega(z)\). It also preserves the
  quotient measure: \(z\) normalizes \(G_\gamma(F)=M_\gamma(F)\), and some
  power of \(z\) lies in it because the twisted centralizer of \(\gamma\) in
  \(M\) has finitely many components.

This file states the laws and does not prove them.
