# Bounding the equisingular integral by an orbital integral

`Langlands.TraceFormula.Local.equisingularJBounds` proves
`EquisingularJBoundsStatement` for the equisingular formula of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186. Write \(H\) for the image of the rational points of
the connected centralizer, \(Q=H\backslash G(F)\), \(\nu\) for its
compatible quotient measure, \(W\) for the descended parabolic weight and
\(\pi(Hx)=x^{-1}\gamma x\) in twisted coordinates.

## The weight, Haar factors and component action

`weight_bound` applies `equisingularSupport` at the given point. For
compact \(S\), every \(x\) with \(\pi(Hx)\in S\) can be written \(mg\)
with \(m\) in the Levi and \(g\) in a fixed compact set. The projected
heights at \(mg\) differ from those at \(g\) by a common translation, so
`invariant` identifies the two hull volumes. Local constancy of the
volume gives a uniform bound on the compact set and hence on
\(\pi^{-1}(S)\).

If the ambient Haar measure and subgroup Haar measure are multiplied by
\(c\) and \(d\), respectively, `IsCompatible.smul_eq_smul` gives
\(d\nu'=c\nu\). Applying the integral of the density to this equality
and cancelling \(d>0\) gives the claimed ratio.

A full rational Levi centralizer element maps to an element \(z\) of the
ambient twisted centralizer by `LeviCoordinates.j_conj`. By
`ArthurVanishing.centralizer_action`, this element normalizes \(H\) and
some positive power lies in \(H\). `ArthurVanishing.integral_eq_zero`
uses the resulting measure-preserving left translation of \(Q\).
The orbit point and hull volume are unchanged by the translation, and the
character contributes the scalar \(\omega(z)\). If this scalar differs
from one the integral vanishes. For a character nontrivial on \(H\) the
density is already zero. Neither this argument nor the Haar calculation
uses absolute integrability.

## Absolute integrability and continuity on tests of fixed support

Let \(R_f\) be `weightedOrbit`, the character-weighted test on \(Q\)
before multiplying by \(W\). We first obtain integrability of every
\(R_f\). In the semisimple case `semisimpleOrbitProper` applies to the
supplied centralizer model and `weightedIntegrable` gives the result.
In the second case this is the hypothesis. In the third case, on the
inverse image of the compact support of \(f\) both the test and the
character have bounded norm. The indicator of this inverse image is
integrable by finite mass. Continuity of \(R_f\) follows by pulling back
to \(G(F)\), and `integrable_of_finite` applies the indicator bound.

For a fixed compact \(S\), `cutoff` takes the indicator \(\phi\) of
\(SK\), where \(K\) is the common compact open subgroup of the parabolic
charts. This is a Schwartz–Bruhat test equal to one on \(S\). If
\(|W|\leq c\) on \(\pi^{-1}(S)\), the estimate in `compare` gives
\[
  |R_f(q) W(q)| \leq |R_\phi(q)|\,|c|\,b
\]
for tests vanishing outside \(S\) and bounded in norm by \(b\).
`majorant` provides this integrable bound uniformly in the test. Taking
\(S\) to be the compact support of any one test proves integrability of
its continuous density. Integrating the pointwise estimate and multiplying
by the norm of the square root of the discriminant at the semisimple part
gives the compact-support norm bound. Composing `weightedRestriction`
with multiplication by \(W\), `integrateForms` and the discriminant factor
gives the required complex linear form.
