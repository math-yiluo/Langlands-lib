# Ambient abelianized classes from actual adelic points

This module states an approximation property of the abelianization of the
adelic points of a connected reductive group and derives from it the detection
clause `Kappa.Detects` of `OrbitalPoissonStatement`.

## The statement

Let $G$ be connected reductive over a number field $F$, $\theta$ an
automorphism, $\delta \in G(F)$ quasi-semisimple with stable centralizer
$I = I_\delta$, and $R$ a `TorusResolution (stableι hG θ p)`. Write
$\mathrm{ab} : G(\mathbb A_F) \to H^0_{ab}(\mathbb A_F, G)$ for the
abelianization (the relation `R.HasAmbientAb`) and
$\pi : H^0_{ab}(\mathbb A_F, G) \to H^0_{ab}(\mathbb A_F/F, I\backslash G)$
for `R.ambientToClasses`.

`AmbientClassApproximationStatement` permits a diagonal correction. Given $y$,
there is a cycle $c$ in the ambient complex and a point $g\in G(\mathbb A_F)$
with $\mathrm{ab}(g)=y/[c]$. Both the $T_{sc}$ cochain (at every Galois
argument) and the $T$ point of $c$ project to one in their adelic class
coefficients. These conditions mean that the entries are diagonal, since
`Adelic.proj` is quotient by the diagonal range. In particular $\pi(y)$
is realized by an actual point. This formulation allows the correction
necessary at infinity without requiring surjectivity over the reals.

## Mathematical origin

Labesse (2004), V.2 (pp. 524–525), defines $[\kappa]$ as a character of
$H^0_{ab}(\mathbb A_F, G)$, compares it with a character $\omega$ of
$G(\mathbb A_F)$, and asserts that the set of $\kappa \in K(I,G;F)$ with
$[\kappa] = \omega$ is either empty or a coset of
$K(I,G;F)_1$, the Pontryagin dual of
$E(I,G;\mathbb A_F/F) = \operatorname{coker}\pi$ (IV.1, p. 510). The coset
assertion follows from the approximation property above. The arithmetic
ingredients motivating this formulation are

- at the finite places, Kneser's theorem implies that $G(F_v) \to H^0_{ab}(F_v, G)$ is
  surjective (Labesse 1999, Proposition 1.6.7, as quoted in Labesse 2004,
  p. 512), with integral points mapping onto the unramified classes at almost
  all places,
- at the archimedean places, the image of $G(F_\infty)$ in
  $H^0_{ab}(F_\infty, G)$ is open of finite index (the obstruction takes values in
  $H^1(F_\infty, G_{sc})$), and the rational classes $H^0_{ab}(F, G)$ are dense
  in $H^0_{ab}(F_\infty, G)$ (Kottwitz–Shelstad 1999, Lemma C.5.A, compare
  Labesse 2004, Lemma IV.1.1, p. 510),
- the map $\pi$ kills the localizations of rational classes, since it factors
  through $H^0_{ab}(\mathbb A_F/F, G)$.

This file states the property and does not prove it.

## The derivation of `Kappa.detects_of_approximation`

Let $\kappa \in$ `R.K` satisfy `R.Matches κ 1`, i.e. $\kappa(\pi(z)) = 1$
whenever `R.HasAmbientAb g z`. For an ambient class $x$ take the correction $c$
and the adelic point $g$ of the statement. The projected relative cycle
has every entry equal to one. Indeed its first cochain is trivial from the
ambient complex, its second cochain is the projection of the $T_{sc}$
cochain, and its final entry comes by functoriality from the trivial $T$
class. Hence $\pi([c])=1$. Applying the matching condition at $g$ now gives
$\kappa(\pi(x))=\kappa(\pi(x/[c]))=1$. This is membership of $\kappa$ in
`R.K₁`. The quasi-semisimplicity hypothesis is the first component of the
ellipticity of the point.

## References

- J.-P. Labesse, Stable twisted trace formula: elliptic terms, J. Inst. Math.
  Jussieu 3 (2004), 473–530.
- J.-P. Labesse, Cohomologie, stabilisation et changement de base,
  Astérisque 257 (1999).
- R. E. Kottwitz and D. Shelstad, Foundations of twisted endoscopy,
  Astérisque 255 (1999).
