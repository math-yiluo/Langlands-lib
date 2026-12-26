# Geometry on the connected enlargement and the positive centre

The integral in Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §V.2, p. 524 uses a sign, a character on abelianized classes
and the test at a twisted conjugate. The averaging in §V.1, p. 521
introduces the fixed positive centre. The propositions below are internal
geometric conditions suggested by those operations and the Library's
`AdelicPair.Measures` model for the topology. In particular, the three
conditions on quasi-semisimple points are proposed in greater generality
than the elliptic specialization in `KappaOrbitalParts`. This module
states them and their application without proving them.

## Three conditions before specialization

Take a connected reductive group over a number field, an automorphism
$\theta$ and a rational point $p$ with $p\theta$ quasi-semisimple.
Write $I$ for the stable centralizer and $C$ for the adelic coset space
of $I\backslash G$.

* `AdelicEndpointProperStatement` asks that every map $e:C\to G(\mathbb A)$
  satisfying `HasEndpoint` at each coset be proper for every topology
  supplied by `IsCosetTamagawa`. The local formula for $e$ is
  $x^{-1}p\theta(x)$.
* `AdelicOrbitSignStatement` uses a torus resolution $R$ of the inclusion
  and a connected enlargement $P$ satisfying `Comparison`. For a fixed
  invariant coset representative $x$ in the geometric adeles of its
  ambient group $H$, let $g,g'$ vary in $H(\mathbb A)$. If $xg$ and
  $xg'$ present cosets with endpoints $\delta,\delta'$, their
  `OrbitalSign.value` must agree. The ambient adelic elements are
  extended to geometric adeles before multiplication. This condition
  is on the whole enlarged orbit, which need not consist of translates
  by $G(\mathbb A)$ alone.
* `AdelicOrbitPairingStatement` additionally assumes `R.Abelianization`.
  Let $b(g)$ be any choice of adelic abelianized classes such that for
  each $g$ some coset presented by $xg$ has class $b(g)$ in the sense
  of `HasAb`. For every global character $\kappa:R.K$ the function
  $g\mapsto R.\mathrm{evaluate}(\kappa,b(g))$ must be continuous on
  $H(\mathbb A)$. This condition tests continuity after evaluation.

## Application to elliptic points

`KappaOrbitGeometryReductionStatement` takes these three conditions
together with `AdelicCosetStatement`, `AdelicAbelianizationStatement`
and `HomogeneousMeasureStatement`. Its conclusion is the conjunction
of `KappaEndpointProperStatement`, `KappaCentreProperStatement`,
`KappaSignStatement` and `KappaPairingStatement`, each with the original
hypotheses of `KappaOrbitalParts`.

The choice of premises comes from two features of the model. First,
`AdelicPair.MeasuredFibre` gives an open embedding of a quotient of
$H(\mathbb A)$ into $C$, and these images cover $C$ by `Measures`.
Thus orbit constancy and continuity on the covering groups can be used
for local constancy and continuity on $C$. Second, split regularity
separates the fixed directions in the real character dual from the
image of $\theta-1$. The fixed direction can therefore distinguish
central translation from the change of logarithm under twisted
conjugation. Joint properness with this extra variable is part of the
conclusion.
