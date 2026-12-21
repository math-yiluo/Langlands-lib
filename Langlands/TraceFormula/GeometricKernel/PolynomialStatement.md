# Polynomiality of the geometric diagonal

`Langlands.TraceFormula.GeometricKernel.PolynomialStatement` states an
existence and polynomiality theorem over a number field. This module contains
its formulation only.

## Geometric choices

Fix a connected reductive group, a maximal split torus, a generic
cocharacter selecting the minimal parabolic, and an automorphism θ fixing
the pair in the sense of `FixesPair`. In the twisted case θ describes the
action of a rational base point in left coordinates. On the real dual of
the rational character space of the group, the fixed space must complement
the image of θ's induced map minus the identity.

The conclusion chooses a based action satisfying `Transports`, relative
root reflections, a maximal compact subgroup admitting the indicated
Iwasawa decomposition, a bijective character restriction for the minimal
Levi and an origin \(T_0\). For each rational normalizer element \(n\) and
torus character \(\chi\), the origin satisfies
\[
 \langle\chi,H(n^{-1})\rangle
 =\langle\chi,T_0\rangle-\langle w(n)\chi,T_0\rangle
\]
with `weylAction` on the character side. The same choices work for the
identity action with trivial character and for θ with every continuous
circle-valued character trivial on rational points and on the canonical
positive split centre.

## Uniformity and degree

`Ordinary.Truncation.Data.HasExpansion` uses the integrated signed diagonal
of `Ordinary.Truncation.Data.integrated`. This averages the ambient test over
the full positive split centre and uses `canonicalMeasure` on the quotient by
the rational points and that centre. A selector is either the entire adelic
group or the set of rational elements in one coarse class, indexed by rational
twisted conjugacy of the quasi-semisimple part.

For fixed action and character and a compact bound Ω on the support of the
ambient adelic tests, there are a common real threshold \(c\) and a finite
set \(S\) of coarse classes. For all tests supported in Ω and all parameters
with every simple root at least \(c\), the following assertions hold.

* For every selector, the diagonal descends pointwise and the quotient
  function is integrable. Its integral is linear in tests supported in Ω.
* For each test and selector this integral agrees throughout the indicated
  region with one polynomial in the truncation parameter. Its degree is at
  most the number of simple roots in the ordinary case and the number of
  their orbits in the twisted case. The polynomial is invariant under
  translation by the common kernel of the simple roots.
* The integrals for classes outside \(S\) vanish and the sum over \(S\)
  equals the full integral. This is a finiteness assertion about integrals.

## Origin of the formulation

Arthur, *The trace formula in invariant form* (1981), Lemma 1.1, p. 10,
gives the normalizer prescription. Section 2, pp. 12–19, especially
Proposition 2.3, motivates polynomial continuation of the geometric terms.
For the twisted geometry see Labesse and Waldspurger, *La formule des traces
tordue d'après le Friday Morning Seminar* (2012), the choice of compact
subgroup, Lemma `Yorth` on the orthogonal family, and Theorem `poly`
(TeX source, lines 5610–5642, 5966–6012 and 11369–11412).

This is an internal joint formulation. It makes representative independence,
integrability, linearity and the common support bounds explicit for the
Library's kernel and measure. It concerns the geometric polynomial only.
It includes neither a translation formula for tests nor independence of the
choice of minimal parabolic.
