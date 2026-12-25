# Common polynomial expansions of the geometric diagonal

`Langlands.TraceFormula.GeometricKernel.polynomial` proves
`GeometricKernel.PolynomialStatement`. The input is a connected reductive
group over a number field, a maximal split torus with a generic cocharacter,
an automorphism θ fixing this pair in the sense of `FixesPair`, and the
condition that the fixed space of θ on the real character dual complements
the image of θ minus the identity. The proof does not use this complement
condition. No polynomiality, Weyl equation or analytic hypothesis of
`HasExpansion` is assumed: all of them are proved for the data constructed
below.

## Choice of the common data

1. `TwistedParabolic.based` gives a based action `b` for θ and shows that
   every based action satisfies `Transports`.
2. `Ordinary.Truncation.Data.ofGeneric` gives a datum `D` that keeps the input
   torus, embedding and generic cocharacter. Its relative root reflections
   come from `relativeRootReflectionExistence` and its bijective restriction
   to the torus from `bijective_restrictToTorus_empty`. Its compact subgroup
   comes from `exists_weylCompact`: a maximal adelic compact giving the
   Iwasawa decomposition for the minimal parabolic and containing, modulo the
   minimal Levi, a representative of every rational normalizer point. This
   compact is assembled from local compacts. At finite places
   `exists_finiteWeylCompact` uses special vertices in apartments of larger
   split tori over the completion. At infinite places
   `exists_infiniteWeylCompact` uses the unitary compact of a diagonal star
   realization, which represents the full local Levi normalizer. Away from a
   finite set of places the integral compacts already serve.
3. The origin of `D` is `weylOrigin`: the average, over the finite relative
   Weyl group, of the heights of inverses of rational normalizer
   representatives. `weylOrigin_eq` proves the normalizer equations of
   `PolynomialStatement` for it. The proof combines the height cocycle
   identity, which holds because the representatives lie in the product of
   the minimal Levi and the compact, with the fact that right translation
   permutes the Weyl group, so the average is unchanged.

The proof gives `b`, `D.reflections`, `D.K`, `D.maximalCompact`,
`D.iwasawa`, `D.restriction`, `D.origin` and `D.origin_eq` as the
existential witnesses. The datum that the statement assembles from these
components is `D` by definition. The three conjuncts are then supplied
as follows.

* `b.Transports` comes from `TwistedParabolic.based`.
* `D.HasExpansion D.identityAction 1 D.degree` is `Data.ordinaryExpansion`.
  This applies `Data.hasExpansion` to the identity automorphism, its identity
  action and the trivial character. `Data.identityOrbit_card` identifies the
  number of orbits of the trivial permutation with the number of simple
  roots.
* For every continuous character ω trivial on the rational points and on
  the canonical split subgroup, `D.HasExpansion b ω (Nat.card (Orbit b.perm))`
  is `Data.hasExpansion` for the same datum `D`, the action `b` and ω.

Both expansions use the one datum `D`, so the minimal pair, maximal compact,
reflection data and origin are common to the ordinary and the twisted case.
Each expansion covers the total kernel and every coarse class.

## How the expansions are proved

`Data.hasExpansion` works with one compact support bound Ω at a time. It
takes the Siegel covering `iwasawaSiegelCovering` and the relative partition
of the reduction theorems for the compact `D.K`, and it applies
`fixedConvergence` once with these choices. For all tests supported in Ω this
gives one threshold and one finite set of coarse classes. On the
corresponding deep chamber it also gives descent of the diagonal to the
quotient, integrability, linearity in tests supported in Ω, vanishing outside
the finite set and the class sum.

The polynomial is the integral itself. `Data.integrated_polynomial` shows
that for every truncation parameter the integral of the total kernel or of
one coarse class is a polynomial of degree at most the number of
simple-root orbits, invariant under translation by the common kernel of the
simple roots. Its proof uses the change of parameter formula
`Data.integrated_add`: the integral at $t+X$ is a finite combination of the
displacement weights `Data.displacementWeight` in $X$, with coefficients
depending on the base point $t$. These weights are homogeneous polynomials,
namely orbit Gamma volumes pulled back along the projections to orbit
weights. The integrals use the central averaging of the test and the
quotient measure `canonicalMeasure`.

## Comparison with the sources

Arthur, *The trace formula in invariant form* (1981), Lemma 1.1, p. 10,
proves the existence of a point $T_0$ with
$H_{P_0}(w_s^{-1}) = T_0 - s^{-1}T_0$ for representatives $w_s$ lying in
$K\,M_0(\mathbb A)$. Arthur's proof is an induction on the length of $s$
through simple reflections. Here `exists_weylCompact` constructs a compact
for which the representatives have this property. `weylOrigin` gives an
explicit solution by averaging over the Weyl group, written with characters
as in `PolynomialStatement`.

In Arthur, Section 2, pp. 12–18, the proof of Proposition 2.3,
polynomiality in $T$, expands $J^T$ around a fixed regular point $T_1$ as a
sum over parabolic subgroups $Q$. There $T$ enters only through the
integrals of the signed functions $\Gamma_Q(\cdot, T - T_1)$, and these
integrals are homogeneous polynomials in $T - T_1$ (Lemma 2.2 and p. 16).
Labesse and Waldspurger,
*La formule des traces tordue d'après le Friday Morning Seminar* (2012),
Theorem `poly` (TeX source, lines 11369–11395), proves the twisted analogue:
the degree is at most $\dim\mathfrak a_{\tilde P_0}^{\tilde G}$, the change
of parameter formula reads
$J^{T+X} = \sum_{\tilde Q}\gamma_{\tilde Q}(X)J^{T,\tilde Q}$, and the
threshold depends only on the support of the test. In the Library
formulation the degree bound is the number of orbits of the based action on
the simple roots. `Data.integrated_add` is the corresponding change of
parameter formula, and the threshold of `HasExpansion` depends only on the
compact Ω. The sources state the identity with the integral only above
the threshold and continue it as a polynomial. In the Library,
`Data.integrated_polynomial` also proves absolute integrability of the
quotient function at every parameter, and the integral itself is the
polynomial at every parameter. The deep chamber enters only through the
convergence threshold and the finite class set.
