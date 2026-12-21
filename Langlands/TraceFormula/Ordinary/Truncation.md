# Ordinary geometric truncation on norm-one tests

The conventions come from Arthur, *The trace formula in invariant form*
(1981), pp. 9–10, Lemma 1.1, and pp. 12–19, §2, in particular
Proposition 2.3. The implementation applies the ordinary specialization
of `GeometricKernel.Adelic.quotientDiagonal` over a number field. Its
class selection is a set of adelic points tested on rational summands.
The full integral uses the universal set.

## Parameter and evaluation point

`Truncation.Data F G` supplies a connected reductive group structure,
a maximal split torus with a generic cocharacter, relative reflections,
a maximal compact \(K\) with Iwasawa decomposition for the corresponding
minimal parabolic, the character restriction isomorphism used to read
the height, and a vector \(T_0\). The Weyl condition on that vector is
\[
 \langle\chi,H_0(n^{-1})\rangle
   = \langle\chi,T_0\rangle - \langle n\chi,T_0\rangle
\]
for each rational normalizer point \(n\) and each torus character
\(\chi\). Here \(n\chi\) uses inverse pullback. This is the equation
\(H_0(n^{-1})=T_0-n^{-1}T_0\) for this minimal pair. This data type
records the choices needed to evaluate the formula. It makes no
existence assertion and does not encode every local admissibility
condition on \(K\).

The chamber consists of lower bounds on the simple relative roots. Their
values on the real image of the chosen cocharacter are strictly positive.
The ordinary degree bound used in the definition is the number of simple
relative roots.

## Integral and test convention

`Data.integrated` uses the canonical measure on
\(A_GG(F)\backslash G(\mathbb A)\) and the ambient test averaged over
\(A_G\). This construction also permits a based automorphism and a
character. `integrated_congr` unfolds the kernel to show dependence only
on the averaged test. Assuming pointwise descent of the diagonal,
`integrated_eq_normOne` transports the integral along the measure-preserving
homeomorphism from \(G(F)\backslash G(\mathbb A)^1\). It evaluates the
integrand on norm-one representatives. Descent is used to compare these
with the representatives chosen on the other quotient.

`Data.truncated s f` takes the identity twist and trivial character.
It first extends the restriction of \(f\) to the norm-one subgroup using a
continuous compactly supported density of mass one on the split centre.
`truncated_eq_fibreLift` permits any density of mass one, by the averaging
formula in `GeometricKernel.NormOne`. More generally,
`truncated_eq_integrated` allows any ambient test whose average on the
norm-one subgroup equals the prescribed restriction. These equalities
hold pointwise in the truncation parameter. They do not require any
exchange of integrals and sums.

## Continuation and its scope

`Data.polynomial` uses the continuation of `TruncationPolynomial`.
`valueOn` evaluates it at \(T_0\) and `value` takes the full geometric
selection. `valueOn_eq` identifies the result with evaluation of any
polynomial of the stated degree bound agreeing with the integral
sufficiently deep in the chamber. `value_congr` identifies the values
of any two functions agreeing on the norm-one subgroup, by equality
already at the level of `truncated`.

The definitions use Lean's total integrals and the zero default for a
missing polynomial. For an analytic application one must establish
descent, integrability and polynomiality for the indicated tests and
choices. This module proves the comparison and evaluation implications.
