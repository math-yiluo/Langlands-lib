# Stable cuspidal spectral comparison in rank one

## Statement

`CyclicStableCuspidalSpectralComparisonRankOneStatement`, proved by
`cyclicStableCuspidalSpectralComparisonRankOne`, is the stable cuspidal
spectral comparison for \(\mathrm{GL}_1\). Its hypotheses are the
following.

* \(E/F\) is an extension of number fields in a common universe, both with
  compact adele quotient, and \(E\) is a cyclic \(F\)-algebra of any degree
  \(l\) for the automorphism \(\sigma\).
* \(v\) is a finite place of \(F\) with exactly one place \(w\) of \(E\)
  above it.
* `T` is a cuspidal operator realization of \(\mathrm{GL}_1\) over \(E\)
  with unitary central character (`HasUnitaryCentralCharacter T`) whose
  class is stable under \(\sigma\), and `P` is a spectral presentation of
  `T` whose local component at \(w\) is irreducible and admissible.

No auxiliary split places are assumed. The conclusion is a finite family
of cuspidal realizations of \(\mathrm{GL}_1\) over \(F\) with spectral
presentations. Each has unitary central character, has `T` as a weak base
change, and has an irreducible admissible local component at \(v\). For
the component of `P` at \(w\), pulled back to
\(\mathrm{GL}_1(F_v\otimes_F E)\) by `tensorComponentMap`, there are an
admissibility witness, a \(\sigma\)-intertwiner, coefficients and Haar
measures on the two local groups such that the twisted trace equals the
weighted sum of the lower traces on every concordant pair of
Schwartz–Bruhat tests with \(\sigma\)-regular and regular supports and
lower determinants in the norm image. In this module the family has one
member with coefficient one, and the intertwiner is the identity.

Unitarity of the upper central character is essential: the lower
realization is unitary and its norm pullback is the upper central
character, so a stable realization with non-unitary central character,
such as the idelic absolute value for \(E=F=\mathbb{Q}\), admits no such
lower member.

## Proof

`cyclicStableCentralCharacterNorm` uses unitarity and stability to write
the central character of `T` as the norm pullback of a unitary Hecke
character of \(F\). Its rank-one Hecke realization is the lower member,
with unitary central character, and `rankOneHeckeWeakBaseChange`
identifies it as a weak base change antecedent of the class of `T`. Its
standard spectral presentation has irreducible admissible local factors.

At the given place, the completed tensor identifies with the single
upper completion by a bicontinuous equivalence, and pullback along it
transports the assumed irreducibility and admissibility of the component
at \(w\). The norm on the tensor agrees with the local norm through that
coordinate. Since every \(\mathrm{GL}_1\) element is scalar, the two local
actions are the lower determinant character and its norm pullback.
`determinantScalarTraceComparison` then gives the identity intertwiner
and the trace equality for every concordant pair and the chosen Haar
measures.

## Provenance

This is an internal argument for the rank-one case with both fields in one
universe. Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter 1, §6.3(b), printed
pp. 56–57, obtain the comparison (6.5) from a global trace identity in a
globalization with trivial central characters. The rank-one case here
follows a different route through the idele-class norm and scalar local
actions, and allows any unitary central character.
