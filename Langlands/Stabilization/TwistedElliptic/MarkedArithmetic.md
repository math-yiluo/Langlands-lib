# Arithmetic comparison of marked elliptic data

`MatrixPairing.equivalent_of_tests` and `outerIndex_of_tests` give a
conditional comparison of equivalence and the outer index. The input
consists of matrix pairings for elliptic endoscopic data over a common
twisted matrix L-group, ambient markings, agreement of the ambient
embedding at the second torus and equality of the Weil projections.
The Weil group is a Baire topological group. The proof also uses
functorial transport of the pre-endoscopic complexes, `PreCharacterStatement`,
an arithmetic level, and the character identities below.

## The character on the second resolution

Given a transport $C$ from the first pre-endoscopic class group to the
second, let $j'$ denote `toPre` for the second datum. For a class $t$
on its torus resolution, `characterRatio` is

$$
\chi_C(t)=\psi(C^{-1}j'(t))/\kappa^{*\prime}(t)
$$

viewed in $\mathbf C^\times$ via `Circle.toUnits`. Here $\psi$ is the
first descended character and $\kappa^{*\prime}$ the original character
of the second endoscopic pair. The denominator is $\psi'(j'(t))$ by
descent. `characterRatio_eq_one` uses `adelicCoefficient` and the
degree-two vanishing supplied by `PreCharacterStatement` for the
anisotropic torus of the second descent. They give surjectivity of $j'$,
so triviality of the ratio is precisely preservation of the characters by $C$.

## Two computations on coordinates

`ArithmeticLevel` specifies a finite Galois level splitting the two
tori of the second resolution, an arithmetic fundamental cocycle, and
a surjective homomorphism from the Weil group onto its extension
compatible with the second projection. Lift the section of this extension
to the Weil group and use `WeilCycles` to transfer total cycles.

Fix a geometric marking isomorphism and a transport over it. For an
alignment, let $d$ be the discrepancy of the twisted elements and
$u(w)$ the discrepancy of Weil lifts, both in the full dual torus.
With $i$ the image map and $r$ the simply connected map of the second
datum, `ArithmeticLevel.Tests` asks for the following identities.

* On each bar $[w,x]$ in the kernel of the finite Galois projection,
  $u(w)(i_*x)$ equals $\chi_C$ of its transfer.
* On every cycle lifted from the chosen section, evaluation of the
  cochains $(i^*u,(r^*d)^{-1})$ equals $\chi_C$ of its transfer.

`ArithmeticTests` asks for one such alignment and representatives at
each transport. `tests_iff` computes the kernel bar using `pairing_bar`
and applies `pairing_transfer_iff` from `WeilTests`. Together with
`markedClass_eq` this identifies the two tests with equality of the
pairing of the canonical relative class and the pullback of $\chi_C$
on all cycles. In `arithmeticTests_iff` the reverse implication obtains
the required alignment from a lift and the representatives from
`MarkedBoundary`. This shows why the choice of representatives is harmless.

## Equivalence and the outer index

The pairing is injective by `MarkedChains`, and the arithmetic transfer
is surjective by `WeilFixed`. Thus the relative class is trivial exactly
when $\chi_C$ is trivial. `characterComparison_iff_markedClass` now gives
`CharacterComparison`, and the equivalence and self-comparison results of
`MarkedEquivalence` give the two conclusions. Establishing the coordinate
identities and constructing the required pairings and arithmetic level
for a family of data remain separate mathematical obligations.
