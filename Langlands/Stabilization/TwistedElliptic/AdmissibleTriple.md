# Elliptic admissible triples

Labesse, *Stable twisted trace formula: elliptic terms* (2004), Definition IV.3.3 and Proposition IV.3.4, pp. 518–519, compares admissible pairs by placing the two points in admissible tori. The reindexing at the end of the proof of V.4.2 on p. 529 also uses the identification in the reverse direction.

An `AdmissibleTriple` records an elliptic `AdmissiblePair`, an `EllipticEndoscopy` with the marked torus containing the point, and an `Alignment` as in `EndoscopicRestriction`. The two characters are related by pullback along `toSpecial`. The coordinate `c` in the quotient torus represents the special point and is rational for the central twist. `point` is the resulting rational point of the endoscopic space, and `conorm` verifies the conorm relation. `matches_iff` uses the restriction comparison and `SpecialBracketStatement` to identify the two conditions on the adelic character $\omega$.

## From pairs to triples

Under `Inputs`, `exists_of_pair` starts with an elliptic pair $P$ at
$q$. The elliptic existence clause of `EndoscopicPairStatement` gives
an elliptic torus containing a representative $r$ and a witness
`D.Identifies q r y`, so $r=y^{-1}q\theta^*(y)$. The example in
`EndoscopicPair` explains why $q$ itself need not lie in such a torus.
The second special $L$-pair in this witness gives `D.IsSpecialPoint r`.
For the connected reductive ambient group, `SpecialData.exists_of_special`
uses `ConnectedEnlargementStatement` for the stable model, resolution
and enlargement at $r$, and `SpecialMeasureStatement` for a volume
with Tamagawa normalization. These are the `enlargement` and `measure`
fields of `Inputs`.

With these choices, `SpecialData.carries_exists` uses `SpecialPairsStatement`
to transport the character along the comparison for $y$. The resulting
`Carries` witness gives pair equivalence and hence ellipticity at $r$
by `AdmissiblePair.elliptic_iff`. For this transported pair,
`exists_with_torus` adapts the resolution at $r$ by
`EndoscopicRestrictionStatement`, carrying the character along the
identity conjugator. The proof of `extend_aligned` restricts the
character, constructs the endoscopic presentation by
`EllipticEndoscopy.exists_of_pair`, and obtains the rational conorm by
`EndoscopicTorus.rational_of_special`. Finally `AdmissiblePair.carries_mul`
composes the comparisons in the order $y\cdot 1$, including their
character identities. Thus the triple has underlying pair equivalent to $P$.

## Comparing conorms

`Carries` uses one conjugator $x$ for the admissible pair and for the torus. The special point moves to $x^{-1}q\theta(x)$, so the left conjugation convention of `EndoscopicTorus.Carries` requires $x^{-1}$. The induced map $w$ must witness equivalence of the two endoscopic pairs, including the descended characters. `Equivalent` is existence of such $x,w$.

`AdmissibleTripleStatement` has three geometric assertions.

1. Equivalence of the underlying admissible pairs lifts to equivalence of the triples.
2. For any such comparison and compatible group isomorphism $e$, the quotient torus coordinates correspond by $w$, and a conjugating point $y$ for the marked tori satisfies $y^{-1}\sigma(y)\in I_{\gamma_V}$. This is `StableMarking`, with the orientation $e(\gamma_U)=y\gamma_V y^{-1}$.
3. Conversely, if some endoscopic equivalence has a compatible isomorphism taking the first conorm to a stable conjugate of the second (`Corresponds`), then the underlying admissible pairs are equivalent. This is the reverse identification used in the simultaneous reindexing by endoscopic pairs and stable classes. It allows changing the comparison by an automorphism.

Under these assertions, `equivalent_iff` forgets the tori and `equivalence` uses the pair equivalence relation. `StableMarking.stable` takes $y^{-1}$ as transporter. With `EndoscopicEquivalenceStatement` supplying $e$, `corresponds_iff` identifies the pair classes by their conorms up to the allowed comparisons. `compare` gives the isomorphism of IV.3.4 with the choice of automorphism absorbed in the comparison, and applies `Compatible.preserves` to the central twist.
