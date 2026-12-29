# Translation by the transported character ratio

Fix a global Weil system and matrix pairings $P,Q$ with source and target
characters $\chi,\chi'$ and geometric points $\kappa,\kappa'$. Let $C$ be
a transport of the marked spaces. On the target resolution the transported
source character divided by the target character gives a character with
[absolute Weil class](AbsoluteClass.md) $r_C$. `RatioLift` consists of a
representative of $r_C$ and a full lift $(d,u)$ of that representative.
`exists_ratioLift` uses surjectivity of the quotient map and `FullLift.ofCycle`.

## Restriction at a fixed cocharacter

Let $\nu,\nu'$ match under a geometric lift of the marking. For a normalized
Tate image of $\nu'$, `characterRatio_fixed` evaluates the ratio on the
associated target fixed class as $\kappa(\nu)/\kappa'(\nu')$. Indeed,
[global Tate duality](GeometricCharacterProof.md) supplies a Tate image of
$\nu$, and [fixed Tate transport](FixedTateTransportProof.md) with
[functoriality of the Tate map](PreCharacterProof.md) identifies their
images in the two pre-endoscopic complexes. The descended character pulls
back to the original one, and the two induction identities give the formula.

Assume the arithmetic level also splits the target fixed torus on the
simply connected side. By [transfer of the fixed vertex](FixedVertex.md)
the evaluation just computed is the value of the vertex of the cycle
representing $r_C$. Since the twisting matrix uses the inverse of this
vertex on the simply connected side, `RatioLift.fixed` gives
$$
 (\widehat{j'}\,\widehat{r'}\,d)(\nu')=
 \kappa'(\nu')/\kappa(\nu),
$$
where the two hats denote successive restrictions along the target
resolution map and the fixed torus inclusion.

## The matrix interpretation of the tests

Assume ambient markings, agreement of the full target embeddings and a
common Weil projection. `arithmeticTests_iff_recovery` identifies the
[arithmetic tests](MarkedArithmetic.md) at the chosen absolute level with
recovery for every marking transport and every ratio lift. Recovery means
that the translated central cocycle represents the prescribed parameter,
the translated cosets admit a continuous homomorphic section and the
resulting datum is equivalent to the source along the marking. This follows
by combining `arithmeticTests_iff_ratioClass` and the
[recovery criterion](MarkedRecovery.md). Existence of a lift ensures the
universal condition implies the class equality. The equivalence does not
require the additional splitting-field assumption used for the fixed vertex.
