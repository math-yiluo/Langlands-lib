# The absolute Weil class of an endoscopic character

Fix an arithmetic Weil system over the number field $F$, an elliptic
endoscopic torus and a finite Galois level $E$ splitting $T_{\rm sc}$
and $V$. Write $p$ for the absolute Weil projection and
$f:T_{\rm sc}\to V$ for the composite in the torus resolution.

`TorusClass.AtLevel.characterClass` is an injective group homomorphism
from the Pontryagin dual `T₀.R.K` of the degree-zero class group to
`TorusDual.H1 p f`. The construction uses the arithmetic fundamental
class at the given level. The statement allows an explicitly identified
projection, so the target can use the projection of a matrix realization.

## Construction and detection

Compose a character $\chi$ with the inclusion of the circle into
$\mathbb C^\times$. By `regularBars_of_continuous` its composite with
the transfer on chains has regular bars. The construction `dualClass`
in `WeilCharacters` gives the unique cohomology class pairing on every
cycle $z$ as
$$
\langle u_\chi,z\rangle=\chi(\operatorname{transfer}(z)).
$$
Injectivity of the pairing proves multiplicativity. Equality of two
classes gives equality of the characters on the image of the transfer.
The arithmetic fundamental class and surjectivity of the absolute
level projection give surjectivity of the transfer, proving injectivity
of `characterClass`.

On the subgroup over $E$, `ideleCharacter_characterClass` computes the
resulting character at the class of an idèle $a$ on the cocharacter
$x$. It is $\chi$ evaluated on the edge class of the norm of $x(a)$,
using finite-level descent of $x$. The proof uses `ideleCharacter_eq_norm`
and `normEdge_mk`.

## Transported ratios

For a transport $C$ between the two pre-endoscopic class groups,
`MatrixPairing.ratio` pulls the source character back by $C^{-1}$ and
the target resolution map, then divides by the target character. The
resolution map is continuous by the two coinduced group topologies.
`ratioClass` applies the construction above at `absoluteLevel` above
the specified finite subfield. Under `PreCharacterStatement`,
`ratioClass_eq_one` detects equality of characters under $C$ by
surjectivity on cycles and `characterRatio_eq_one`.

Finally `arithmeticTests_iff_ratioClass` combines the cycle formulation
in `MarkedArithmetic` with injectivity of the pairing. Under the ambient
marking and projection hypotheses the arithmetic tests are equivalent
to equality of the matrix obstruction `markedClass` with `ratioClass`
for each transport. Establishing this equality for particular data, or
comparing the construction at different splitting levels, requires
additional arguments.
