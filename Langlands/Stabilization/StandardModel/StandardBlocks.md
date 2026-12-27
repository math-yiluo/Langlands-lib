# Tensor factors of a block with multiplicities

`StandardBlocksStatement` gives the three tensor positions in one block of
Arthur's (4.6.2) and Mok's (5.8.9). It combines `ArthurSlotsStatement` and
`MultiplicityTensorsStatement` with the plane inputs `ArthurStandardStatement`,
`ArthurPowerStatement` and `ArthurTensorStatement`. Its origin is Arthur,
*The Endoscopic Classification of Representations*, §4.6, pp. 213–216,
Lemma 4.6.1 and Corollary 4.6.2, and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §5.8, pp. 140–142, especially
Lemma 5.8.1. The statement concerns the block calculation. It does not
assert irreducibility of the multiplicity or parameter factors.

The index set `Leg U I m` has multiplicity indices $U$, parameter indices
$I$ and plane indices for the degree-$m$ power $V_m$. For another leg
$(V,J,n)$ write $d_j=m+n-2j$ for $0\le j\le\min(m,n)$. Write $M_{UV}$
for the complex matrices of the indicated shape and $M_U^\delta$ for
those square matrices satisfying $X^t=\delta X$. All index sets are finite.
The finite products over $j$ in Lean represent finite direct sums.

## Distinct legs

`Rectangles` gives linear equivalences from the following two spaces to the
rectangular block and the pair of opposite blocks, respectively.

$$
\bigoplus_j M_{UV}\otimes M_{IJ}\otimes V_{d_j},\qquad
\bigoplus_j M_{UV}\otimes (M_{IJ}\oplus M_{JI})\otimes V_{d_j}.
$$

They use the same coordinates $e$ for the two parameter and plane legs.
A pure tensor in the first space gives $X\otimes e_j(Y,v)$ in Kronecker
coordinates. In the second space the reverse block also uses the transpose
of $X$, and its other factor is $e_j(Z^t,v)^t$. `Ordinary` separates the
left and right multiplications into $X\mapsto AXB^t$, $Y\mapsto CYD^t$
and $v\mapsto gv$ in $V_{d_j}$.

`Paired` gives the two-block formula. With no exchange, the coefficient
pair becomes $(CYD^t,EZF^t)$. With exchange, first replace $(Y,Z)$ by
$(\eta Z^t,\eta Y^t)$. In either case the same $AXB^t$ and $gv$ apply.
This is the operation in `UnitaryPairs.act` when the four matrices are the
corresponding parameter coordinates and the exchange occurs on the other
coset. The identity allows arbitrary matrices and arbitrary complex $\eta$.

## Identical legs

`Diagonals` gives two more equivalences. The full square splits as

$$
\bigoplus_{\delta=\pm1}\bigoplus_j
 M_U^\delta\otimes M_{II}\otimes V_{2(m-j)}.
$$

`Interchange` gives the effect of multiplying transpose by $\eta$ before
the two matrix actions. On the parameter factor the interchange is
$Y\mapsto\eta\delta(-1)^jY^t$. The first sign comes from the ambient
action, the second from the multiplicity matrix, and the last from the
flip on the plane powers. This uses the literal flip as in `ArthurSlots`,
with the summand dependence explained there in connection with Mok p. 142.

The transpose eigenspace of the full square for $\eta^2=1$ has the same
formula with $M_{II}$ replaced by $M_I^{\eta\delta(-1)^j}$. In both cases
insertion of a pure tensor uses the same Kronecker formula as in the
rectangle. `Ordinary` holds for these identical legs too. The plane powers
here are simple and their dimensions $2(m-j)+1$ are odd. This covers the
square calculation in the corollary. The statement makes no identification
of distinct parameter labels with their duals.
