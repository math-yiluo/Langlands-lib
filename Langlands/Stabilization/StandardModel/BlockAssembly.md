# From the individual standard tensors to the full Lie algebra

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 213–216, (4.6.1)–(4.6.3), and Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, §5.8, pp. 140–142,
(5.8.4), (5.8.6) and (5.8.9), use tensor decompositions of the adjoint
action. `BlockAssemblyStatement` gives the assembly step for an arbitrary
finite ordered set of summands and specified bases. It parametrizes the
whole tangent space by the tensors, and characterizes conjugation by its
effect on the individual blocks.

## Data and hypotheses

Each `Size` encodes a multiplicity dimension, a parameter dimension and a
plane degree. A leg has the product of the first two index sets and the
plane index set of cardinality one more than the degree. Write $W_i$ for
this index set. A frame is a basis indexed by $\coprod_i W_i$ with explicit
inverse, in the convention of `AdjointCoordinates`.

`System` contains a choice of `On` for every summand and `Off` for every
pair $i<j$. These contain the simultaneous tensor coordinates and pure
tensor action identities of `StandardBlocks`. In particular the plane
powers for `On` are simple and odd dimensional. The finite products of
block spaces below are direct sums. The hypotheses are the block and
plane statements `StandardBlocksStatement`, `ArthurSlotsStatement`,
`ArthurStandardStatement`, `ArthurPowerStatement`, `ArthurTensorStatement`,
`MultiplicityTensorsStatement` and `TensorBlocksStatement`, and the three
ambient coordinate statements `AdjointCoordinatesStatement`,
`FormAdjointStatement` and `UnitaryAdjointStatement`.

## Classical case

For a classical group of a form $J$ with $J^t=-\eta J$ and $\eta^2=1$,
`ClassicalSpace` uses one `Pure` tensor space per diagonal block and one
`Single` per strict upper block. The map `upper` uses the signed and
rectangular equivalences in the chosen system. This space admits a linear
injection onto precisely the curve tangents at one. Suppose the isometry
$g$ acts in the frame by the block diagonal matrix with entries $A_i$.
Conjugation sends the image of $x$ to the image of $y$ if and only if
for each independent block the coordinate matrices satisfy

$$Y_{ij}=A_i X_{ij}A_j^t\qquad(i\le j).$$

## Unitary case

`UnitarySpace` uses `Mixed` on the diagonal and `Double` for every pair
$i<j$. The map `allBlocks` retains both opposite rectangles. This space
admits a linear injection onto precisely the curve tangents of the graph
of $\theta$ in dimension $2n$. Write $C,E$ for the two frames, $A,B$
for the block diagonal matrices and $s$ for `UnitaryAdjoint.sign n`.

* When $gC=CA$ and $\theta(g)E=EB$, conjugation by $\rho(g)$ corresponds
  exactly to $Y_{ij}=A_i X_{ij} B_j^t$ on all blocks.
* When $gE=CA$ and $\theta(g)C=EB$, conjugation by $\rho(g)w$, with $w$
  the swap, corresponds exactly to $Y_{ij}=A_i(s X_{ji}^t)B_j^t$.

`UnitaryAction` writes the two off-diagonal equations together using
`StandardBlocks.twist` and `transform`. These are the operations used in
the pure tensor action formulas for opposite blocks. The frames and
individual actions remain arbitrary subject to the matrix relations.
The statement leaves the choice of a global parameter, the splitting of
multiplicity actions into irreducibles and the indexing of duals separate.
