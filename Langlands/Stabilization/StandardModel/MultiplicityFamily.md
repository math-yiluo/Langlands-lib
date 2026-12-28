# Simultaneous multiplicity splittings and their involution

Arthur, *The Endoscopic Classification of Representations*, §1.4,
p. 35, (1.4.8), and Mok, *Endoscopic classification of representations of
quasi-split unitary groups*, arXiv v5, §2.4, pp. 26–27, (2.4.11)–(2.4.13),
give the classical factors acting on multiplicity spaces. In Arthur §4.6,
p. 215, Lemma 4.6.1, (4.6.2), and Mok §5.8, pp. 141–142, Lemma 5.8.1,
(5.8.9), the centralizer representations $\lambda_\kappa$ are simple and
the tensor summands are matched by a single duality involution.
`MultiplicityFamilyStatement` assembles the centralizer part of this
construction over a family of blocks already equipped with an involution.
It uses `SummandInvolutionStatement` and `SimpleModelsStatement`.

## The family

A `Cell` records two multiplicity legs $a,b$ and a subspace $S$ of their
rectangular matrix space. The action is $X\mapsto A_a(g)X A_b(g)^t$ in
the coordinates of `MultiplicityBlocks.Leg`. `rect` uses the whole
matrix space. `square` repeats the same leg and imposes $X^t=\epsilon X$.
`Ready A` is the family of leg and splitting properties in the conclusion
of `MultiplicityBlocksStatement` for a presented group. In particular,
the two general linear legs are exchanged by the bar operation.

Let $r$ be an involution on $I$ and let $C_i$ be the cells. At a fixed
index the cell must have one of the following forms.

* Both legs of a rectangle are fixed.
* The leg of a signed square is fixed, with $\epsilon^2=1$.
* The legs of a rectangle are $a,\bar a$ in that order.

At distinct partner indices the rectangles use $a,b$ and $\bar a,\bar b$
in corresponding order, or the two signed squares use $a$ and $\bar a$
with a common sign of square one. These are hypotheses on the indexing
and orientation. No ordering of the whole set $I$ is required.

## The resulting coordinates

Each `Choice` gives a finite set $K_i$, a splitting of $S_i$ and matrix
models of its simple constituents. The resulting involution on
$\sum_i K_i$ lies over $r$. Its partners have an invariant perfect complex
bilinear pairing. At a fixed point one can take the pairing to have
symmetry sign $s(a)s(b)$, where a symplectic leg has sign $-1$ and every
other leg has sign $+1$. This product is $+1$ for a square and for an
exchanged rectangle. If the original slot actions are continuous for a
topological group structure, so are the resulting simple representations.

For any family $N_i$ of complex vector spaces, `Coordinates` gives a
linear equivalence from the product over $i,k$ of $V_{ik}\otimes N_i$
to the product of $S_i\otimes N_i$. If the $i$-component is supported at
$k$ with value $x\otimes y$, the output there is $z\otimes y$, where
$z$ is the image of $x$ in the simple subspace. A zero component stays
zero. This leaves the choice of parameter and plane spaces and the
verification of their duality separate.
