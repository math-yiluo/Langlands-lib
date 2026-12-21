# The Weyl fibre of a finite group and the value of \(\sigma(1)\)

`finiteWeylFibre` specializes the Weyl representatives of Arthur,
*The Endoscopic Classification of Representations*, §4.1, pp. 166–168,
(4.1.5)–(4.1.9), and Mok, *Classification of Endoscopic Representations
of Unitary Groups*, §5.1, pp. 100–101, (5.1.1)–(5.1.9), to rank zero.
For unions the denominator is that of Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, pp. 54–55, (8.1)–(8.2).
The construction and evaluations below are consequences of these
definitions.

Let \(G\) be a finite complex matrix group. The usual topology on \(G\)
is discrete, so \(G^\circ=1\). To check algebraicity, for each matrix
outside \(G\) choose, for every \(y\in G\), an entry in which they
differ. The product of the corresponding entry differences vanishes
on \(G\) and is nonzero at the outside matrix. Any connected subgroup
is trivial by finiteness. This proves `reductive_of_finite`.

`finiteBasedTorus` takes the trivial group with zero coordinates and
empty positive system. For a finite set \(R\) of matrices, each element
of \(R\) represents one normalizer coset. `finiteWeylFibre` uses \(R\)
itself as the indexing type and gives every element the unique action
on the rank-zero character lattice. Both the sign and the determinant
in the Weyl sum are 1. Thus the average is 1 for nonempty \(R\) and
0 for the empty set. `finiteNeutralFibre` has just one representative,
so `finiteWeylFibre_union` gives the union weight \(|R|\).

When \(R\subseteq G\), all elements of \(R\) are semisimple because
their matrices satisfy the separable polynomial \(X^{|G|}-1\).
Their centralizers in \(G^\circ\) are trivial, and each is its own
conjugacy class under \(G^\circ\). Hence `finite_ellReps` uses \(R\)
as the elliptic transversal. `finite_eWeight` computes the sum
\(|R|\sigma(1)\) directly from the centralizers.

`SigmaComponent.bot` applies the single-component comparison to the
trivial subgroup in each ambient dimension. It gives \(\sigma(1)=1\),
and `SigmaStatement.constants_bot` specializes this to the constants
chosen by the general statement. `finiteWeylFibre_comparison` only
needs this normalization to compare the two explicit sums.

For \(x\in G\) distinct from 1, `finiteWeylFibre_pair` checks that
\(\{x,1\}\) is a union of components and gives a valid transversal.
With \(\sigma(1)=1\), the full-set average is 1 and the elliptic sum
is 2. This is the discrepancy if the denominator in (4.1.5) is used
unchanged on a union. The identity-component denominator of (8.1)
gives 2, as required.
