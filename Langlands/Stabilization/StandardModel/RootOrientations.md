# The sign under changes of positive roots

Arthur's sign in *Unipotent Automorphic Representations: Global
Motivation*, §8, (8.1), p. 54, counts the positive roots sent to
negative roots. The module proves the combinatorial invariance needed
for that count in `SigmaStatement`.

A `RootMap` is a linear equivalence of character lattices identifying
the root predicates. Consider the positive members of pairs
$\{\alpha,-\alpha\}$ in which both are roots. Each pair contributes
exactly one positive member by regularity of the chamber functional.
The sign of a map is a product on these representatives. A factor is
$-1$ if the image has to be negated to reach the target representative
and $1$ otherwise. When the domain and target are the same, the product
agrees with `rootSign` because any root counted by `rootSign` belongs
to such a pair.

Replacing each image by its positive representative gives a bijection
with inverse obtained from the inverse root map. The sign factors
multiply under composition along this bijection. Applying multiplicativity
to the two orders in an intertwining relation and cancelling the nonzero
sign of the intertwiner proves equality of the two Weyl signs.

`RootMap.permute` records the same permutation of `pairs` for an endomorphism
as invariance of a product with values in any commutative monoid. This lets
one evaluate products of root characters on the chosen representatives.
