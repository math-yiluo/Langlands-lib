# A Hasse principle for units tensored with a lattice

`LatticeHasseStatement` and `latticeHasse` give a local test for a
class in \(H^2(G,E^\times\otimes X)\), where \(E/F\) is a finite Galois
extension of number fields, \(G=\operatorname{Gal}(E/F)\), and \(X\) is
a finite free integral representation of \(G\). Choose a place \(w\) over
each place \(v\) of \(F\). Suppose that the decomposition group at one
of the chosen finite places has zero invariants on \(X\). If the class
vanishes at each chosen completion, it is zero.

At finite places the local map restricts along the homomorphism from
\(\operatorname{Gal}(E_w/F_v)\) to \(G\), then applies the embedding of
units tensored with the identity. At infinite places the group is the
stabilizer of \(w\) in \(G\). `infiniteUnitsLocalization` uses the
\(w\)-coordinate of the principal idèle, and `infiniteUnitsLocalization_apply`
identifies this with the embedding in the completion.

## Proof

First consider \(H^2(G,J_E\otimes X)\) for the idèle group \(J_E\).
`isRestrictedProduct_ideleBlock` describes the idèles by coinduced
representations indexed by places of \(F\), with coinduced valuation
units as the integral submodules at finite places. The tensor product
with \(X\) preserves this restricted product by
`Cohomology.IsRestrictedProduct.tensorRight`.

Only finitely many integral submodules after tensoring can have nonzero
second cohomology. Indeed, outside the infinite and ramified places,
`isIso_tensorShapiro` reduces this assertion to `unramified_tensor_two`.
The cohomological detection theorem for restricted products therefore
applies. In each factor, `tensor_block_zero` gives vanishing from the
local hypothesis. This proves `idele_tensor_two_zero`.

Finally map the given class into the idèle group with the same tensor
factor. Functoriality and the coordinate formulas identify its local
components with the given zero classes. The idèle class thus vanishes,
and `ideleLatticeInjection` uses the hypothesis at the single finite
place to conclude. This criterion can be used for the tensor description
of points of a torus split by \(E\).
