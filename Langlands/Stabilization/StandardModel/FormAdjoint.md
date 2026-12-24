# Classical adjoint action in tensor coordinates

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 213–215, considers the action on the dual Lie algebra in (4.6.1),
lists the tensor and square representations, and leaves the first block
decomposition in the proof of Lemma 4.6.1 to the reader. `FormAdjointStatement`
is the initial Lie algebra identification for the orthogonal and symplectic
cases of this calculation.

Let $J$ be a nonsingular complex matrix of size $n$, with $J^t=-\eta J$
and $\eta^2=1$. Assume that the subgroup $G$ of $\mathrm{GL}_n(\mathbb C)$
preserves $J$ and contains all determinant-one isometries of $J$.
The map $Z\mapsto ZJ$ identifies the matrices with $Z^t=\eta Z$ with
the tangent matrices of $G$ at the identity. Tangency means an entrywise
derivative at zero of a complex curve in $G$ through the identity, as in
`CurveTangent` in `AdjointSign`. The statement gives both the equivalence of
conditions and the existence and uniqueness of the tensor for every tangent
matrix. Thus a symmetric defining form gives alternating tensors and an
alternating defining form gives symmetric tensors.

For every isometry $g$ of $J$ the map carries the tensor action
$Z\mapsto gZg^t$ to conjugation by $g$. This includes determinant-minus-one
isometries even when $G$ contains only special isometries. Decomposition of
the defining representation into parameter blocks is separate.
