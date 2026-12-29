# Matrix charts from regular parameters

Suppose `c` gives regular parameters at the identity of an affine group
scheme over \(F\) on its points over a nontrivially normed field \(K/F\).
Let \(e\) identify these points as a topological group with a subgroup
\(S\) of a topological space carrying a group structure. Suppose a matrix
map \(M\) on the ambient group agrees through \(e\) with a matrix
representation \(\rho\) of the group scheme.

`RegularParameters.chartOf` gives a `TraceDensity.Chart` for \(S,M\)
with parameter map \(e\circ c\). By `chartOf_tangent` the tangent matrix
for coordinate \(i\) is the image under `ρ.kernelDifferential K` of the
Lie vector corresponding to the standard basis vector \(e_i\) under
`c.tangent`. In particular the parameter map can be held fixed as the
representation varies. This construction makes no assertion about the
nondegeneracy of the trace pairing.

The proof applies regular differentiation to individual matrix entries.
`entry` evaluates the representation on the point of the coordinate algebra
corresponding to its identity homomorphism. Naturality under specialization
gives `evaluation_entry` over every coefficient algebra. Applied first
over \(K\), it identifies the regular function in `RegularParameters.strict`
with the required matrix entry. Applied over the dual numbers, it identifies
the derivative with the corresponding entry of the algebraic differential.
The topological chart property follows by composition with \(e\).
