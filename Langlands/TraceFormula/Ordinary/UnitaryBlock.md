# Products of finite normalized intertwining blocks

Arthur, *Intertwining operators and residues I. Weighted characters*,
Theorem 2.1 and the reduction to rank one (pp. 28–30), gives the
composition, adjoint and rationality properties of normalized
intertwiners. In a finite block one needs estimates for a composition
of such operators and for products over places. This module gives the
matrix estimates used in the comparison of families in *A stable trace
formula I. General expansions*, §3, pp. 47–49.

`UnitaryBlock p A` requires unitarity of the matrix \(A(x,0)\) for
every twist \(x\), together with `MatrixRay p A` for its entries.
It imposes no unitarity condition at nonzero increments.

For a generically unitary rational matrix, `additive` treats a real
coordinate \(u(x)+td\), including the `affine` case
\(u(x)=b+\ell(p(x))\) for a continuous real linear functional.
The operator norm of \(\ell\) yields the polynomial growth bound.
`multiplicative` treats \(u(x)\exp(tc)\) for a measurable coordinate
of unit modulus. The two proofs use `RationalUnitary` on the real line
and the unit circle, respectively.

`product` takes an ordered list of blocks. Finite matrix multiplication
preserves entry estimates and the centers multiply in the unitary
group. `tensor` uses the entry formula for the Kronecker product and
unitarity of the tensor product. `reindex` allows different permutations
in the source and target. Thus fixed unitary changes of bases can also
be inserted in a product using `fixed` and `mul`.

`det` gives a controlled scalar with unit modulus at the center.
`observe` takes a linear functional on a block indexed by `Fin n` and
supplies `FiniteRatio` for its value on \(A(x,0)^{-1}A(x,t)\).
The identification of a particular normalized operator with the
matrix product is an input to applications.
