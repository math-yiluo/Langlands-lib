# A common contraction for relative truncation tails

Write $P$ for orthogonal projection onto the canonical truncated subspace $E$.
`RelativeTailSpace` is the Hilbert direct sum over all proper standard faces
$B$ of the spaces of square-integrable sections on their split chambers. The
values of a section belong to the corresponding Levi and compact factor
$L^2$ space. The modular density has already been absorbed into the sections
as in `RelativeTailHilbert`.

Under `RelativeTailSplitStatement` and the compact and structural data of
`exists_relativeTailContraction`, there is one threshold and one system of
positive weights $w_B$. For each sufficiently positive truncation parameter
and canonical projection there is a continuous linear map $A$ from the
canonical $L^2$ space to `RelativeTailSpace` satisfying

$$
\|Az\|\leq \|z-Pz\|,\qquad A^*Ae=e-Pe,\qquad
(Ae)_B=\sqrt{w_B}\,[u_B(f)].
$$

The bound holds for every $z$. The other two identities hold for every
represented eigenrow $e$ with representative $f$, where $u_B(f)$ is the
continuous normalized section in `IsRelativeTailSection` and brackets mean
its equivalence class on the chamber. This operator is independent of the
row's frame, eigenvalue and finite level. Its construction uses the split
identity as a hypothesis.

## Proof

`exists_complementTransfer` takes a Gram identity
$\langle e_j,(1-P)e_k\rangle=\langle y_j,y_k\rangle$.
By orthogonality the left side is the Gram matrix of the complementary
projections. The reflection construction `gramTransfer` therefore sends
these projections to $y_j$, its adjoint sends $y_j$ back, and it kills $E$.
This gives the stated norm bound. `IsComplementTransfer.adjoint_comp`
extends the adjoint identity to the closed span of the rows by continuity.
`IsComplementTransfer.norm_sq` gives
$\|z\|^2=\|Pz\|^2+\|Az\|^2$ on that span by orthogonality.

Apply `exists_relativeTailGram` to the family of **all** triples consisting
of a represented row, a representative and a spectral value. The Gram matrix
of their tuples of weighted sections is exactly the required one by the
inner product formula for finite Hilbert sums. The resulting map has the
specified component for each triple. `IsRelativeTailContraction.transfer`
restricts this conclusion to any family of represented rows so that the
closed-span results apply.
