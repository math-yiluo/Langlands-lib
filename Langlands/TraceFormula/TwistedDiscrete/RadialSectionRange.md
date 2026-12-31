# A spectral cutoff for radial sections

Let $\rho$ act by complex linear isometries on a Hilbert space. Write $A$ for
the elliptic action of a finite family of directions at infinity, interpreted
weakly by `HasEllipticImage`. For finitely many vectors $v_j$ in a real vector
space $V$, `HasRadialSections` says that $u$ is twice continuously
differentiable on lines in those directions and satisfies

$$
A u(b) = s u(b) + \sum_j \frac{d^2}{dt^2}u(b+t v_j)\bigg|_{t=0}.
$$

The real parameter $s$ and the directions are fixed. Suppose that all scalar
profiles $b\mapsto\langle y,u(b)\rangle$ lie in a finite-dimensional
translation invariant space, all of whose elements have `HasStepGrowth` at
rates $a_j$ along both $v_j$ and $-v_j$.

`HasRadialSections.mem_low` places $u(b)$ in `lowEigenblocks` at any cutoff
$R\geq s+\sum_j a_j^2$, provided $u(b)$ is level fixed and discrete, the
smooth eigenblocks are dense in the discrete part, and the low sum at that
level is finite dimensional. The scalar function space need only be fixed
for this one solution. The cutoff is independent of its dimension.

This is an internal application of `laplaceProfiles.re_le`. The symmetry
identity `HasEllipticImage.pairing` against a smooth eigenrow $y$ of parameter
$q$ gives the scalar Laplace equation with eigenvalue $q-s$. A continuous
linear functional passes through both derivatives. If the pairing is nonzero,
then $q$ is real by `SmoothEigenrow.real` and at least one by normalization
and `SmoothEigenrow.one_le_re`. Hence its norm is at most the stated cutoff.
For the converse passage from orthogonality to membership, subtract the
orthogonal projection onto the finite-dimensional low sum. The difference
is orthogonal to every block at the level, and lies in their closed span by
`discreteEigenblock_dense`, so it is zero.
