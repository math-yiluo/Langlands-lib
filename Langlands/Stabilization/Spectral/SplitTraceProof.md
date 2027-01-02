# Trace orthogonality and positivity on the split centre

`Langlands.Stabilization.Spectral.splitTrace` proves
[`SplitTraceStatement`](SplitTrace.md). Let $G$ be an affine group scheme over
a number field $F$ with affine structure morphism smooth of relative
dimension $d$. Take any central morphism $j:T\to G$ from a split torus and
any closed embedding $\rho:G\to\mathrm{GL}_N$. Write $A=F_\infty$ and
$D_\rho$ for `adelicTangentMatrix` on `smoothModel F d`. The
[weighted pairing](WeightedFrame.md) is
$$
B_\rho(X,Y)=\operatorname{Tr}_{A/\mathbb R}\bigl(\operatorname{tr}
 (D_\rho(X)D_\rho(Y))\bigr).
$$

Let $c:\mathbb R\to G(A)$ be smooth with $c(0)=1$. Assume that for every
$t$, the extension of $c(t)$ by the finite identity belongs to
`PositiveRealTorus.imageSubgroup F T G j`. For $X=c'(0)$ the theorem gives
$B_\rho(X,Y)=0$ whenever every rational character of $G$ has zero
logarithmic differential on $Y$. It also gives $B_\rho(X,X)>0$ if $X\ne0$.
The argument allows arbitrary $j$ as above, without maximality or
injectivity assumptions.

## The determinant of each weight block

By `exists_hasTorusCharacterDiagonal`, one rational change of basis
makes $\rho\circ j$ diagonal with characters $\chi_i$ over every
coefficient algebra. The conjugated representation is still a closed
embedding since the change is an inner automorphism. At each infinite
place both matrix differentials undergo the same conjugation.
`pairing_conjugate` applies `trace_matrixDifferential_conj` at each place
and sums the real parts with multiplicities $1$ at real places and $2$ at
complex places. Thus we may work in these coordinates throughout.

For $\chi_i\ne\chi_k$, some $x\in T(F)$ distinguishes the characters by
`IsSplitTorus.hom_ext_kpoints` since $F$ is infinite. Centrality implies
$$
 (\chi_i(x)-\chi_k(x))\,\rho(g)_{ik}=0
$$
for every $g\in G(R)$ over every commutative $F$-algebra $R$. The first
factor remains a unit in $R$, so `differentWeights` gives vanishing of the
entry even over dual numbers.

For each weight $a$, `blockRepresentation` forms $\sigma_a$ by retaining
rows with $\chi_i=a$ and taking the other rows from the identity matrix.
The vanishing of entries between blocks gives multiplicativity. Naturality
in $R$ makes this a representation of the group scheme, so
$\det\circ\sigma_a$ is a rational character of $G$.

On the dual-number point of $Y$ the determinant is
$1+\varepsilon\operatorname{tr}(D_{\sigma_a}(Y))$.
`determinantTrace` uses `mfderiv_archimedeanLogRegular_one` and
`algebraTrace_infiniteAdeleRing` to identify the logarithmic differential
with the real algebra trace of the coefficient of $\varepsilon$. The
hypothesis on $Y$ therefore yields the identity `blockTrace`
$$
 \operatorname{Tr}_{A/\mathbb R}
 \left(\sum_{i:\,\chi_i=a}D_\rho(Y)_{ii}\right)=0.
$$

## The velocity of the curve

At each $t$ choose a torus point witnessing the image condition. Every
character takes a positive scalar idele value there. Projecting to $A$
shows that $\rho(c(t))$ is diagonal with real scalar entries equal within
each weight block (`realDiagonal`). No smooth choice of torus points is
needed. The scalar adeles form a closed real subspace of $A$ since they
are the image of a finite-dimensional space. Difference quotients in this
subspace have their limits in it (`scalarDerivative`). The chain rule
applied to the smooth matrix entries, together with
`matrixDifferential_realization`, now gives
$D_\rho(X)=\operatorname{diag}(r_{\chi_i})$ for real numbers $r_a$
embedded diagonally in $A$ (`tangentDiagonal`).

The lemma `orthogonal` groups the matrix trace by distinct weights.
Real linearity and the block identities above give
$$
 B_\rho(X,Y)=\sum_a r_a\operatorname{Tr}_{A/\mathbb R}
 \left(\sum_{i:\,\chi_i=a}D_\rho(Y)_{ii}\right)=0.
$$
For `positiveDiagonal`, the trace of a real scalar gives
$$
 B_\rho(X,X)=\dim_{\mathbb R}(A)\sum_i r_{\chi_i}^2.
$$
If every entry vanished, `Lie.kernelDifferential_injective` for the closed
embedding and `tangentKernelAdeleEquiv` would give $X=0$. Thus for a
nonzero velocity the sum contains a positive term, and the real dimension
of $A$ is positive.
