# Unfolding the split GL₂ Borel kernel

`Langlands.TraceFormula.GeometricKernel.GLTwo.arthur` proves
[`ArthurStatement`](GLTwoArthur.md). Write $N=N(\mathbb A)$ for the upper
unitriangular subgroup, $\Lambda=N(\mathbb Q)$ for its principal lattice and
$m(a)=\operatorname{diag}(a_0,a_1)$ for $a\in(\mathbb Q^\times)^2$ in adelic
coordinates. For continuous compactly supported $f$, put $f^1=$ `average f`
and fix two adelic arguments $x,y$. The conclusion for the Borel kernel is

$$
 R_a(n)=f^1(x^{-1}m(a)ny),\qquad
 \operatorname{borelKernel}(f,x,y)
 =\int_N\sum_a R_a(n)\,dn=\sum_a\int_N R_a(n)\,dn,
 \qquad \sum_a\int_N |R_a(n)|\,dn<\infty.
$$

## Rational coordinates

`borel_le` uses naturality of the principal embedding. On its image,
`GeneralLinearStandardFamily.mem_parabolicRationalSubgroup_blockIndex_iff`
and `BlockShape.singletons_mem_parabolic_iff` identify membership in the
Borel with upper triangularity. The weights of the two blocks are $1,0$.
The entry condition for the radical thus prescribes the diagonal and lower
triangle of the identity matrix. `triangular_iff` applies over both the
rationals and the adeles.

`borel_equiv` gives the bijection $(r,a)\mapsto m(a)r$ from
$\Lambda\times(\mathbb Q^\times)^2$ to the rational Borel. For an upper
triangular invertible rational matrix $g$, `diagonalUnit` extracts the units
$a_i=g_{ii}$ with inverses $(g^{-1})_{ii}$. The product $m(a)^{-1}g$ is
unitriangular and gives $r$. Reading the two diagonal entries recovers $a$
uniquely and cancellation recovers $r$. `inclQ_matrix` uses
`GeneralLinearGroupPoints.adelicHomeomorph_rational` to identify the embedded
diagonal with the one in the statement.

## Support and exchange

Let $C$ be the closed support of $f$ and $Z$ the positive split centre.
For $g$ in a compact neighbourhood $B$, only $z\in Z\cap CB^{-1}$ can
contribute to the central average at $g$. The centre is closed by
`canonicalSubgroup_eq_imageSubgroup` and `PositiveRealTorus.isClosed_imageSubgroup`.
This gives compact support in the integration variable locally uniformly in
$g$, hence continuity by `continuousOn_integral_of_compact_support`. A nonzero
average implies $g\in ZC$.

For any compact $B\subset N$, `finite_pairs` applies
`Endoscopy.Truncation.KernelFinitenessProof.finite_support` to $\{x\}$ and
$By$. By injectivity of the factorization, only finitely many $(r,a)$ satisfy
$R_a(rb)\ne0$ for some $b\in B$. Take $B$ meeting all left cosets, using
compactness of $\Lambda\backslash N$ from the block quotient and
`compactSpace_adeleQuotient`. Every $n$ can be written $rb$ with $b\in B$.
Thus `support_bounds` bounds $a$ by a fixed finite set and $n$ by a finite
union of compact translates $rB$ whenever $R_a(n)\ne0$.

Consequently every $R_a$ and their sum $F$ are continuous with compact
support and integrable for the normalized Haar measure. The sum is pointwise
summable and only finitely many integrals of norms can be nonzero.
`unfold_sum` evaluates the counting-measure average of $F$ at each quotient
representative $b$ as $\sum_{r\in\Lambda}\sum_a R_a(rb)$. The sum over pairs
has finite support even for a single $b$, so `Summable.tsum_prod` identifies
this with the rational Borel sum. Commutativity of the block radical gives
right invariance of Haar. The counting-measure formula
`AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isCompatible`
therefore equates the integral of this average against the quotient
probability with $\int_N F\,dn$. Both measures use the same normalizing
factor. Integration of the finite diagonal sum gives the `HasSum` assertion.

## Diagonals

For the signed pinned inverse transpose, the inverse of the unitriangular
matrix with upper entry $u$ has upper entry $-u$. The reversal and signs in
`pinnedMatrix_entry` restore $u$ and leave the lower triangle unchanged.
`affinePointsEquiv_pinnedIso` transports this calculation to $N$. For either
allowed twist, $\theta(ny)=n\theta(y)$, so `twist_kernel` factors out the
constant $\omega(y)$ and replaces the second argument by $\theta(y)$.
The character hypotheses in the statement are unnecessary for this pointwise
step. Substitution in `parabolicDiagonal` at $y=\delta x$ preserves the chosen
representative and the strict cutoff at $y$ in each summand. The ordinary
subtraction uses $K(y,y)$ and the twisted subtraction uses
$\omega(y)K(y,\theta(y))$, with $K$ given by the sum of full integrals above.
The exchange concerns the rational diagonal and radical integral at fixed
arguments. It requires no exchange with the outer sum over Borel cosets.
