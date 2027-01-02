# Boundedness and square integrability of the truncated Levi boundary

`truncatedBoundary` proves [TruncatedBoundaryStatement](TruncatedBoundary.md).
For the standard parabolic $P_J=M U_J$, write $j$ for the adelic Levi
inclusion and $\psi=\Lambda^{T,P_J}\varphi$ for the relative truncation of
the automorphic form $\varphi$. The boundary function is

$$
 R(m,k)=\psi(j(m)k),\qquad (m,k)\in M(\mathbb A_F)^1\times K.
$$

The threshold $c$ is chosen before the finite set representing $J$, the
parameter $T$ and the form $\varphi$. When $\beta(T)>c$ for all $\beta\in J$,
the bound on $R$ is uniform in $m$ and $k$ but may depend on $T$ and $\varphi$.

## The cuspidal identity and measurability

For $S\subseteq J$, `below_invariant` identifies the rational image of the
standard parabolic at $S$ with that of the representative in the given
family. Its inclusion in $U_J(\mathbb A_F)M(F)$ gives left invariance of
$\varphi$ under $P_S(F)$.

`relativeTruncation_eq_of_isCuspidalAlong` proves $\psi=\varphi$ on all
of $G(\mathbb A_F)$ for every $T$ if `fam.IsCuspidalAlong J φ` holds.
In the [relative truncation sum](../../Global/ArthurTruncation.md), the
unipotent representatives have the same subgroup functor images as those
in the family. Thus `subgroupConstantTerm_eq_constantTerm` identifies the
averages, and cuspidality makes every summand with $S\subsetneq J$ zero.
At $S=J$, the sign and chamber factor are both one. The constant term
fixes $\varphi$ by `constantTerm_eq_self_of_automorphicOn`. The quotient
$P_J(F)\backslash P_J(F)$ has just one class, and left invariance removes
the representative chosen for that class.

For measurability, `boundary_measurable` uses the inclusion
$U_S(F)\subseteq P_S(F)$ for each $S\subseteq J$. This gives the invariance
required by `measurable_relativeTruncation`. The form is continuous, so
$\psi$ is measurable. Composing with the continuous map $(m,k)\mapsto j(m)k$
proves measurability of $R$ without a cuspidality assumption.

## From a Siegel set to the full boundary

If the closed matrix embedding has size zero, its injectivity makes
$G(\mathbb A_F)$ a singleton. Then `exists_boundary_bound` takes $c=0$
and bounds $R$ by $|\psi(1)|$.

For positive matrix size, use the induced root data of $M$ and the
projection of $P_J(\mathbb A_F)\cap K$ to $M$ as Iwasawa compact. The
simple roots of $M$ are exactly $J$. For $k\in K$ put
$f_k(v)=\varphi(j(v)k)$. The [Levi slice identity](../../Global/AdelicRelativeTruncationLeviSlice.md)
`relativeTruncation_eq_truncation_leviSlice` gives
$R(m,k)=\Lambda_M^T f_k(m)$.

`exists_boundary_bound` uses the threshold from
[`exists_threshold_centralSlice_bound`](../../Global/AdelicRelativeTruncationSliceBounds.md).
Take the central translating point to be the identity and the decay order
to be zero. The height factor at the identity is constant. This bounds
$|\Lambda_M^T f_k(y)|$ uniformly for all $k\in K$ and all norm-one points
$y$ of the Siegel set supplied by
[`iwasawaSiegelCovering`](../../Global/ArthurSiegelCoveringProof.md).

Use the covering at the full set of simple roots to write $m=a y$ with
$a\in M(F)$ and $y$ in this Siegel set. Rational points have norm one, so
$y=a^{-1}m$ still has norm one. The left invariance of $f_k$ under $M(F)$
follows from `form_rational_mul` and passes to $\Lambda_M^T f_k$ by
`Idempotence.truncation_rational_mul`. The same bound therefore holds at $m$.

## The product measure

The [finite volume theorem](../../Global/AdelicFiniteVolumeProof.md) applies
to the norm-one rational quotient because $M$ is connected reductive.
`LeftCosetSpace.haar_fundamentalDomain_ne_top` gives finite Haar measure
of the chosen left fundamental domain for $M(F)$ in $M(\mathbb A_F)^1$.
The product of Haar measure restricted to this domain and Haar probability
on $K$ is finite. Measurability and the pointwise bound now give `MemLp`
at exponent two by `MemLp.of_bound`.
