# The kernel, its truncation and Arthur's preliminary distribution

Sources (page numbers are the printed ones):

- James Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991)
  (`arthur-1991-local-trace-formula`, SHA-256
  `5e00ef6f25bc851238023223a2025e3e81aea6d37aa2e3faa058032ea36eca97`): the
  kernel (2.1), p. 16; the truncation $u(x,T)$ and the truncated kernel (3.3),
  p. 21; Proposition 4.5, p. 34; (6.5) and Proposition 6.1, p. 46, with
  Remark 2 on p. 47, and (12.13) and (12.16) on pp. 92 and 94.
- James Arthur, *A stable trace formula III. Proof of the main theorems*,
  Ann. of Math. 158 (2003) (`arthur-stable-trace-formula-III`, SHA-256
  `47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
  p. 74: the central data $Z$, $\zeta$, the character
  $\zeta_V=\zeta\times\zeta^{-1}$ of $Z(F)\times Z(F)$ and the test
  $f=f_1\times\overline f_2$ with $f_i\in\mathcal C(G(F),\zeta)$.
- James Arthur, *On the transfer of distributions: weighted orbital
  integrals*, Duke Math. J. 99 (1999)
  (`arthur-1999-transfer-distributions-weighted-orbital-integrals`, SHA-256
  `5eece5d858930ec1a532c6dbeda60003098b043b46274faa429727791066aefc`), §9,
  pp. 85–86: the same central data for the local trace formula.

Arthur's preliminary distribution $\widetilde J(f)$ is built from the kernel
$K(x,y)$ of the operator $R(f)$, its truncated integral $K^T(f)$ over the
diagonal, and the constant term of the exponential polynomial in $T$ to which
$K^T(f)$ is asymptotic. This file defines the three objects. It proves that
the kernel does not depend on the representatives used to integrate over
$G(F)/Z(F)$, and nothing about convergence or asymptotics.

## Central data

Arthur (1991) works without central data: the integrals in (2.1) and (3.3)
run over $G(F)$ and $A_G(F)\backslash G(F)$. In STF III §6 and in the
transfer paper, §9, $Z$ is a central induced torus, $\zeta$ a character of
$Z(F)$, and $f_1,f_2$ satisfy $f_i(zx)=\zeta(z)^{-1}f_i(x)$, which is the
Library's `IsEquivariant Z ζ fᵢ`. These sources quote the local trace formula
in this setting without writing out the kernel. This file uses the evident
form: each integral over $G(F)$ becomes an integral over $G(F)/Z(F)$, and the
integral over $A_G(F)\backslash G(F)$ becomes one over $G(F)/C$ with
$C=A_G(F)Z(F)$. Both subgroups are central, so left and right cosets agree.
For $Z=1$ these are Arthur's integrals.

The test is $f=f_1\times\overline f_2$, so the second factor enters through
its complex conjugate. Since $\zeta$ takes values in the unit circle,
$\overline f_2$ is $\zeta^{-1}$-equivariant, and $f$ is
$\zeta\times\zeta^{-1}$-equivariant on $G(F)\times G(F)$.

## The kernel

For $f(y_1,y_2)=f_1(y_1)f_2(y_2)$ Arthur's (2.1) is
$K(x,y)=\int_{G(F)}f_1(xu)f_2(uy)\,du$, the kernel of $R(f)$ on
$L^2(G(F))$ with $(R(y_1,y_2)\varphi)(x)=\varphi(y_1^{-1}xy_2)$. For the
test $f_1\times\overline f_2$ the second factor is $\overline{f_2(uy)}$.

`kernel ν f₁ f₂ x y` is
$$K(x,y)=\int_{G(F)/Z(F)}f_1(xu)\,\overline{f_2(uy)}\,d\nu(u),$$
for a measure `ν` on `G ⧸ Z`, meant to be the Haar measure on $G(F)/Z(F)$.
The integrand is evaluated at the representative `q.out` of each coset `q`,
through the Library's `onQuotient`. The group $G$ is a bare group type here:
the file does not use a topology or a Haar measure on $G$.

- `isEquivariant_kernelIntegrand`: if $Z$ is central and $f_1$, $f_2$ are
  $\zeta$-equivariant, then $u\mapsto f_1(xu)\overline{f_2(uy)}$ is
  invariant under $Z$ (`IsEquivariant Z 1`). The factors $\zeta(z)^{-1}$
  and $\overline{\zeta(z)^{-1}}=\zeta(z)$ cancel. This uses the Library's
  `IsEquivariant.mul_conj`.
- `kernel_eq_of_isEquivariant`: under the same hypotheses, and for normal
  $Z$, the kernel equals $\int f_1(x\,s(q))\overline{f_2(s(q)\,y)}\,d\nu(q)$
  for every section $s$ of $G\to G/Z$. So `kernel` does not depend on the
  representatives chosen by `out`. The proof uses the Library's
  `onQuotient_mk`.

## The truncation

Arthur truncates by the Cartan decomposition $G(F)=KM_0(F)K$, where $K$ is
the fixed maximal compact subgroup and $M_0$ the minimal Levi subgroup. For
$T$ in the positive chamber of $\mathfrak a_0$ with $d(T)$ large, and $T$ in
the lattice $\mathfrak a_{M_0,F}$ when $F$ is $p$-adic, $u(x,T)$ is the
characteristic function of the points $x=k_1mk_2$ with $k_1,k_2\in K$ and
$m\in M_0(F)$ such that $H_0(m)$ lies in the convex hull $S_{M_0}(T)$ of the
points $wT$, $w\in W_0$.

A `TruncationData G W` records this data with no axioms: subgroups `K` and
`M₀` of $G$, a map `height : M₀ → W` (the map $H_0$ followed by the
projection of $\mathfrak a_0$ onto $W=\mathfrak a_0/\mathfrak a_G$), and a
finite set `weyl` of linear maps of $W$ (the Weyl group $W_0$ of
$(G,A_0)$). The file does not require the data to be a Cartan decomposition,
`height` to be a homomorphism, or `weyl` to be a group; for the actual data
these hold.

- `hull T` is the convex hull in $W$ of the points $wT$, $w$ in `weyl`. For
  the actual Weyl group this is $S_{M_0}(T)$: the points $T_{P_0}$ of the
  $(G,M_0)$-orthogonal set attached to $T$ are its Weyl images.
- `truncationSet T` is the set of $k_1mk_2$ with $k_1,k_2\in$ `K`,
  $m\in$ `M₀` and `height m ∈ hull T`.
- `truncation T` is its indicator function $u(x,T)$, with values in
  $\{0,1\}\subset\mathbb C$ (`truncation_apply`).

Arthur regards $u(x,T)$ as a function on $A_G(F)\backslash G(F)$, with $m$
in $A_G(F)\backslash M_0(F)$. Here it is a function on $G$. For the actual
data it is invariant under $A_G(F)$, since $H_0$ maps $A_G(F)$ into
$\mathfrak a_G$, and this file does not use that.

## The truncated kernel

`truncatedKernel ν νC D f₁ f₂ T` is Arthur's (3.3),
$$K^T(f)=\int_{G(F)/C}K(x,x)\,u(x,T)\,d\nu_C(x),\qquad C=A_G(F)Z(F),$$
for a measure `νC` on `G ⧸ C`, meant to be the Haar measure on $G(F)/C$.
The integrand is again evaluated at the representatives `out`. The file does
not prove that the integrand is invariant under $C$; for the actual data this
follows from the equivariance of $f_1,f_2$ and the invariance of the Haar
measure on $G(F)/Z(F)$. For large $T$, $u(\cdot,T)$ is the characteristic
function of a large compact set modulo $C$, and Arthur notes that the
integral converges. The file does not prove this.

## The preliminary distribution

For $\delta>0$, Arthur's Proposition 4.5 gives positive $C$ and $\varepsilon$ with
$|K^T(f)-J^T(f)|\le Ce^{-\varepsilon\|T\|}$ when $d(T)\ge\delta\|T\|$. Here
$d(T)$ is the minimum of the simple roots at $T$ in the chosen chamber. By (6.5) and
Proposition 6.1, $J^T(f)$ is an exponential polynomial
$\sum_\nu p_\nu(T,f)e^{\nu(T)}$ in $T$. The distribution is its constant term
$\widetilde J(f)=p_0(0,f)$. By Remark 2 on p. 47 it does not depend on the chamber used.
In (12.13) and (12.16) this distribution includes contributions from proper
parabolics. Isolating the term for $Q=G$ gives the final distribution $J(f)$
used in the ordinary local trace formula. This file stops before that step.

When $W=0$, `localDistribution ν νC D Λ α δ f₁ f₂` evaluates
`truncatedKernel ν νC D f₁ f₂` at zero (`localDistribution_of_subsingleton`).
There is a single truncation parameter, the Weyl hull for the actual data
is $\{0\}$ and the Cartan decomposition makes the cutoff identically one.
The sole character is trivial, so evaluation gives the constant term.
No limit at infinity exists as a determining prescription in this space.

For nonzero $W$, `localDistribution ν νC D Λ α δ f₁ f₂` is
`constantTerm Λ (regionFilter Λ α δ) (fun T => truncatedKernel ν νC D f₁ f₂ T)`,
with the definitions of the module `ConstantTerm`:

- `Λ` is the set of admissible truncation parameters: the lattice of $T$ for
  $p$-adic $F$, and all of $W$ for real $F$.
- `α` is the family of simple roots of the chamber, as linear forms on $W$.
- `regionFilter Λ α δ` is the filter of $T\in\Lambda$ with
  $\|T\|\to\infty$ and $\delta\|T\|\le\alpha(T)$ for every simple root
  $\alpha$, the region of Proposition 4.5. The intended use takes $\delta>0$
  small enough for a nonzero direction $T_0$ to satisfy all the inequalities
  strictly. For arbitrary input the filter may be bottom, in which case the
  choice has no intrinsic meaning.
- `constantTerm` is the constant term of an exponential polynomial with
  finite-order characters to which $T\mapsto K^T(f)$ tends along this filter.
  It is $0$ if no such exponential polynomial exists.

This file does not prove that the constant term exists: for $f_1,f_2$ in the
Hecke algebra (and $Z=1$) that is Arthur's Propositions 4.5 and 6.1. It also does not prove that the constant term is unique. The
module `ConstantTermUniqueStatement` states uniqueness along this filter as
`UniqueConstantTermStatement`, and `constantTerm_eq` in `ConstantTerm` shows
that the chosen value is then the constant term of every asymptotic
exponential polynomial. The lemma `localDistribution_eq_of_hasConstantTerm`
applies this fact to the truncated kernel in positive rank under explicit
existence and uniqueness hypotheses.
