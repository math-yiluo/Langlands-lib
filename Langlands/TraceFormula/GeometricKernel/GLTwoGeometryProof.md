# Separation and the number of rational terms in the GL₂ cusp: proof

`GLTwo.geometryStatement` proves [GeometryStatement](GLTwoGeometry.md) for
$G=\mathrm{GL}_{2/\mathbb Q}$, the rank-one instance of the height and
Siegel reduction estimates in Labesse–Waldspurger, *La formule des traces
tordue*, `labesse-waldspurger-2012-friday-morning-seminar`, file
`1204.2888.tex`, lines 5641–5658, 6104–6116 and 6147–6158. The proof follows
the route sketched on the statement page. The hypothesis `CutoffStatement` is
not used. The two facts the proof needs from it are the published lemmas
`GLTwo.mem_borel_iff` (Borel points are the upper triangular rational matrices)
and `GLTwo.rootHeight_centre_mul` (the positive centre leaves the height
unchanged) of `GLTwoCutoffProof`.

All declarations are in the namespace
`Langlands.TraceFormula.GeometricKernel.GLTwo`. Matrix indices are zero-based,
as in Lean. $E$ denotes `GeneralLinearGroupPoints.adelicHomeomorph ℚ 2`,
$a(u)$ denotes `ray u`, $h$ denotes `rootHeight`, and $S(C,u)$ is the set of
points $b\,a(u)k$ with $b,k\in C$ and $E(b)_{10}=0$ (`InSiegel C u`).

## Heights of triangular products

- `matrixRootHeight`: on adelic matrices,
  $H(g)=\log\|g\|_0-\log\|g\|_1$ for the Iwasawa logarithms `iwasawaLog`.
  `rootHeight_eq` gives $h(x)=H(E(x))$.
- `iwasawaLog_upperTriangular_mul`, `matrixRootHeight_upperTriangular_mul`:
  by `iwasawaNorm_mul_left`, an adelic upper triangular left factor $b$
  multiplies $\|g\|_i$ by the idele norm of $b_{ii}$, so
  $H(bg)=H(b)+H(g)$.
- `rayBorel`, `adelicHomeomorph_ray`, `matrixRootHeight_rayBorel`: $E(a(u))$
  is the diagonal matrix of the positive ideles $e^{u/2},e^{-u/2}$, and its
  height is $u$. `continuous_ray` is the first conjunct.
- `rootHeight_siegel`: $h(b\,a(u)k)=h(b)+u+h(k)$ when $E(b)$ is upper
  triangular.
- `exists_matrixRootHeight_mul_sub_le`: for compact $K$ there is $c\ge0$ with
  $|H(gk)-H(g)|\le c$ for all $g$ and $k\in K$. The spherical weights with
  exponents $(1,-1)$ and $(-1,1)$ are $e^{H}$ and $e^{-H}$
  (`iwasawaWeight_eq_exp_sum`). `exists_iwasawaWeight_mul_le_of_isCompact`
  bounds their change under right translation by $K$.
- `exists_matrixRootHeight_rational_mul_le`: there is $c'\ge0$ such that
  $H(rb)\le c'-H(b)$ for every rational $r$ with $r_{10}\ne0$ and every adelic
  upper triangular $b$. Write $rb=b'k'$ in Iwasawa form
  (`exists_isStandardIwasawaFactorization`). Comparing lower left entries
  gives $r_{10}b_{00}=b'_{11}k'_{10}$, so $k'_{10}$ is an idele. By the
  product formula (`IdeleAbsoluteValue.full_diagonalUnits`) its norm is
  $|b_{00}|/\|rb\|_1$. The finite components of the entries of the standard
  compact have norm at most $1$, and its archimedean components are bounded
  by some $M\ge1$ (`exists_standardCompact_entry_bound`). Hence
  $\log|b_{00}|-\log\|rb\|_1\le\log M$. The determinant norm of $r$ is $1$,
  so $\|rb\|_0\|rb\|_1=|b_{00}||b_{11}|$. Combining the two gives
  $H(rb)\le 2\log M-H(b)$.

## Height estimates (third conjunct)

`exists_siegel_height_bounds`: let $C$ be compact and let $L_1\ge0$ bound
$|h|$ on $C$. Take $c$ from `exists_matrixRootHeight_mul_sub_le` for $E(C)$,
$c'$ as above, and $L=\max(2L_1,\,L_1+c+c')$. For $x=b\,a(u)k\in S(C,u)$,
`rootHeight_siegel` gives $|h(x)-u|\le 2L_1$. A rational point $g$ outside
`borel` has $r_{10}\neq0$ for its matrix $r$ (`rationalSubgroupEquiv_entry_ne_zero`,
from `mem_borel_iff` and `mem_upperTriangularSubgroup_of_entry`). Since
$E(gx)=r\cdot(E(b)\,E(a(u)))\cdot E(k)$, the two lemmas above give
$h(gx)\le c+c'-(h(b)+u)\le L-u$.

## Siegel covering (second conjunct)

`exists_siegel_covering` applies `PrimitiveAdelicHeight.exists_rational_parabolic_blockSiegel`
to the one-block shape `oneBlock`. It gives compact sets $L_0,R_0$, with
$L_0$ upper triangular, and a bound $t$. Every adelic $g$ is then
$\delta^{-1}\,l\,\mathrm{diag}(e^{v_0},e^{v_1})\,k$ with $\delta$ rational,
$l\in L_0$, $k\in R_0$ and $v_1-v_0\le t$.
`positiveDiagonal_eq_scalar_mul_ray` writes the positive diagonal as the
central scalar $e^{(v_0+v_1)/2}$ times $E(a(v_0-v_1))$. The element
$E^{-1}(e^{-(v_0+v_1)/2}\,\delta)$ is a positive central scalar times a
rational point. By `GeneralLinearGroupPoints.map_canonicalRationalSubgroup`
it lies in `canonicalRationalSubgroup`. It moves $x$ into
$S(E^{-1}(L_0\cup R_0),\,v_0-v_1)$ with $v_0-v_1\ge -t$.

## Counting rationals

- `rationalPairs`, `rationalPairs_discreteTopology`: $\mathbb Q$ embedded
  diagonally in $\mathbb R\times\mathbb A_f$ is discrete. The open set
  $\{|a|<1\}\times\prod_p\mathbb Z_p$ meets it only in $0$.
- `exists_rational_count`, `exists_rational_count_set`: for compact
  $K\subseteq\mathbb A_f$ there is $B\ge0$ such that, for every $R\ge0$, at
  most $B(1+R)$ rationals $q$ satisfy $|q|\le R$ and $q\in K$. This is
  `Langlands.Analysis.discreteProductSubgroupCounting` in dimension one.

## Support count (fourth conjunct)

- `exists_siegel_borel`: for compact $C,D$ there is $u_1\ge0$ such that for
  $u\ge u_1$, $x,y\in S(C,u)$, $z$ in the positive centre and
  $z\,x^{-1}gy\in D$, the rational point $g$ lies in `borel`. The point $z$
  is central (`centre_commute`), and by `rootHeight_centre_mul` it does not
  change heights. So $h(gy)=h(x\,d)$ with $d=z\,x^{-1}gy\in D$. The
  compact-translation bound gives $h(x\,d)\ge u-L-c$. If $g\notin$ `borel`,
  the height estimate gives $h(gy)\le L-u$. These contradict each other once
  $u\ge L+c+1$.
- `siegel_entries`: let $g$ in `borel` satisfy $z\,x^{-1}gy=d\in D$ with
  $x=b_1a(u)k_1$, $y=b_2a(u)k_2$ and $z$ the scalar of the positive idele
  $t$. Then $E(g)=t^{-1}\,E(b_1)\,(A N A^{-1})\,E(b_2)^{-1}$ with
  $A=E(a(u))$. The middle factor $N=E(k_1)E(d)E(k_2)^{-1}$ lies in the compact
  set `middleSet C D`. The triple $\theta=(E(b_1),N,E(b_2)^{-1})$ lies in the
  compact set `tripleSet C D` (`isCompact_tripleSet`). The determinant norm
  of $g$ is $1$, so $t^2$ is the determinant norm of the product of $\theta$.
  Since the matrix $r$ of $g$ has $r_{10}=0$,
  `upperTriangular_triple_entries` and `diagonal_conj_apply` express its
  entries through $\theta$. With $c=t^{-1}$ (as an adele),
  $r_{00}=c\cdot$`entry00 θ`, $r_{11}=c\cdot$`entry11 θ` and
  $r_{01}=c\,(\texttt{entry01a}\ \theta+e^u\,\texttt{entry01b}\ \theta)$.
  Here $e^u$ is the positive idele `fullExp u`, whose finite part is $1$.
- `exists_centre_inv_bound`: the inverse determinant norm is continuous on
  the compact set `tripleSet C D`, which bounds $t^{-1}$ by some $T\ge1$.
- `exists_siegel_count`: the four entry functions are continuous. On
  `tripleSet C D` their archimedean components are bounded
  (`exists_infiniteProjection_bound`), and their finite components range over
  compact images. By
  `entry_count_data`, each of $r_{00}$, $r_{11}$, $r_{01}$ is a rational
  number. Its finite image is the finite part of the corresponding entry
  function: for $r_{01}$ the finite part of
  `entry01a θ + entry01b θ`, because the finite parts of $c$ and $e^u$ are $1$.
  Its absolute value is at most $T$ times the archimedean bound, that is
  $T(A_a+e^uA_b)$ for $r_{01}$. `exists_rational_count_set` gives finite sets
  $S_{00},S_{01},S_{11}$ of sizes $O(1)$, $O(e^u)$ and $O(1)$ for $u\ge0$.
  For $u\ge u_1$ every relevant $g$ is in `borel`. On such $g$, the map
  $g\mapsto(r_{00},r_{01},r_{11})$ into $S_{00}\times S_{01}\times S_{11}$ is
  injective, since $r_{10}=0$. So the set of relevant $g$ is finite, consists of
  Borel points and has at most $K_0e^u$ elements. Taking
  $M=\max(K_0,u_1)$ gives the fourth conjunct.

`geometryStatement` assembles `continuous_ray`, `exists_siegel_covering`,
`exists_siegel_height_bounds` and `exists_siegel_count`.
