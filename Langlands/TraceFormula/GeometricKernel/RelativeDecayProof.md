# Rapid decay of the signed relative kernel: the proof

`Langlands.TraceFormula.GeometricKernel.Adelic.relativeDecay` proves
[`Adelic.RelativeDecayStatement`](RelativeDecay.md) from its four hypotheses
`OrbitPairingStatement`, `SiegelSupportStatement`, `KernelGrowthStatement` and
`RadicalDecayStatement`.

Notation. $\Delta$ is the set of simple relative roots, $\sigma$ the permutation
`b.perm` of $\Delta$, and an index $J$ is a set of $\sigma$-orbits with root set
`roots σ J`. For $x$ in the Siegel set, $H=H_0(x)$ is `height hi hK hρ x` and
$H_\rho$ is `RepresentationGrowth.adelicHeight F G ρ`. Write
$a_J=$ `relativeCoefficient hG hi D b Q J (H - p)` and
$K_J=$ `kernel i ν hG (roots σ J) θ ω f s x x`. By definition `relativeKernel` is
$L=\sum_J(-1)^{e(J)}a_JK_J$, where $e(J)$ (`exponent σ J`) is the number of
orbits outside $J$.

## Signed coefficients

`pairedDecay` proves the analytic estimate for complex coefficients $c_J$
of norm at most one. They may depend on $Q$, an additional upper index $U$,
and $H-p$. A predicate on $U$ and $H-p$ specifies the region of the estimate.
On that region the hypotheses supply a lower root bound for every active
Levi and the bounded-height or large-orbit dichotomy below, with
$c_J=-c_{J\cup\{o\}}$ when $o\notin J$. The constants in these hypotheses
are uniform in $U$, as is the resulting estimate. In the large-orbit case
the sum of the two terms is $c_J(K_J-K_{J\cup\{o\}})$.

`relativeDecay` takes $c_J=(-1)^{e(J)}a_J$, independent of $U$, and allows
every height. The coefficient bound follows from `norm_relativeCoefficient_le`.
The two hypotheses come from `OrbitPairingStatement`, with the change of sign
given by `exponent_insert_add_one`. The rest of the proof below describes
`pairedDecay` in this specialization.

## Auxiliary lemmas

*Combinatorics.* `exponent_insert_add_one`: for an orbit $o\notin J$,
$e(J\cup\{o\})+1=e(J)$, since the complement of $J$ is the complement of
$J\cup\{o\}$ with $o$ added. `roots_insert_diff_subset`: the roots of
$J\cup\{o\}$ outside those of $J$ lie in the orbit $o$.
`sum_eq_sum_filter_insert`: a sum over all subsets of a finite type equals the sum,
over the subsets $J$ not containing $o$, of $g(J)+g(J\cup\{o\})$; the bijection
`Finset.sum_nbij'` is $J\mapsto J\setminus\{o\}$ with inverse $J\mapsto J\cup\{o\}$.

*The rational sums.* `rationalSum_eq_mul` pulls the unimodular factor $\omega(y)$
out of `rationalSum`. `norm_rationalSum_parabolic` shows that the norm of the
rational sum over $P_J(F)$ with mask $s$ and the character $\omega$, at $(x,x)$ and
radical variable $n$, equals the norm of the rational sum over $G(F)$ with the
trivial character and mask $s\cap P_J(F)$ at $(x,nx)$ and $n=1$: both are
`tsum_subtype` over the corresponding indicator functions, and $P_J(F)\subseteq
G(F)$ (`parabolic_le_rational`). This is the expression bounded in
`KernelGrowthStatement`.

*Mass of the quotient measure.* `normalizedRationalQuotientHaarMeasure_univ_le_one`:
the measure `normalizedRationalQuotientHaarMeasure` is the quotient Haar measure
scaled by the inverse of its total mass, so its total mass is at most one (it is
$0$ when the quotient mass is $0$ or $\infty$, and $1$ otherwise).
`norm_integral_le_of_measure_univ_le_one` then bounds an integral against such a
measure by any pointwise bound $M\ge0$ of the integrand. Hence
(`norm_kernel_le`) a bound $M$ for the rational sums at all radical points
$n\in N_J(\mathbb A)$ bounds $\|K_J\|$. No compactness of $N_J(F)\backslash
N_J(\mathbb A)$ is used.

*Polynomial bound.* `exists_kernel_bound` applies `KernelGrowthStatement` with
the smooth dimension of `hG.smoothDimension_spec`, takes the order-zero estimate
(the empty word of directional derivatives) and combines it with the two previous
lemmas: there are $B_K\ge0$ and $e_K$ such that
$\|K_J\|\le B_KH_\rho(x)^{e_K}$ for every $J$, $\omega$, $s$ and $x$.

*An active summand.* `exists_of_kernel_ne_zero`: if $K_J\ne0$, there are $d\in
P_J(F)\cap s$, $n\in N_J(\mathbb A)$ and $z$ in the canonical split centre with
$f(z\,x^{-1}d\,\theta(nx))\ne0$. Otherwise every rational sum vanishes, since the
central average `average hG f` is an integral of zero, and so does the kernel.

*Heights on Siegel sets.* `mem_siegelSet_empty`: a point of
`siegelSet hi hK hρ C Q T₁` lies in `siegelSet hi hK hρ C ∅ 0`, as the chamber
condition over the empty set is vacuous (`mem_siegelSet_iff`).
`exists_siegel_height_bound`: there are $A\ge1$ and $\kappa\ge0$ such that every
norm-one $x$ in `siegelSet hi hK hρ C ∅ 0` with $|\alpha(H_0(x))|\le M$ for all
$\alpha\in\Delta$ satisfies $H_\rho(x)\le Ae^{\kappa M}$. The proof writes
$x=n\,m\,a\,k$ with $n$ in the compact unipotent factor, $m$ in the compact
norm-one Levi factor, $a$ in the positive real torus and $k\in K$, with
$H_0(x)=H_0(a)$ (`exists_height_eq_of_mem_siegelSet`). The factor $a$ has norm
one, since $x$, $n$ (unipotent radical, `characterLog_eq_zero_of_isUnipotent`),
$m$ and $k$ (`characterLog_eq_zero_on_compactSubgroup`) have zero character
logarithm. So the restricted ambient characters are trivial on $a$
(`normCharacter_restrict_eq_one_of_map_mem_normOne`), and the simple roots take
the values $\alpha(H_0(a))$ (`eval_height_positiveTorusMap`). Since the simple
roots and the restricted ambient characters span the rational character space
(`simpleRelativeRoots_restrictedCharacters_ratSpan_eq_top`),
`RepresentationGrowth.adelicPositiveTorusLogHeightBound` gives
$H_\rho(a)\le C_0e^{r_0M}$. Submultiplicativity of $H_\rho$
(`adelicHeight_mul_le`) and its boundedness on the three compact factors
(continuity, `continuous_adelicHeight`) give the bound.

*Coefficients.* `norm_relativeCoefficient_le`: $|a_J|\le1$, because the twisted
coefficient is a product of characteristic functions.

## Choice of constants

The constants are chosen in this order from the fixed data, $T_1$, $p$ and $m$:

1. $r>0$ from `OrbitPairingStatement` at $(T_1,p)$;
2. $c$ from `SiegelSupportStatement` for the compact set $\Omega=\operatorname{tsupport}f$
   (compact since $f$ has compact support) and $r$;
3. $c_0$ and $e$ from `RadicalDecayStatement` at $r$;
4. $B_0>0$ from `OrbitPairingStatement` with $d=c$ and $t_0=c_0$;
5. $A,\kappa$ from `exists_siegel_height_bound` and $B_K,e_K$ from
   `exists_kernel_bound`;
6. $m'=\lceil(e+m)\kappa B_0\rceil$ and the constant $B_r$ of
   `RadicalDecayStatement` at order $m'$.

With $H_b=Ae^{\kappa B_0}$ and $N$ the number of indices, the proof takes
$$B=N\bigl(B_KH_b^{\,e_K+m}+B_rA^{e+m}\bigr).$$

## The estimate

Let $x$ be a norm-one point of the truncated Siegel set. The Siegel decomposition
gives $\alpha(H-T_1)>0$ for $\alpha\in Q$, and the truncation gives the weight
condition, so `OrbitPairingStatement` applies to $H$: every $J$ with $a_J\ne0$
satisfies $\alpha(H)\ge-r$ on its roots, and the dichotomy holds. If $L=0$ there is
nothing to prove. Otherwise some $J=I$ has $a_I\ne0$ and $K_I\ne0$. By
`exists_of_kernel_ne_zero` and `subset_tsupport`, the active element
$z\,x^{-1}d\,\theta(nx)$ lies in $\Omega$, so the first conclusion of
`SiegelSupportStatement` gives $|\alpha(H)-(\sigma\alpha)(H)|\le c$ for all simple
roots. The dichotomy of `OrbitPairingStatement` now gives one of two cases.

*Bounded heights.* If $|\alpha(H)|\le B_0$ for all $\alpha\in\Delta$, then
$H_\rho(x)\le H_b$, each of the $N$ terms has norm at most
$B_KH_\rho(x)^{e_K}$, and
$\|L\|H_\rho(x)^m\le NB_KH_b^{\,e_K+m}$.

*A large orbit.* Otherwise there are an orbit $o$ and $t\ge\max(1,c_0)$ with
$\alpha(H)\ge t$ on the roots of $o$, $|\alpha(H)|\le B_0t$ on $\Delta$, and
$a_J=a_{J\cup\{o\}}$ whenever $o\notin J$. Then $H_\rho(x)\le Ae^{\kappa B_0t}$.
Grouping the sum by `sum_eq_sum_filter_insert`, the two terms of a pair
$J$, $J\cup\{o\}$ have opposite signs (`exponent_insert_add_one`) and the same
coefficient, so their sum is $\pm a_J(K_J-K_{J\cup\{o\}})$. If $a_J=0$ it
vanishes. Otherwise $a_{J\cup\{o\}}\ne0$, so $\alpha(H)\ge-r$ on the roots of
$J\cup\{o\}$, the added roots lie in $o$ (`roots_insert_diff_subset`) where
$\alpha(H)\ge t\ge c_0$, and `RadicalDecayStatement` at order $m'$ gives
$$\|K_{J\cup\{o\}}-K_J\|\le B_rH_\rho(x)^ee^{-m't}.$$
Hence the pair contributes at most
$B_rA^{e+m}e^{(e+m)\kappa B_0t-m't}H_\rho(x)^{-m}\le B_rA^{e+m}H_\rho(x)^{-m}$,
because $m'\ge(e+m)\kappa B_0$ and $t\ge0$. There are at most $N$ pairs, so
$\|L\|H_\rho(x)^m\le NB_rA^{e+m}$.

In both cases $\|L\|H_\rho(x)^m\le B$.

## Origin

The argument follows the outline in [`RelativeDecay.md`](RelativeDecay.md):
Labesse–Waldspurger, *La formule des traces tordue* (folder
`labesse-waldspurger-2012-friday-morning-seminar`, file `1204.2888.tex`,
lines 9592–9605, 9833–9862 and 9885–9921), where the alternating sum of
Proposition 9.1.1 is controlled by pairing parabolics along a large orbit. In
the Lean proof, the bound of a kernel by its rational sums uses only that the
normalized quotient measure has total mass at most one.
