# Pairing twisted indices along a large orbit: proof

`Langlands.TraceFormula.GeometricKernel.Adelic.orbitPairing` proves
[`OrbitPairingStatement`](OrbitPairing.md). The statement is an auxiliary
criterion in Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`, file
`1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, lines
9592–9605 and 9885–9921, used in the proof of Theorem 9.1.2 there. The
proof below is a direct estimate with explicit constants. It uses no
compactness argument.

The helper lemmas are in the namespace `Adelic.OrbitPairingProof`.

## Notation

- $\Delta$ is the set of simple relative roots `simpleRelativeRoots i ν`, and
  $n$ is the number of its elements, the cardinality of
  `ArthurRelative.standardIndex hG hi ν Δ`.
- `size H` is $\|H\|=\sum_{\alpha\in\Delta}|\alpha(H)|$. Then
  $|\alpha(H)|\le\|H\|$ for $\alpha\in\Delta$ (`abs_eval_le_size`), and the
  norm is subadditive (`size_add_le`, `size_sub_le`).
- $\varpi_\alpha$ is the full weight
  `ArthurRelative.weight hG hi ν D Δ α`, and $\varpi^Q_\alpha$ is the weight
  `ArthurRelative.weight hG hi ν D Q α` of the coroot subspace of $Q$.
  $X_Q$ is `ArthurRelative.levelProjection hG hi ν D Q X`.
- $\sigma$ is the based permutation `b.perm` of $\Delta$, $\operatorname{ord}$
  is its order, and for an orbit $o$ the orbit average `orbitWeight` is
  $|o|^{-1}\sum_{\beta\in o}\varpi_\beta$. $\Delta_I$ is `roots σ I`.
- $a_I$ is `relativeCoefficient hG hi D b Q I (H - p)`. It equals
  $\tau^{P}_Q(X_Q)\,\hat\tau_I(X)$ for $X=H-p$ when $Q\subseteq\Delta_I$, and
  $0$ otherwise.

## Permutations

`abs_sub_pow_le`: suppose $|f(a)-f(\sigma a)|\le e$ for all $a$. Then
$|f(a)-f(\sigma^m a)|\le me$, by induction on $m$.
`abs_sub_le_of_sameCycle`: for a permutation of a finite type,
$|f(a)-f(x)|\le\operatorname{ord}(\sigma)\,e$ whenever $a$ and $x$ lie on one
cycle. The proof writes $x=\sigma^m a$ with $m<\operatorname{ord}(\sigma)$.

## Linear estimates

- `weight_bound`: there is $K\ge1$ with $|\varpi_\alpha(H)|\le K\|H\|$ for
  all $\alpha\in\Delta$. The full weight is
  $\varpi_\alpha(H)=\sum_k M_{\alpha k}\,\alpha_k(H)$, where $M$ is the
  inverse of the Cartan block `ArthurCombinatorics.cartanBlock`. One may take
  $K=1+\sum_{a,k}|M_{ak}|$.
- `sub_levelProjection_eq_sum`:
  $X-X_Q=\sum_{\beta\in Q}\varpi^Q_\beta(X)\,\beta^\vee$.
- `eval_sub_levelProjection_nonneg`: let $\varpi^Q_\beta(X)\le0$ for all
  $\beta\in Q$. Then $\alpha(X)\ge\alpha(X_Q)$ for every
  $\alpha\in\Delta\setminus Q$. Each term $\varpi^Q_\beta(X)\,\alpha(\beta^\vee)$
  is a product of two nonpositive numbers, because the off-diagonal Cartan
  entries are nonpositive (`RelativeRootReflectionData.simple_pairing_nonpos`).
- `eval_levelProjection_of_mem`: $\beta(X_Q)=0$ for $\beta\in Q$.
  `weight_qpart_of_mem` and `weight_qpart_of_not_mem`: the full weights of
  $X-X_Q$ are $\varpi^Q_\beta(X)$ for $\beta\in Q$, and $0$ off $Q$.
- `qform` is the coroot form $q_d(H)=\sum_k d_k\,\varpi_k(H)\,\alpha_k(H)$.
  `qform_dominates` gives $d_k>0$ and $\Lambda\ge1$ with
  $\alpha_k(H)^2\le\Lambda\,q_d(H)$ for all $H$ and $k$. Take a Weyl-invariant
  inner product $C$ from `relativeRealCoroot` and put
  $d_k=C(\alpha_k^\vee,\alpha_k^\vee)/2$. By `two_mul_form`,
  $2C(v,\alpha^\vee)=\alpha(v)\,C(\alpha^\vee,\alpha^\vee)$. With
  $z=H-H_\Delta$ this gives $q_d(H)=C(z,z)$. Expanding
  $C\bigl(z-\tfrac{\alpha_k(H)}2\alpha_k^\vee,\,
  z-\tfrac{\alpha_k(H)}2\alpha_k^\vee\bigr)\ge0$ gives
  $\alpha_k(H)^2C(\alpha_k^\vee,\alpha_k^\vee)/4\le C(z,z)$. One may take
  $\Lambda=1+\sum_k4/C(\alpha_k^\vee,\alpha_k^\vee)$.
- `size_sq_le`: $\|H\|^2\le n^2\Lambda\,q_d(H)$, by Cauchy–Schwarz
  (`sq_sum_le_card_mul_sum_sq`).
- `qpart_bound`: suppose $\beta(X)\ge-c$ and $\varpi^Q_\beta(X)\le0$ for
  $\beta\in Q$, with $c\ge0$. Then $z=X-X_Q$ satisfies
  $\|z\|\le n^2\Lambda K W c$, where $W=\sum_kd_k$. The terms of $q_d(z)$ off
  $Q$ vanish. On $Q$ they are
  $d_\beta\,\varpi^Q_\beta(X)\,\beta(X)\le-d_\beta\,\varpi_\beta(z)\,c\le
  d_\beta K\|z\|c$. Hence $\|z\|^2\le n^2\Lambda q_d(z)\le n^2\Lambda KWc\,\|z\|$.

## Orbits

- `eval_perm_map`: $\alpha_{\sigma a}(b\cdot u)=\alpha_a(u)$ for the action of
  $b$ on the cocharacter space. `roots_insert`:
  $\Delta_{I\cup\{o\}}=\Delta_{\{o\}}\cup\Delta_I$.
- `weight_step`: suppose $|\alpha_a(v)-\alpha_{\sigma a}(v)|\le e$ for all
  $a\in\Delta$. Then $|\varpi_a(v)-\varpi_{\sigma a}(v)|\le Kne$. Put
  $u=v-v_\Delta$, which has the same simple root values and full weights as
  $v$. `ProjectionProof.weight_perm` gives
  $\varpi_{\sigma a}(b\cdot u)=\varpi_a(u)$, so the difference is
  $\varpi_{\sigma a}(b\cdot u-u)$. Each simple root value of $b\cdot u-u$ is
  one of the given differences.
- `orbitWeight_close`: if the full weights move by at most $E$ per step of
  $\sigma$, an orbit average differs from the weight of each member by at most
  $\operatorname{ord}(\sigma)E$. `abs_eval_sub_le_of_mem_roots` is the same
  statement for the simple root values along an orbit.

## Coefficients

- `active_facts`: if $a_I\ne0$ then $Q\subseteq\Delta_I$,
  $\beta(X_Q)>0$ for $\beta\in\Delta_I\setminus Q$, and every orbit average
  outside $I$ is positive at $X$.
- `coefficient_insert`: suppose the roots of an orbit $o$ avoid $Q$ and are
  positive at $X_Q$, and the orbit average of $o$ is positive at $X$. Then
  $a_I=a_{I\cup\{o\}}$. The tests of $\tau^P_Q$ on the new roots and of
  $\hat\tau$ on $o$ are exactly these hypotheses.

## First part

`part_one` applies `levi_root_lower` with $r=\|T_1\|+\|p\|+1$. Let $a_I\ne0$ and
$\alpha\in\Delta_I$. If $\alpha\in Q$ then
$\alpha(H)>\alpha(T_1)\ge-\|T_1\|$. Otherwise $\alpha(X_Q)>0$ by
`active_facts`, and `eval_sub_levelProjection_nonneg` gives
$\alpha(H-p)\ge\alpha(X_Q)$. Hence $\alpha(H)>\alpha(p)\ge-\|p\|$. The
constant $r$ depends only on $T_1$, $p$ and the fixed data.

## Second part

`large_orbit` fixes $d$, $t_0$ and $C\ge0$. It assumes there is some $I$
with positive roots at $X_Q$ on $\Delta_I\setminus Q$ and with orbit
averages at $X$ at least $-C$ outside $I$.
Write $S_T=\|T_1\|$, $S_p=\|p\|$ and
$\operatorname{ord}=\operatorname{ord}(\sigma)$. The constants are

$$
\begin{aligned}
C_1&=n^2\Lambda KW(S_T+S_p), & e_0&=|d|+2S_p, & e_1&=e_0+2C_1,\\
E_3&=\operatorname{ord}\,Kne_0+KC_1+C, & L&=n^3\Lambda, &
L_k&=L(1+W)K,\\
Z&=\operatorname{ord}\,e_1+C_1+S_p+E_3+\max(1,t_0)+1, &
B&=2L_kZ+C_1+S_p+4L_k+1. &&
\end{aligned}
$$

None of them depends on $Q$ or $H$. Let $X=H-p$, $y=X_Q$ and $z=X-y$, and
suppose some $|\alpha(H)|>B$.

1. On $Q$ the roots satisfy $\beta(X)\ge-(S_T+S_p)$, so `qpart_bound` gives
   $\|z\|\le C_1$. Then $\|H\|\le s+C_1+S_p$ with $s=\|y\|$, and so
   $s>2L_kZ+4L_k+1$.
2. Choose $k\in\Delta$ maximizing $d_k\,\varpi_k(y)\,\alpha_k(y)$. Then
   $s^2\le n^2\Lambda q_d(y)\le L\,d_k\,\varpi_k(y)\,\alpha_k(y)$, so this
   largest term is positive. Also $k\notin Q$, since $\alpha_k(y)=0$ on $Q$.
3. The hypotheses give one-step bounds $e_0$ for the simple roots at $X$.
   `weight_step` and `orbitWeight_close` show that the orbit average of the
   orbit $o$ of $k$ at $X$ is at least $\varpi_k(y)-E_3+C$, using
   $|\varpi_k(z)|\le KC_1$.
4. Both factors $\varpi_k(y)$ and $\alpha_k(y)$ are positive. If
   $k\in\Delta_I$, then $\alpha_k(y)>0$ by hypothesis. Otherwise
   $o\notin I$, so the orbit average is at least $-C$. The absolute
   comparison in step 3 also bounds the average above by
   $\varpi_k(y)+E_3-C$, giving $\varpi_k(y)\ge-E_3$. A
   nonpositive $\varpi_k(y)$ would then give $s\le L(1+W)E_3\le L_kZ$, a
   contradiction.
5. With $|\varpi_k(y)|\le Ks$ and $|\alpha_k(y)|\le s$, the bound in step 2
   gives $s\le L_k\alpha_k(y)$ and $s\le L_k\varpi_k(y)$. Put
   $t=s/(2L_k)$. Then $t>Z$, and both $\alpha_k(y)$ and $\varpi_k(y)$ are at
   least $2t$.
6. The simple roots at $y$ have one-step bounds $e_1$. By
   `abs_eval_sub_le_of_mem_roots`, every root $\beta$ of $o$ has
   $\beta(y)\ge2t-\operatorname{ord}\,e_1>0$. So $o$ avoids $Q$, its roots
   are positive at $y=X_Q$, and its orbit average at $X$ is at least
   $2t-E_3+C>C$.
7. For the bounds, $\beta(H)=\beta(y)+\beta(z)+\beta(p)\ge t$ on $o$, and
   $t\ge\max(1,t_0)$. For every simple root,
   $|\alpha(H)|\le\|H\|\le2L_kt+C_1+S_p\le Bt$.

`part_two` takes $C=0$ and supplies the two hypotheses from `active_facts`.
The resulting strict positivity allows `coefficient_insert` to give
$a_I=a_{I\cup\{o\}}$ for every $I$ omitting $o$.

## Main theorem

`orbitPairing` takes $r=\|T_1\|+\|p\|+1$ before $d$ and $t_0$ are chosen.
The first conclusion is `part_one`. For given $d$ and $t_0$ the constant $B$
comes from `part_two`, which gives the second conclusion.
