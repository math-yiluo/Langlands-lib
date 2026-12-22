# Compact finiteness and central invariance of the twisted strict cutoff

`Langlands.TraceFormula.GeometricKernel.cutoffBounds` proves
[`CutoffBoundsStatement`](CutoffBounds.md). The statement concerns the cutoff
in Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`, file
`1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`, lines
4578–4587, 4688–4697, 4726–4732 and 9513–9519. The proof below follows the
route given on the statement page.

Notation: $\Delta$ is the set of simple relative roots, $H$ the minimal height
`ArthurTruncation.height hi hK hρ`, $w_\beta$ the full fundamental weight
`ArthurRelative.weight hG hi ν D Δ β`, and for an orbit $O$ of $\sigma$ the
orbit average `orbitWeight` is $|O|^{-1}\sum_{\beta\in O}w_\beta$. The cutoff
is $\mathrm{cut}(x)=\hat\tau(H(x)-p)$, where `TwistedParabolic.tauHat` is $1$
if every orbit average outside $I$ is strictly positive and $0$ otherwise. Write
$J$ for `roots σ I`, the union of the orbits in $I$.

The helper lemmas are in the namespace `CutoffBoundsProof`.

## Elementary facts about the twisted cutoff

- `mem_members_iff`: $a$ is a member of the orbit $O$ if and only if
  $a\in\Delta$ and the orbit of $a$ is $O$. This unfolds `members` as the
  finite set of `roots σ {O}`.
- `orbitWeight_apply` writes the orbit average as
  $|O|^{-1}\sum_{a\in O}w_a(v)$.
- `tauHat_ne_zero_iff`: $\hat\tau(v)\ne 0$ if and only if every orbit average
  outside $I$ is positive at $v$. `tauHat_eq_zero_or_one`: $\hat\tau$ takes only
  the values $0$ and $1$. This gives the norm bound $\|\mathrm{cut}(x)\|\le 1$
  directly.

## Measurability

`continuous_orbitWeight_height` shows that $x\mapsto$ (orbit average of
$H(x)-p$) is continuous. The proof is by
`Idempotence.continuous_fullWeight_height` for each member weight, which needs
the generic cocharacter. The simple roots are finite, so there are finitely
many orbits. `measurable_cut` therefore writes the complex cutoff as the
indicator of a finite intersection of open sets
$\{x : 0<\text{orbit average of }H(x)-p\}$ and concludes measurability.

## Central invariance

`exists_height_mul_of_mem_canonicalSubgroup`: let $z$ be in the positive split
centre `RestrictionSplitCentre.canonicalSubgroup F G`. By
`canonicalSubgroup_eq_imageSubgroup`, $z$ is the image of a positive point $a$
of the chosen split component `canonicalComponent F G`. A split component is a
central split torus, so
`IsSplitComponent.exists_commFactor_of_isMaximalSplitTorus` factors it as
$f$ followed by the maximal split torus $i$. Hence $z=i(f(a))$, and
`height_torus_mul` gives $H(zx)=H(z)+H(x)$. Also
`height_splitCentral_mem_rootAnnihilator` puts $H(z)$ in the annihilator of
$\Delta$. `cut_central` then uses
`ArthurRelative.weight_eq_zero_of_mem_rootAnnihilator`: every full weight,
and hence every orbit average, vanishes on $H(z)$. The projection is linear,
so $\hat\tau(H(zx)-p)=\hat\tau(H(x)-p)$.

## Compact finiteness

`finite_ordinary_support` restates
`Idempotence.finite_cutoff_support_on_compact` for an arbitrary set
$J\subseteq\Delta$ rather than a finite subset of `simpleFinset`. The proof
writes $J$ as the coercion of a finite set and substitutes.

`exists_fullWeight_height_rational_mul_le`: for compact $C$ and
$\beta\in\Delta$ there is $B_\beta$ with $w_\beta(H(rx))\le B_\beta$ for all
rational $r$ and all $x\in C$. The proof takes the maximal parabolic with
simple roots $S=\Delta\setminus\{\beta\}$. Ordinary compact finiteness at
parameter $0$ gives a finite set of cosets of $P_S(F)\backslash G(F)$ on
which the cutoff $\mathbf 1[w_\beta(H(\cdot))>0]$ can be nonzero over $C$. On
each of these cosets, continuity of $w_\beta\circ H$ bounds it on the compact
translate of $C$. Off this finite set, $w_\beta(H(\xi x))\le 0$ for the chosen
representative $\xi$. The bound $B_\beta$ is the sum of the positive parts of
the finitely many bounds. For an arbitrary rational $r$, let $\xi$ be the
chosen representative of its coset. Then $\xi r^{-1}\in P_S(F)$, and
`pair_fundamentalWeight_parabolicRational_mul` (with `pair_fundamentalWeight`)
gives $w_\beta(H(rx))=w_\beta(H(\xi x))$, since $\beta\notin S$.

`finite_active` proves the finiteness of the active cosets. Set
$U=\sum_{\beta\in\Delta}\max(B_\beta-w_\beta(p),0)$, so that every
$w_\beta(H(rx)-p)\le U$ on rational translates of $C$, and let $N=|\Delta|$.
Take $v=1\otimes\nu$. `cocharacter_simple_pos` and `fullWeight_pos_of_simple_pos`
give $w_\beta(v)>0$ for all $\beta$. Put
$R=\sum_\beta\max(NU/w_\beta(v),0)$, so $NU\le R\,w_\beta(v)$.

Fix a coset with $\hat\tau(H(\xi x)-p)\ne0$ for some $x\in C$, and let
$a\in\Delta\setminus J$ with orbit $O\notin I$. The orbit average of
$H(\xi x)-p$ over $O$ is positive, so its sum over $O$ is positive. Splitting
off $a$ with `Finset.add_sum_erase` and bounding each of the at most $N$ other
terms by $U$ gives
$$
w_a(H(\xi x)-p) > -NU .
$$
Hence $w_a(H(\xi x)-(p-Rv))=w_a(H(\xi x)-p)+R\,w_a(v)>0$. Every such coset is
active for the ordinary strict cutoff `ArthurRelative.tauHat` of $J$ at
parameter $p-Rv$, so `finite_ordinary_support` gives finiteness. If no root
lies outside $J$, the ordinary cutoff is $1$ and the comparison needs no
inequalities.

## Assembly

`cutoffBounds` introduces the data of the statement and combines
`measurable_cut`, the norm bound from `tauHat_eq_zero_or_one`, `cut_central`
(transported along the cast to `ℂ`) and `finite_active`.
