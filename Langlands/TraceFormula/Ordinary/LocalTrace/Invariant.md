# The two invariant expansions of the local trace formula

James Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`, SHA-256
`47e66b17ffa93aa45ef0be2ccedabfb250685e04521dadcef6874c8dff8e63db`), §6,
pp. 74–77, (6.1)–(6.4) and Proposition 6.1, reformulates the invariant local
trace formula of Arthur, *On elliptic tempered characters*, Acta Math. 171
(1993) (`arthur-1993-elliptic-tempered-characters`, SHA-256
`252586bd9b5a50d81757ffb361c0d1836dabf3a421273066818dd56dab9be2c9`), §3
pp. 94–96 ((3.2), (3.5)) and §4 pp. 98–104 (Proposition 4.1, Theorem 4.2).
The invariant distributions $I_M(\gamma,f)$ of (6.1) are those of Arthur,
*On the transfer of distributions: weighted orbital integrals*
(`arthur-1999-transfer-distributions-weighted-orbital-integrals`, SHA-256
`5eece5d858930ec1a532c6dbeda60003098b043b46274faa429727791066aefc`), §4 and
(9.2).

Let $F$ be a local field, $V=\{v_1,v_2\}$ an index set of order two, and
$f=f_1\times\bar f_2$ a test on $G(F)\times G(F)$ with central character
$\zeta\times\zeta^{-1}$. Arthur's noninvariant distribution $J(f)$ has the
geometric expansion (6.3) and the spectral expansion (6.4). The invariant
distributions $I^L$ are defined from $J^L$ by subtracting proper Levi terms,
and Proposition 6.1 states that the two expansions (6.3) and (6.4) give the
invariant expansions (6.1) and (6.2), which are therefore equal.

This file is the formal part of that argument. It works over one
`LeviSystem` (`Langlands.TraceFormula.Ordinary.LeviDescent`), whose `Levi` are
the actual semistandard Levi subgroups with the Weyl ratios
`weight L M` $=|W_0^M|\,|W_0^L|^{-1}$. The distributions $J^L$, the weighted
orbital integrals, the weighted characters, the classes and parameters with
their measures and the function $i^M(\tau)$ are parameters. The file does not
construct the truncated kernel defining $J$, the test spaces, the maps
$\phi^L_M$, $T_{\mathrm{disc}}(M)$ or $i^M(\tau)$, and it does not prove
(6.3), (6.4), the canonical normalization of the weighted characters or the
integrability of the invariant orbital integrals: these are the hypotheses
`Geometric.Expansion`, `Spectral.Expansion`, `Spectral.Canonical` and
`Geometric.Integrable` of the theorems below.

## Tests and the invariant distributions

A `Tests S` consists of

- `rank M`, standing for $\dim\mathfrak a_M=\dim A_M$;
- a type `Test L` of tests $f_1\times\bar f_2$ on $L(F)\times L(F)$;
- the noninvariant distribution `J L` of the local trace formula for $L$;
- for $M<L$, a map `lift L M h` sending a test on $L(F)\times L(F)$ to a test
  on $M(F)\times M(F)$; it stands for a test whose invariant image is
  $\phi^L_M(f)$, and `Spectral.Canonical` below states the property used.

`sign L M` is $(-1)^{\mathrm{rank}\,M+\mathrm{rank}\,L}$. When `rank` is
$\dim A_M$ and $M\subseteq L$, this is $(-1)^{\dim(A_M/A_L)}$, since
$\dim(A_M/A_L)=\dim A_M-\dim A_L$ has the parity of the sum.
`coeff L M = weight L M * sign L M` is the coefficient
$|W_0^M|\,|W_0^L|^{-1}(-1)^{\dim(A_M/A_L)}$ of (6.1)–(6.4). `sign_mul`,
`coeff_mul` ($c(L,N)c(N,M)=c(L,M)$), `sign_self` and `coeff_self` are proved
from `weight_mul`, `weight_self` and the parity of exponents.

`Tests.invariant` is `subtractProper coeff lift J`, that is, the recursion of
STF III p. 76,
$$J^L(f)=\sum_{M\subseteq L}|W_0^M|\,|W_0^L|^{-1}(-1)^{\dim(A_M/A_L)}\,
\hat I^M(\phi^L_M(f)),$$
solved for the term $M=L$; `invariant_eq` is its unfolding.

`Tests.invariantAt M K` solves the recursion
$K_L(f)=\sum_{M\subseteq N\subseteq L}I_N(\phi^L_N(f))$ without coefficients,
for functionals $K_L$ that enter only for $M\le L$ (the definition replaces
$K_L$ by $0$ otherwise). `invariantAt_of_not_le` proves, by well-founded
induction on $L$, that the result vanishes unless $M\le L$, and
`apply_eq_invariantAt_add` restates the recursion for $M\le L$.

## Geometric side

A `Geometric D` consists of a measurable type `Class M` of diagonal strongly
regular elliptic classes $(\gamma,\gamma)$ of each $M$, a measure `μ M`
($d\gamma$) and functions `orbital L M γ f`, the weighted orbital integrals
$J^L_M(\gamma,f)$, used for $M\le L$. One type of classes of $M$ serves every
$L\supseteq M$: the strongly $L$-regular elliptic classes that are not
strongly $G$-regular form a set of measure zero, so the integrals in the
formulas for the various $L$ can all be taken over the strongly $G$-regular
classes.

- `invariantOrbital M γ` is `invariantAt M` applied to
  $L\mapsto J^L_M(\gamma,\cdot)$: the distributions $I^L_M(\gamma,f)$ with
  $J^L_M(\gamma,f)=\sum_{M\subseteq N\subseteq L}I^N_M(\gamma,\phi^L_N(f))$.
- `side L f` is the right side of (6.3) for $L$,
  $\sum_{M\le L}c(L,M)\int J^L_M(\gamma,f)\,d\gamma$, and `invariantSide L f`
  the right side of (6.1), with $I^L_M(\gamma,f)$ in place of
  $J^L_M(\gamma,f)$.
- `Expansion` is (6.3) for every Levi subgroup: `J L f = side L f`.
- `Integrable` asks that $\gamma\mapsto I^L_M(\gamma,f)$ be integrable for
  $M\le L$.

`invariant_eq_invariantSide` proves that, under `Expansion` and `Integrable`,
`invariant L f = invariantSide L f` for every $L$: the invariant distribution
has the geometric expansion (6.1). The proof is by well-founded induction on
$L$. `integral_orbital` integrates the pointwise recursion for
$J^L_M(\gamma,f)$, using integrability to split the integral of the finite
sum. `side_eq` then writes the right side of (6.3) as the right side of (6.1)
plus $\sum_{N<L}c(L,N)\,(\text{right side of (6.1) for }N)(\phi^L_N(f))$; the
double sum over $M\le N<L$ is reordered in `liftIntegral_comm` with
`coeff_mul`. The induction hypothesis identifies the proper terms with those
of `invariant_eq`.

## Spectral side

A `Spectral D` consists of a measurable type `Param M` of diagonal parameters
$(\tau,\tau^\vee)$, $\tau\in T_{\mathrm{disc}}(M)$, a measure `μ M` ($d\tau$,
as in (3.5) of *On elliptic tempered characters*), the function `index M`
($i^M(\tau)$, (3.2) there), the invariant
image `trace M g τ` of a test on $M(F)\times M(F)$ (for $g=f_1\times\bar f_2$
this is $f_{1,M}(\tau)\overline{f_{2,M}(\tau)}$, STF III p. 75) and the
weighted characters `character L M f τ` ($J^L_M(\tau,f)$), used for $M\le L$.

- `side L f` is the right side of (6.4) for $L$,
  $\sum_{M\le L}c(L,M)\int i^M(\tau)J^L_M(\tau,f)\,d\tau$.
- `discrete L f` is $I^L_{\mathrm{disc}}(f)=\int i^L(\tau)f_L(\tau)\,d\tau$,
  the distribution (6.2).
- `invariantCharacter M τ` is `invariantAt M` applied to
  $L\mapsto J^L_M(\tau,\cdot)$: the distributions $I^L_M(\tau,f)$ of STF III
  p. 77 with $J^L_M(\tau,f)=\sum_{M\subseteq N\subseteq L}I^N_M(\tau,\phi^L_N(f))$.
- `invariantSide L f` is
  $\sum_{M\le L}c(L,M)\int i^M(\tau)I^L_M(\tau,f)\,d\tau$, the spectral
  expansion in the shape of (6.1).
- `Expansion` is (6.4) for every Levi subgroup.
- `Canonical` is the property STF III p. 76 states for canonically normalized
  weighted characters, $J_M(\tau,f)=\phi_M(f,\tau)$, in the two forms used:
  $J^L_L(\tau,f)=f_L(\tau)$, and the test `lift L M h f` has invariant image
  $J^L_M(\tau,f)$ at every $\tau$.

Results:

- `invariantCharacter_self`: $I^M_M(\tau,f)=J^M_M(\tau,f)$, since the
  proper terms vanish by `invariantAt_of_not_le`.
- `invariantCharacter_of_ne`: under `Canonical`, $I^L_M(\tau,f)=0$ for
  $L\ne M$. This and `invariantCharacter_self` give the display on STF III
  p. 77: $I^L_M(\tau,f)$ is $f_L(\tau)$ for $M=L$ and $0$ otherwise. For $M<L$
  the induction hypothesis leaves only the term $N=M$ of the recursion, which
  is $f_M(\tau)$ evaluated at `lift L M h f`, that is $J^L_M(\tau,f)$; it
  cancels $J^L_M(\tau,f)$. For $M\not\le L$ the value is $0$ by
  `invariantAt_of_not_le`.
- `invariantSide_eq_discrete`: under `Canonical`, `invariantSide L f` equals
  `discrete L f`; only the term $M=L$ survives, pointwise in $\tau$, so no
  integrability enters.
- `invariant_eq_discrete`: under `Expansion` and `Canonical`,
  `invariant L f = discrete L f`. By well-founded induction on $L$, the proper
  terms of `invariant_eq` are $c(L,M)\int i^M(\tau)f_M(\tau)\,d\tau$ evaluated
  at `lift L M h f`; by `Canonical` their integrands are those of the proper
  terms of (6.4), which therefore cancel, and the remaining term $M=L$ is
  $\int i^L(\tau)J^L_L(\tau,f)\,d\tau=I^L_{\mathrm{disc}}(f)$.
- `invariant_congr`: under the same hypotheses, $I^L(f)$ depends only on the
  function $\tau\mapsto f_L(\tau)$.
- `invariant_lift_eq`: under the same hypotheses, replacing `lift` by any
  maps with the same invariant images does not change $I^L$. This is
  `subtractProper_lift` with `invariant_congr`.

## The invariant local trace formula

`invariant_local_trace_formula` proves, for a `Geometric D` and a
`Spectral D` satisfying `Geometric.Expansion`, `Geometric.Integrable`,
`Spectral.Expansion` and `Spectral.Canonical`, that
`G.invariantSide L f = P.discrete L f`: the right sides of (6.1) and (6.2)
agree, which is the content of STF III Proposition 6.1 once (6.3), (6.4),
the canonical normalization and the integrability are known. The proof
combines `invariant_eq_invariantSide` and `invariant_eq_discrete`, following
the proof of Proposition 6.1 on STF III pp. 75–77.
