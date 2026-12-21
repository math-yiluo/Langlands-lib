# Spectral integrals and proper Levi subtraction

James Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§2 p. 26 (2.2)–(2.3), §3 p. 36, p. 39, p. 46 (3.13) and pp. 49–50
(3.15)–(3.16), motivates the following comparison of the two recursions
in `LeviDescent`. Fix one component, its semistandard Levi system `S`, and
one spectral radius. Write $H_L$ for the test type at $L$, $P_M$ for the
spectral parameter type at $M$ and $\varphi_N^L$ for a lift of the test
transform from $L$ to $N<L$. These types and maps are inputs.

## The local subtraction

`weightedTerm` extends the input $J_M^L(\pi,f)$ by zero when $M\nleq L$.
`localTerm` applies `subtractProper` with all weights equal to one, so
`localTerm_eq` reads

$$
 I_M^L(\pi,f)=J_M^L(\pi,f)-\sum_{N<L} I_M^N(\pi,\varphi_N^L f).
$$

It applies to any parameter, including a nontempered one if the weighted
character is defined there. By induction, $I_M^L=0$ for $M\nleq L$ because
then $M\nleq N$ for every $N<L$. Thus only $M\leq N<L$ contributes, and
$I_M^M=J_M^M$ (`localTerm_zero`, `localTerm_self`). For a parameter where
$J_M^N(\pi,g)=J_M^M(\pi,\varphi_M^N g)$ on every strict overgroup $N$,
`localTerm_of_match` proves vanishing on all such overgroups. Induction
leaves just the $M$ summand to cancel the original term. This explains the
role of trace matching on tempered parameters. The lemma assumes that
matching and does not require a temperedness predicate.

## Commuting subtraction with integration

For measures $\mu_M$ on $P_M$ and complex coefficients $a_M$, `spectralSum`
forms

$$
 \mathcal S(B)_L(f)=\sum_M \frac{|W_0^M|}{|W_0^L|}
       \int_{P_M} a_M(\pi) B_M^L(\pi,f)\,d\mu_M(\pi).
$$

The hypothesis `hi` requires Bochner integrability of $a_M J_M^L$ for every
$M\leq L$ and every test in $H_L$. By finite addition and subtraction in the
local recursion, `integrable_localTerm` gives integrability of $a_M I_M^L$.
`integral_localTerm` then integrates that recursion term by term.

Given also `hA`, the noninvariant expansion $A_L=\mathcal S(J)_L$ in every
Levi, `spectralDescent` identifies the global subtraction
`subtractProper S.weight φ A` with $\mathcal S(I)$. Its induction step
interchanges the two finite sums and uses
$w(L,N)w(N,M)=w(L,M)$ for the Weyl order ratios. This is the step from
(3.15) to (3.13) with the analytic inputs explicit. `spectralSum_split`
separates the term $M=L$ as `unitaryTerm` by the self identity and
$w(L,L)=1$. With Arthur's data it corresponds to (3.16), retaining the full
coefficient $a_L$. Extracting its discrete part requires further information
on the coefficients and measures.

The comparison does not construct the test transforms, characters, measures
or coefficients, prove `hi` or `hA` for them, or sum over radii.
