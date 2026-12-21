# Real zero counts for entire functions of finite order

`Langlands.TraceFormula.Ordinary.OutsideZeros` supplies the complex analysis for a critical point approach to the scalar estimate in Lemma 3.2 of James Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45. This auxiliary argument is derived from Cauchy's estimate and Jensen's formula.

`EntireOfFiniteOrder f` requires $f$ to be entire with

$$\|f(z)\|\leq \exp(C(1+\|z\|)^d)$$

for some $C\geq 0$ and $d\in\mathbb N$. This convention allows the zero function. The class is closed under multiplication and subtraction by taking a common growth bound. It is closed under differentiation by the Cauchy estimate on the circle of radius one about each point.

For the zero count assume $f(c)\ne 0$. If $M\geq 1$ bounds the norm on the circle of radius $2r$ about $c$, `count_disk` gives a finite set of at most

$$\frac{\log(M/\|f(c)\|)}{\log 2}$$

real numbers containing all real zeros in the closed disk of radius $r>0$. Indeed each zero has finite positive order by connectedness and analyticity. Take the real parts of the support of the divisor on this disk. Its cardinality is bounded by the sum of the multiplicities since the divisor is nonnegative. Mathlib's `AnalyticOnNhd.sum_divisor_le` gives the displayed bound.

For `count_real` choose $r=(1+\|c\|)(1+n)$. The smaller disk contains $(-1-n,1+n)$ and on the larger circle $1+\|z\|\leq 3r$. Substitution of the growth estimate gives a bound $K(1+n)^d$ with $K$ independent of $n$. No growth assertion about a particular automorphic function is needed for this implication.
