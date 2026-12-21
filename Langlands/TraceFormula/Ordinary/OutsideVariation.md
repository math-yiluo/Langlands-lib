# Weighted variation from critical point counts

`Langlands.TraceFormula.Ordinary.OutsideVariation` gives an elementary sufficient condition for the scalar weighted estimate used in the analysis of Lemma 3.2 of James Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45. The argument uses variation of the two real components of a unitary phase.

## Counting hypothesis

For $g:\mathbb R\to\mathbb C$, `CriticalBound g` asks for $C\geq 0$ and a natural number $d$ such that, for each $n\in\mathbb N$, there is a finite set $S_n$ of size at most $C(1+n)^d$ covering all points in $(-1-n,1+n)$ where the real or imaginary part of $g'$ vanishes.

## Integral bound

For a real function bounded in absolute value by one with continuous derivative, the integral of the absolute derivative over an interval without interior critical points is at most two. Indeed the derivative has constant sign in the interior by the intermediate value theorem. The fundamental theorem of calculus applies to the function or its negative. `variation_finset` splits off the piece to the right of the largest member of a finite covering set and proceeds by induction.

For a real analytic $g$ of modulus one, each component is bounded in absolute value by one. Adding their bounds gives `variation_interval`,

$$\int_{-1-n}^{1+n}\|g'(x)\|\,dx\leq 4(\#S_n+1).$$

On $n\leq |x|\leq n+1$ the weight $(1+|x|)^{-d-2}$ thus gives a bound $4(C+1)/(1+n)^2$ for the weighted integral. These shells cover the line, so summability implies integrability for Lebesgue measure, hence for the chosen additive Haar measure. `weightedVariation_of_critical` applies this result to the analytic representative `phase f` and treats a constant phase separately. The counting bound itself is a hypothesis here.
