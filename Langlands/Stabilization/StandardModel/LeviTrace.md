# Integrated trace on the fixed summands of an induced representation

Arthur, *The endoscopic classification of representations* (2013), §4.2, pp. 180–181, expands the trace (4.2.1) by inducing representations and omits summands moved by the Weyl element. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §5.4, p. 115, passes from (5.4.3) to (5.4.4) and restricts to fixed parameters. `LeviTraceStatement` gives an analytic version of the trace step for the integral over height frequencies used in `HeckeLevi.proper`. The measure space in the statement is arbitrary.

Let $B(p)$ be a family of operators on a complex Hilbert space with a decomposition into a Hilbert sum of closed subspaces $W_k$. The data in `LeviTrace.Decomposition` include an injection $e:I\hookrightarrow K$ indexing the retained occurrences. The name `fixed` records their intended use. The condition on the other subspaces is that $B(p) W_k\subset W_k^\perp$ for every $k$ outside the image, almost everywhere in $p$. There is no invariance requirement on the retained subspaces.

Assume $I$ countable, $B(p)$ trace class almost everywhere, and the traces $d_i(p)$ of the compressions to $W_{e(i)}$ almost everywhere strongly measurable. Assume also integrability of $p\mapsto\sum'_i |d_i(p)|$. If the raw occurrence values are $u_i=\int d_i(p)\,d\mu(p)$, the conclusion is the convergent sum

$$
\sum'_i u_i=\int \operatorname{tr}B(p)\,d\mu(p).
$$

This implication uses a supplied decomposition and estimates. It does not identify the inducing representations or prescribe their multiplicities.
