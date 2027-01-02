# Variation of a local coefficient on a unit interval

Finis, Lapid and Müller, §5.2, pp. 189–191, use scalar rational matrix
coefficients of normalized local operators to prove (5.3) and (5.4).
`Adjacent.Parameter` specifies the argument $w(s)$ in Lemma 2. At an
archimedean place it is $s$. At a finite place it is
$q^s=\exp(s\log q)$, where the residue cardinality is fixed. The definition
allows any real $q>1$.

An `Adjacent.Entry w` presents a function
$f(s)=P(w(s))/Q(w(s))$ with complex polynomial numerator and denominator.
It requires $Q(w(it))\ne0$ and $|f(it)|\le1$ for all real $t$. These are
conditions on a presentation after removal of possible common zeros on the
axis. For a bounded rational function with a genuine denominator, a pole on
the line or circle would contradict boundedness arbitrarily close to it.
The definition does not perform the cancellation. The degree $m$ is the
maximum of the two polynomial degrees in this presentation, with natural
degree zero for the zero polynomial.

`AdjacentVariationStatement` asserts analyticity at every $it$ and
integrability of `Entry.speed` on every $[k,k+1)$ for $k\in\mathbb Z$, with
$$
\int_{[k,k+1)} |f'(it)|\,dt\le C_w m
$$
for one positive constant per parameter. The derivative is taken with respect
to $s$, so the circle version includes the factor $q^s\log q$. This version
of the estimate leaves the numerical constant unspecified. It does not
assert rationality, a uniform degree bound, or unitarity of any particular
operator.

To see the origin of the bound, Lemma 1, (5.5), p. 190, controls the total
variation on the line or one circle by a constant times the degree. On the
line a unit interval uses only part of that variation. On the circle the
map $t\mapsto q^{it}$ has period $2\pi/\log q$, so at most
$1+\lceil\log q/(2\pi)\rceil$ turns suffice to cover the path with
multiplicity. The speed with respect to $t$ is $|i f'(it)|=|f'(it)|$.
Thus the same statement covers a fixed exceptional finite place, irrespective
of where the interval starts. The constant can grow with $q$.

Source `finis-lapid-muller-2011-spectral-absolute`, PDF SHA-256
`86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`.
