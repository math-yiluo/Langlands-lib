# Measurable domains over the adelic image

Consider homomorphisms $K\xrightarrow{j} B\xrightarrow{p}H$ with $j$ injective
and image the kernel of $p$, and subgroups $\Delta,\Gamma,\Lambda$ of the three
groups. Assume that $j(\Delta)=\Gamma\cap\ker p$, that
$M=p(\Gamma)=\Lambda\cap p(B)$, and that $H=\Lambda p(B)$.
The module proves a measure comparison under these hypotheses, with the
topological and measure assumptions of `integrate_domains`.

Choose a measurable transversal $V$ to left translation by $M$ in $H$, using
discreteness of $\Lambda$. Then $R=V\cap p(B)$ is a transversal for $\Lambda$
in $H$. Every orbit reaches the image by factorization, and two representatives
inside that image differ by an element of $M$. The image is Borel by a
countable compact covering.

Given a measurable transversal $S$ for $\Delta$ in $K$, use measurable sections
of $p$ and $j$ on their images to write $b=j(d(b))c(p(b))$. Then
$d(j(k)b)=k d(b)$. In `adapted_domains` the source transversal $T$ consists of
those $b$ with $p(b)\in V$ and $d(b)\in S$. First multiply by a member of
$\Gamma$ to attain the unique representative in $V$, then by a member of
$j(\Delta)$ to attain the unique kernel representative in $S$. Any other
choice reaching $T$ differs in the second step by a rational kernel element,
so uniqueness in $S$ proves uniqueness in $T$.

For a measurable strip $W$ in $H$, test `CentralSequence.integral_of_fibre_test`
on $T\cap p^{-1}(W)$. At the lift $c(h)$, the slice is $S$ when $h\in R\cap W$
and empty otherwise. When $S$ has mass one the fibre mass function, extended
by zero, is the indicator of $R\cap W$. Equality of the positive finite strip
masses now fixes the scale for all measurable nonnegative test functions.
This construction allows a noncentral kernel.
