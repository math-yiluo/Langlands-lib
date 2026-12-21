# The relative expansion of the modified diagonal

Fix an ordinary standard parabolic $Q$, indexed by its set of simple Levi
roots. This set need not be a union of orbits. Let $P_I$ be the standard
parabolic attached to the union of the orbits in $I$. Write $v=H_0(x)-p$,
where $p$ denotes the truncation parameter. Then `relativeCoefficient`
is zero unless $Q\subseteq P_I$, and in that case is

$$
a_{Q,I}(v)=\tau_Q^{P_I}(v)\widehat\tau_{\widetilde P_I}(v).
$$

The first factor uses the ordinary projection to the level of $Q$.
The second tests the means of the full fundamental weights on the
omitted orbits. Both tests are strict. The value of `relativeKernel` is

$$
L_{Q,s}(x,p)=\sum_I (-1)^{|I^c|}a_{Q,I}(v) K_{\widetilde P_I,s}(x,x).
$$

Here $s$ is the restriction on rational summands in `Adelic.kernel`.
In the relative partition of the modified diagonal this finite sum
occurs multiplied by the common Siegel indicator $F^Q(x,p)$, before
summation over $Q(F)\backslash G(F)$. The definitions evaluate at a
group element. Descent, the regrouping identity and estimates on the
truncated Siegel set are separate issues.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9885–9908 in the proof of Theorem 9.1.2. Factoring out $F^Q$
from the signed sum over twisted parabolics gives the displayed
expression. An arbitrary mask allows both one class and the full sum.
