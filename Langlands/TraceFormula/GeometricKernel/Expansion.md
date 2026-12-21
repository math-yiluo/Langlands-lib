# Regrouping the geometric diagonal by the ordinary lower parabolic

`Adelic.ExpansionStatement` formulates the relative partition step in
the proof of geometric convergence. It assumes `CutoffBoundsStatement`,
a compact factor system for the Iwasawa subgroup, the Siegel covering
and the relative Siegel partition of `Global.ArthurTruncation`. Given
the connected reductive group, torus, positive system, reflection data
and based action, the assertion gives a threshold $c$ before choosing
$p,\omega,f,s$. All simple root values of $p$ must be at least $c$.
The only condition on the kernel values here is invariance of each
parabolic diagonal by its own $P(F)$.

Write $W_Q(y)=F^Q(y,p)L_{Q,s}(y,p)$, where $L$ is the finite signed
sum `relativeKernel`. For each ordinary standard $Q$ the assertion
requires invariance of $W_Q$ under left translation by $Q(F)$ and,
for fixed $x$, finite support of $\delta\mapsto W_Q(\delta x)$ on
$Q(F)\backslash G(F)$. The identity is

$$
k_s^p(x)=\sum_Q\sum_{\delta\in Q(F)\backslash G(F)}W_Q(\delta x).
$$

The Lean sum uses the chosen quotient representatives. The invariance
allows a representative in the truncated Siegel set whenever $W_Q$ is
nonzero. Finiteness here concerns a fixed point. A uniform bound as
$x$ varies needs a separate estimate.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9885–9908 in the proof of Theorem 9.1.2. This formulation
includes the invariance and finite support needed to collect the
terms above each ordinary $Q$ after insertion of the relative
partition on $Q(F)\backslash P(F)$. It allows any restriction on the
rational summands giving the indicated diagonal invariance.
