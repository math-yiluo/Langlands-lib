# Factoring the residual unit by reflection

`polarFactors` proves `PolarFactorsStatement` from the square
divisibility and bound described in `PolarFactors`.

At \(ix\) where \(q(ix)\ne 0\), substitute \(\mu=q^2\sigma\)
in the bound and cancel \(|q|^2\) to obtain \(1\le C|\sigma(ix)|\).
This holds in a punctured interval about every \(t\). Continuity
extends the inequality to \(t\) itself, so \(\sigma(it)\ne 0\).

Set
\[
  u(z)=\bigl(\sigma(z)\overline{\sigma(-\bar z)}\bigr)^{1/4},
  \qquad v(z)=\frac{\sigma(z)}{u(z)} .
\]
Reflection preserves holomorphy, by the differentiability criterion
for the conjugate of a function composed with conjugation. The
quantity under the fourth root is \(|\sigma(it)|^2>0\) on the
imaginary axis. The principal complex power is analytic near each
such value and gives \(|u(it)|^2=|\sigma(it)|\). Hence \(u\) and
\(v\) are analytic units there, with the same squared norm, and
\(uv=\sigma\) locally.

Put \(r=(qu)^{-1}\) and \(s=(qv)^{-1}\). Both are meromorphic along
the axis and \((rs)^{-1}=\mu\) as germs by the preceding product
identity. At any imaginary parameter where \(q\ne 0\),
\[
  (qu)(qv)=\mu=|\mu|=|qu|^2 .
\]
Cancel \(qu\) to obtain \(qv=\overline{qu}\), and invert. These
parameters contain a punctured imaginary interval about each point.
In particular \(r\) cannot vanish identically in any punctured
complex neighborhood. This gives both the order condition and the
conjugation identity in `IsOppositePair`.

Where \(q(it)\ne 0\), inversion is analytic near \(it\).
Restricting the scalars to \(\mathbb R\) and composing with
\(x\mapsto i(t+x)\) gives the `RegularFactors` assertion. The
values at \(x=0\) are \((q(it)u(it))^{-1}\ne 0\) and
\((q(it)v(it))^{-1}\ne 0\), and evaluating the germ identity
\(\mu=(rs)^{-1}\) at each point \(i(t+x)\) gives the factorization of
\(x\mapsto\mu(i(t+x))\) for every real \(x\).
