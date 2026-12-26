# Transport before eliminating the stable torus

This is a cochain calculation for the relative torus square in Labesse IV.1,
as used in the rational comparison of IV.2.1. The formulas are derived from
`CoeffComplex.Transport.triples` and `CoeffComplex.boundary`. They apply to
any source and target complexes $D,E$ of `TotalZero` over the same group
$\Gamma$ with topology.

## The additional torus

Fix a transport $\varphi=(a,b,c,U,V,W)$ from $D$ to $E$. Let $Q$ be a
commutative group with an action $\rho$ of $\Gamma$, with homomorphisms
$r:D.B\to Q$ and $v:Q\to D.C$. The application takes $Q$ to be the
adelic-class coefficients of an enlarged ambient torus. The calculation
uses only the displayed relations, so no exactness of these maps is needed.

A `ToralExtension` consists of homomorphisms $Z_\sigma:Q\to E.A$, locally
constant in $\sigma$ at each argument, satisfying
$$
Z_\sigma r=U_\sigma,\qquad
\alpha'_\sigma Z_\tau(t)=
\frac{Z_{\sigma\tau}(t)}{W_{\sigma,\tau}(v(t))\,Z_\sigma(\rho_\tau t)}.
$$
Here $\alpha'$ acts on $E.A$. These maps include the action on the input,
just as $U$ does in `CochainTransport`. The second equation extends the
transport's `actU` equation to the additional torus.

## Comparing the formulas

Write $x=(d,b_0,v(t))$, with $t\in Q$. For $s:\Gamma\to Q$ require
$s_\sigma\,\rho_\sigma(t)=r(b_{0,\sigma})t$. The predicate `Matches`
uses this equation and the last coordinate of $x$ together with the three
coordinate equations
$$
y_{1,\sigma,\tau}=a(d_{\sigma,\tau})Z_\sigma(s_\tau),\quad
y_{2,\sigma}=b(b_{0,\sigma})f'(Z_\sigma(t))V_\sigma(v(t)),\quad
y_3=c(v(t)).
$$
Here $f'$ is the first differential of $E$. Keeping the stable toral part
$s$ in the first formula accounts for the change from the unreduced square
to the three-term complex.

`Matches.boundary` proves that $\varphi(x)^{-1}y$ is the total boundary
of $(\sigma\mapsto Z_\sigma(t),1)$. Indeed the toral equation gives
$$
Z_\sigma(s_\tau)=U_\sigma(b_{0,\tau})Z_\sigma(t)/Z_\sigma(\rho_\tau t).
$$
Substitution followed by the second extension equation gives the ordinary
coboundary in the first coordinate. The second coordinate of the ratio is
$f'(Z_\sigma(t))$ and the last is $1$. For cycles, `Matches.onH0` then
gives equality of the resulting classes by the quotient criterion.
