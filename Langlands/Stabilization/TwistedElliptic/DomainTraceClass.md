# Transferring trace class to a fundamental domain

`Langlands.Analysis.traceClass_domain_of_quotient` is a measure comparison
and unfolding lemma for a discrete subgroup $\Gamma$ of a locally compact
Polish group $G$. Write $p$ for the projection onto $\Gamma\backslash G$.
Let $\mu$ and $m$ be Haar measures on $G$, with $m$ right invariant as well,
and let $D$ be a fundamental domain for the left action, up to $m$-null sets.
Take a quotient measure $\nu$ compatible in the Weil formula with $\mu$ and
a two-sided Haar measure $\delta$ on $\Gamma$.

Suppose a trace-class operator $R$ on $L^2(\nu)$ acts on each $\psi$ by

$$
R\psi(q)=\int_G f(g)\psi(qg)\,d\mu(g)
$$

with an integrable integrand for almost every $q$ and equality almost
everywhere. The lemma gives trace class for any bounded operator $T$ on
$L^2(m|_D)$ represented almost everywhere on each vector by

$$
T\varphi(x)=\int_D\left(\sum_{\gamma\in\Gamma}f(x^{-1}\gamma y)\right)
\varphi(y)\,dm(y).
$$

## Measure changes and the two maps

Write $m=a\mu$ and $\mathrm{count}=b\delta$. Haar uniqueness gives $a,b>0$.
By `LeftCosetSpace.discreteQuotientMeasure_isCompatible` and independence
of the fundamental domain, $\rho=p_*(m|_D)$ is compatible with $m$ and
counting measure. Thus `QuotientIntegration.IsCompatible.smul_eq_smul`
gives $b\rho=a\nu$.

The selector from `DomainConvolution` is measurable and constant along
left orbits. It agrees with the identity almost everywhere on $D$. It
descends to a measurable map $r$ on the quotient. Since $r\circ p$ is the
identity almost everywhere for $m|_D$, the map $r$ pushes $\rho$ to $m|_D$.
Pullback by $p$ and by $r$, composed with `Global.lpRescale` to change
between $\rho$ and $\nu$, give bounded maps $B$ from quotient to domain
and $C$ from domain to quotient. They satisfy $B\psi(x)=\psi(p(x))$ and
$C\varphi(p(x))=\varphi(x)$ almost everywhere for $m|_D$.

## Unfolding

Pull the formula for $R(C\varphi)$ back to the domain. Changing $\mu$ to
$m$ multiplies the integral by $a$. For each fixed $x$, the selector sends
$xg$ to its own orbit for almost every $g$ by left invariance. Its insertion
leaves $C\varphi(p(xg))$ unchanged there. The unfolding in `DomainConvolution`
then substitutes $xg=\gamma y$ and yields the periodized kernel above.
Consequently $T=aBRC$. The trace-class ideal law and stability under scalar
multiplication finish the proof. No quotient scale occurs in this identity
because the two changes of $L^2$ measure preserve function representatives.
