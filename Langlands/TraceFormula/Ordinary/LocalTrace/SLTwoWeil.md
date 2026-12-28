# Translated inverse cosets in the Weil formula for SL₂

Let $F$ be a locally compact nontrivially normed field, $G=\mathrm{SL}_2(F)$,
$M$ its diagonal subgroup, and $dg,dt$ left Haar measures. For $x\in G$,
$q\in G/M$ with representative $s(q)$, `weilFiber` is
\[
  \int_M \varphi(x t s(q)^{-1})\,dt.
\]
If $dq$ satisfies `IsWeilQuotient` and $\varphi$ is complex valued and
$dg$-integrable, `integral_weil_inv` identifies the integral of this fiber
against $dq$ with $\int_G\varphi(y)\,dg(y)$. This choice of coordinates
is derived from the quotient convention in `SLTwoGeometric`. When
$x=s(q_1)$ and $q=q_2$, the argument has exactly the form in
`SLTwo.orbitalCutoff` in `SLTwoTorusAverage`.

The proof uses
[`ConstantTermAverage.isInvInvariant_of_isMulRightInvariant`](../../../Global/AdelicConstantTermAverage.md)
for inversion invariance of a two-sided Haar measure on a second countable
locally compact group. On $M$, commutativity gives right invariance.
For $G$, a scalar of norm greater than one is nonzero and has square distinct
from one. Thus `Matrix.SL2.commutator_eq_top` applies. The modular character
with values in the units of the nonnegative reals kills the commutator
subgroup, so it is trivial and right translations preserve $dg$.

Finally, $u\mapsto x u^{-1}$ preserves $dg$. Apply `IsWeilQuotient` to
$u\mapsto\varphi(xu^{-1})$ and invert the $M$ variable inside each fiber.
No choice of normalization beyond the assumed Weil formula is required.
