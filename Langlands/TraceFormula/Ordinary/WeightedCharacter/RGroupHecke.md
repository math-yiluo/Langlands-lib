# Finite rank and the R-group trace on central Hecke tests

`RGroup.HeckeStatement` specializes the character formula of Arthur,
*On elliptic tempered characters*, Acta Math. 171 (1993), §2, pp. 87–88,
(2.3), to the projected Hecke tests of `Ordinary.Nonarchimedean`.
The finite rank assertion follows from compact open invariance. It
supplies the trace class hypothesis in `RGroup.IntegratedStatement`.

Let \(G\) be a second countable totally disconnected locally compact
Hausdorff group with its Borel measurable space, and \(C\) a closed
central subgroup with a smooth unitary character \(\omega\).
Take Haar measures \(\mu,\mu_C\) on \(G,C\), with \(\mu_C\) regular and
right invariant, and a measure on \(C\backslash G\) compatible with them
in the sense of `QuotientIntegration.IsCompatible`.

Use a packet \(q\) for the Hilbert space representation \(\rho\) of \(G\)
and the finite cover action \(R\) satisfying `IntertwiningBasis`.
Assume \(\rho(c)=\omega(c)I\) on \(C\) and that \(H^K\) is finite
dimensional for every compact open subgroup \(K\) of \(G\).
This condition is on the fixed spaces of the Hilbert representation.

Every test \(f\in\mathcal H(G,\omega)\) has a continuous compactly
supported lift \(F\) with
\(\int_C F(cx)\omega(c)\,d\mu_C(c)=f(x)\).
There is a single compact open \(K\) for this test such that **every**
such lift gives an operator
\[
 A_F x=\int_G F(g)\rho(g)x\,d\mu(g)
\]
with image in \(H^K\). The operator is trace class, as are the integrated
operators at all the constituent classes \(\pi_a\) of \(q\).
For every element \(r\) of the finite cover, \(R(r)A_F\) is trace class
and
\[
 \operatorname{tr}(R(r)A_F)=
 \sum_a\operatorname{tr}(\sigma_a(r^{-1}))\,\Theta_{\pi_a,\mu}(F),
\]
where \(\sigma_a\) represents the label \(a\). The right side is written
as a linear evaluation of `virtual q.classes r`. The lift itself need
only be continuous, even when the projected test is locally constant.
