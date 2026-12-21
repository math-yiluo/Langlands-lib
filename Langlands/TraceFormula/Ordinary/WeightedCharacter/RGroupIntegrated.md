# The R-group trace on central projections of compactly supported tests

This is the operator identity of Arthur, *On elliptic tempered characters*,
Acta Math. 171 (1993), §2, pp. 87–88, (2.3), applied to a packet of
`RGroupPacket`. The central projection uses `Ordinary.CentralLift` and the
unitary classes use `Ordinary.UnitaryClass`.

## Test functions and the trace

Let $G$ be a second countable topological group with its Borel measurable
space and a measure $\mu$ finite on compact sets. Assume the intertwining
basis hypotheses and take a packet $q$ for the unitary action $\rho$ of
$G$ and the finite cover action $R$. For a continuous compactly supported
function $f$ define `Packet.integrated` by
\[
 A_f x=\int_G f(g)\rho(g)x\,d\mu(g).
\]
Write $\pi_a$ for the unitary class of the constituent at label $a$ and
$\sigma_a$ for the finite group representation indexing that label.
`IntegratedStatement` says that $A_f$ is trace class precisely when $f$ is
traceable in all the $\pi_a$. In that case $R(r)A_f$ is trace class and
\[
 \operatorname{tr}(R(r) A_f)=
 \sum_a \operatorname{tr}(\sigma_a(r^{-1}))\,\Theta_{\pi_a,\mu}(f).
\]
The sum is the evaluation of the finitely supported `virtual q.classes r`
by the linear extension of the character values on unitary classes.

## Independence of central lift

Let $C$ be a central subgroup of $G$ acting by the unitary character
$\zeta$. Let $\mu_C$ be right invariant and let $\nu$ on $C\backslash G$
be compatible with $\mu,\mu_C$ in the sense of
`QuotientIntegration.IsCompatible`. If two tests have equal projections
\[
 f_{C,\zeta}(g)=\int_C f(zg)\zeta(z)\,d\mu_C(z),
\]
their full operators $A_f$ agree. Thus the trace-class condition and,
when defined by this condition, the lifted traces depend only on the
projected test. The result concerns tests admitting these compactly
supported lifts. Extension to a Schwartz space and the trace-class
estimates on that space require further analysis.
