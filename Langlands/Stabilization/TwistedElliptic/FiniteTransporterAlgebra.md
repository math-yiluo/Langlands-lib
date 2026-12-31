# Changing the torus components of a transporter

The calculations use the abstract group operations of
[TransporterClassAlgebra](TransporterClassAlgebra.md). In the formulas below,
maps from the tori and the stable cover are implicit except where the target
would be ambiguous. Write $\rho:T_{\rm sc}\to T_1$ for `rr`, and $f$ for
the map $S_{\rm sc}\to T_{\rm sc}$.

## Compatibility

For a factorization with geometric cochains $U,z,b$, the ambient equation
implies

$$
\rho(w_\sigma)t\sigma(t)^{-1}=b_\sigma s_\sigma z_\sigma^{-1}
$$

in the enlarged group. This is `Fact.Compatible`. Multiplying $(t,s,w)$ by
$(a,r,u)$ preserves compatibility when
$r_\sigma=\rho(u_\sigma)a\sigma(a)^{-1}$ in $T_1$. If also
$\sigma(u_\tau)u_\sigma=f(e_{\sigma,\tau})u_{\sigma\tau}$, then
$r_\sigma\sigma(r_\tau)=\rho(f(e_{\sigma,\tau}))r_{\sigma\tau}$.
`Fact.stable_compatibility` combines this with the original stable equation
after projection, giving the new relation modulo the stable centralizer.

## The ambient cochain

Put $E=\operatorname{Ad}(t^{-1})X$, so the transporter has the form
$t\pi(E)$. For $m_\sigma=\operatorname{Ad}(t^{-1})(\operatorname{lift}
k_\sigma)w_\sigma$, the ambient equation is equivalent to

$$
 E\Delta(U_\sigma)=m_\sigma\sigma(E).
$$

Here $\Delta$ denotes diagonal extension. `ambientCochain_iff` conjugates
by $t$ and uses compatibility to recover the required lifted conjugation of
$\sigma(X)$. Conversely, uniqueness identifies the two lifts in an ambient
equation. Projecting the displayed equation and using the factorization of
the twist gives the discrepancy of $t\pi(E)$.

The stable equation allows one to replace the product of the two stable
factors in $m_\sigma\sigma(m_\tau)$. Moving the torus factor past the
second stable factor uses `compatible_action`. This gives the right defect

$$
 m_\sigma\sigma(m_\tau)=m_{\sigma\tau}
 \frac{\sigma(w_\tau)w_\sigma}{f(d_{\sigma,\tau})w_{\sigma\tau}},
$$

where the quotient enters through $T_{\rm sc}$. Multiplication by the
cycle components $(e,u)$ leaves that quotient fixed.

If $n$ is the original cochain with solution $E_0$, the common right
defect cancels in $E_0^{-1}m_\sigma n_\sigma^{-1}E_0$.
`twistedDifference_mul` gives the cocycle law for the action twisted by
$\Delta U$. A trivialization $V$ of this cocycle yields the new solution
$E_0V$ by `ambient_of_twistedDifference`.
