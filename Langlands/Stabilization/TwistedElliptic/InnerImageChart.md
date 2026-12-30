# Central correction in the inner chart

`InnerImage.central_correction` transports the adelic correction lemma to the
quasi-split chart $L$ and makes the remaining geometric factors central. Write
$p:C\to L$ for the map from its simply connected derived cover, and use
$\Delta$ for the diagonal map from geometric points to geometric adelic
points. Suppress $\Delta$ on the inner cochain $u_\sigma$ and on a lift
$U_\sigma$ to $C$ modulo the center. Write $\sigma^*$ for the Galois action
followed by conjugation by $u_\sigma$ on $L$ or by $U_\sigma$ on $C$.

Suppose $m$ is a locally constant crossed cocycle on $C$ for $\sigma^*$ and
$p(m_\sigma)=t\,\sigma^*(t)^{-1}$. By `HasseChart.lift_iso`, the chart
isomorphism from the original group $G$ lifts to an isomorphism of the two
simply connected covers over $\bar F$. The Galois comparison follows from
`HasseChart.galConj_eq` and `HasseChart.wideIso_action`. Indeed,
$p(U_\sigma)$ and $u_\sigma$ act by the same conjugation since they differ by
a central point. The lifted chart therefore converts the ordinary Galois
action into $\sigma^*$, compatibly with projection and with diagonal points.

Pulling the data back to $G$ gives the hypotheses of `InnerImage.correction`.
Transporting its conclusion back to $L$ gives $V$, $a$ and an adelic point
$g$ of $G$ such that
$$p(V)t=\Delta(a)\psi(g),\qquad
V m_\sigma\sigma^*(V)^{-1}\in\Delta C(\bar F),$$
where $\psi(g)$ is `D.linearPart g`. By `geometricCoverFactorization`,
write $a=p(b)z$ with $z$ central. Replace $V$ by $X=\Delta(b)^{-1}V$.
The new product is $p(X)t=\Delta(z)\psi(g)$. The new corrected cocycle is
still diagonal since $\sigma^*$ preserves diagonal points. Write it as
$\Delta(c_\sigma)$. Its projection is the coboundary of $p(X)t$ for
$\sigma^*$. The inner descent equation fixes $\psi(g)$ and the center is
unchanged by conjugation, giving
$$p(c_\sigma)=z\,\sigma(z)^{-1}.$$
This is central. The centrality criterion `InnerLaws.kernel_central` makes
$c_\sigma$ central as well.
