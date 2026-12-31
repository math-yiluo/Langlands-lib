# Counting translates of the fibre mass

These internal lemmas implement the counting argument in
`CentralStripIntegrationStatement`. Write $\Delta,\Gamma,\Lambda$ for the
countable subgroups of $K,B,H$, and put $P=p(B)$, $M=p(\Gamma)$ and
$U=\Lambda P$. The two indices arise from separate sums.

For $a(p(b))$ equal to the $K$-mass of the fibre of $T\cap Y$ over $p(b)$,
`periodize_image` gives
$$
\sum_{m\in M}a(m p(b))=\int_S 1_Y(j(t)b)\,d\kappa(t).
$$
Choose a lift $r(m)$ in $\Gamma$. Unfold each kernel integral over the
$\Delta$-domain $S$. The map $(m,l)\mapsto j(l)r(m)$ is a bijection onto
$\Gamma$ by exactness and injectivity of $j$. Centrality lets $j(t)$ pass
through the lift. After exchanging sum and integral there is a unique
translate in $T$, and membership in $Y$ is unchanged by that translate.

Suppose this sum on $P$ is given by a $\Lambda$-invariant function $w$,
and $a$ vanishes outside $P$. With $P$ normal, `periodize_target` gives
$$
\sum_{\lambda\in\Lambda}a(\lambda h)
  =1_U(h)\,[\Lambda\cap P:M]\,w(h).
$$
On $U$ one can translate $h$ into $P$. Only $\Lambda\cap P$ contributes
there, and every right coset of $M$ in that intersection gives the same
sum. The proof enumerates right cosets by inverting a left coset
decomposition. Outside $U$ each summand vanishes.

Finally, for a periodization equal to $1_U C 1_W$, `integral_periodize`
proves
$$
[H:U]\int_H a\,d\nu=C\,\nu(R\cap W).
$$
Sum the integrals of the right translates of $a$ by representatives
$r_q$ of $H/U$ that preserve $W$. Right invariance makes the integrals
equal. Unfold each over the $\Lambda$-domain $R$. At $h$ the only
possible contribution comes from $q=h^{-1}U$, since then and only then
$h r_q\in U$. This step works without normality of $U$.
