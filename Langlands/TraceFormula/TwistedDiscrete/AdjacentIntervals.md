# Summing unit intervals on the spectral line

`AdjacentIntervalsStatement` is a real-variable step for the one-coordinate
integrals in Finis, Lapid and Müller, `finis-lapid-muller-2011-spectral-absolute`,
SHA-256 `86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`,
Proposition 1 (3.1), p. 183 and §5.2 (5.3)–(5.5), pp. 189–191. The
proposition in the article already gives the full line estimate. This
internal statement makes explicit one way to pass from local variation
estimates, including periodic ones, to integrals with polynomial weights.

Fix a natural number $q$. If $g$ is nonnegative almost everywhere and
integrable on every $[k,k+1)$ with mass at most $B(1+|k|)^q$ for all
integers $k$, then $g(t)/(1+|t|)^{q+2}$ is integrable with integral at most
$C_q B$. Here $B\ge 0$ may depend on the block, while $C_q>0$ is independent
of $B$ and of $g$. All measures are Lebesgue measures in $s=it$ coordinates.
The hypotheses persist under changes on a null set.

Indeed, on the indicated interval $1+|k|\le 2(1+|t|)$, so the weighted mass
is at most $2^{q+2} B/(1+|k|)^2$. Summing the two tails gives the claimed
estimate. This statement requires a separate bound on every interval,
including the two intervals meeting zero in their closure.
