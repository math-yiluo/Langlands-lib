# A cocycle on a base change of a finite Galois cover

Let $L/k$ be finite Galois, $T$ a $k$-scheme, $U=T\times_k\operatorname{Spec} L$
and $G$ a group scheme over $T$. Write $s_\sigma$ for `translate`, the
endomorphism of $U$ obtained by pulling back the spectrum map of $\sigma$.
If points $m_\sigma\in G(U)$ satisfy

$$m_{\sigma\tau}=m_\sigma s_\sigma^*(m_\tau),$$

then `GaloisCover.ofValues` gives a cocycle for $G$ on $U$. For a map
$a:Z\to U$ over $T$, the cocycle on the pair $(a,s_\sigma\circ a)$ is
$a^*m_\sigma$ by `ofValues_apply`.

This extends the construction in `GroupScheme.GaloisCocycleConstruction`
to a change of base, in particular to the spectrum of the adeles for the
cohomology comparison in Labesse, *Stable twisted trace formula: elliptic
terms*, IV.2. The coefficient group is allowed to be defined over $T$.

For any pair $a,d:Z\to U$, project to the two copies of $\operatorname{Spec} L$.
Pull the finite Galois decomposition of their fibre product over $k$ back
along the resulting map. The lemma `FinitaryPreExtensive.isIso_sigmaDesc_fst`
shows that the resulting pieces have coproduct $Z$. On the piece indexed
by $\sigma$ the two maps differ by $s_\sigma$, as one checks on both
projections to the factors of $U$. Conversely, a test map on which the
pair differs by $s_\sigma$ factors through this piece by the pullback
property. Assemble the maps $a^*m_\sigma$ on these pieces using the
coproduct. The formula on translated pairs and the fact that the pieces
detect equality give naturality. For the cocycle identity apply the same
equality test twice to the two successive pairs of a triple. The remaining
identity is precisely the crossed relation on $m$.
