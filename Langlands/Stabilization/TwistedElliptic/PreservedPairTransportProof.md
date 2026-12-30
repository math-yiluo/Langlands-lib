# Conjugating preserved pairs and comparing Galois translates

`preservedPairTransport` proves `PreservedPairTransportStatement`. Write
$T,U$ for the geometric point groups of the tori in $P,Q$, and
$\theta$ for the chart automorphism.

By `borelPairConjugacy` there is a geometric $y$ conjugating $Q$ to
$P$, so $yUy^{-1}=T$. Since $\theta$ preserves $Q$ and
$\operatorname{Int}(q)\theta$ preserves $P$, the conjugations by $y$
and $q\theta(y)$ give the same two subgroup functors on the pair $Q$.
`PreservedPairCentre.pair_centralizes` shows that $r=y^{-1}q\theta(y)$
centralizes its torus. The centralizer of a maximal torus is that torus,
so $r\in U$.

Fix $\sigma$ and put $n=y^{-1}\sigma(y)$. Galois stability of both
tori gives $nUn^{-1}=U$. Semi-speciality gives
$\zeta=q\sigma(q)^{-1}\in Z(J_q)$. In particular $\zeta$ commutes
with the neutral centralizer, so `PreservedPairCentre.mem_preserved_torus`
puts $\zeta$ in $T$. Consequently
$$
u=(y^{-1}\zeta y)^{-1}r=y^{-1}\sigma(q)\theta(y)\in U.
$$
The twist commutes with Galois, hence
$\sigma(r)=n^{-1}u\theta(n)$. Both $\sigma(r)$ and $n^{-1}un$ belong
to $U$. Their quotient $(n^{-1}un)^{-1}\sigma(r)$ is
$n^{-1}\theta(n)$, as required.
