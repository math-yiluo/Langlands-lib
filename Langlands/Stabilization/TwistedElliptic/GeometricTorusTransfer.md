# Rationalizing a geometric maximal torus embedding

Let $F$ be a field of characteristic zero, $H$ a quasi-split group
over $F$, and $T$ an $F$-torus. Suppose $j:T_{\bar F}\to H_{\bar F}$
is a maximal torus embedding. Assume that for each Galois element
$\sigma$ we are given $u_\sigma\in H(\bar F)$ with
$$
j(\sigma s)=u_\sigma\,\sigma(j(s))\,u_\sigma^{-1}
\qquad(s\in T(\bar F)).
$$
`GeometricTorusTransferStatement` gives $x\in H(\bar F)$ such that
$u_\sigma\sigma(x)^{-1}x\in j(T(\bar F))$ for every $\sigma$.
Consequently the embedding conjugated by $x$ commutes with Galois
on geometric points. No cocycle condition on the chosen lifts
$u_\sigma$ is required.

This internal variant of `QuasiSplitTorusTransferStatement` uses the
same rationality argument in the target group. The input here is a
geometric embedding of the torus itself. This allows transfer to the
neutral fixed group of the twist when the ambient group in which the
torus was first constructed has a different root system.
