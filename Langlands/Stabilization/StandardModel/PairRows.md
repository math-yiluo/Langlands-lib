# Regrouping the second coordinate

This is the orbit count for one fixed first coordinate in Arthur's
commuting-pair argument, §8, Lemma 8.3, p. 59. Write $H=G^0$,
$A=C_H(s)$, $K=C_G(s)$ and $U=K\cap Hu$. Take an elliptic transversal
$T$ for $U$ under $K^0=A^0$. Then `row` gives

$$\frac{e(U)}{|\pi_0(A)|}=\sum_{p\in\{[s,t]:t\in T\}}\mathrm{value}(p).$$

Here $[s,t]$ is the simultaneous $H$-orbit, and the image on the right
counts each orbit once. To prove the equality, partition $T$ by the orbit
label. At a given $t$ the fibre consists exactly of representatives in its
$A$-orbit. For every $a\in A$, the conjugate $ata^{-1}$ still belongs to
$U$ and is elliptic in $K$. The unique representative of its $K^0$-class
therefore belongs to the same fibre. Apply `OrbitCount.weight` to these
representatives, using $A^0=K^0$ to identify the centralizers in the
summands. The resulting weight uses the full stabilizer $C_A(t)$.
