# The geometric adelic Hasse principle and a change of chart

Write $B=\overline F\otimes_F\mathbb A_F$ and $\Delta$ for extension
from $\overline F$ to $B$. For a simply connected semisimple group $G$
over a number field, `simplyConnected_diagonal_mul_extend` proves
\[
 g\in G(B),\qquad g\sigma(g)^{-1}\in\Delta G(\overline F)
 \quad(\text{all }\sigma)
 \quad\Longrightarrow\quad
 g=\Delta x\cdot\operatorname{ext}(y),\qquad y\in G(\mathbb A_F).
\]
This is the form of `Elliptic.exists_geometricDiagonal_mul_extend` from
`Langlands.Stabilization.Elliptic.FirstObstructionHasse` for $F$ in any
universe, in the coordinates of `AdelicCohomology`. Its use here is to
handle a simply connected lifting problem in Labesse (2004), IV.2.2,
pp. 514–515.

The proof uses the finite-level lemmas of `FirstObstructionHasse`.
Choose a finite Galois subextension $E/F$ supporting $g$. Injectivity of
$\Delta$ makes the geometric values a cocycle, and the subgroup fixing
$E$ acts trivially on $g$. Finite recovery gives a cocycle over $E/F$
with the chosen adelic trivialization. At every real place, projection
of the adeles gives a local trivialization. For a simply connected
group this implies local triviality everywhere. The simply connected
Galois Hasse kernel theorem now gives a coboundary over $E$. Dividing
out its geometric point gives the adelic factor by fixed-point descent.

`diagonal_twisted_coboundary` transports this argument through compatible
isomorphisms $e$ on $B$-points and $e_0$ on geometric points. Suppose
$e(\sigma g)=\Delta U_\sigma\,\sigma(e(g))\,\Delta U_\sigma^{-1}$.
For $X=e(g)$ we have
\[
 e(g\sigma(g)^{-1})=X\Delta U_\sigma\,\sigma(X)^{-1}\Delta U_\sigma^{-1}.
\]
If the twisted discrepancy is geometric for every $\sigma$, so is the
ordinary coboundary of $g$. Splitting $g$ as above cancels its adelic
factor, and $e_0(x)$ realizes the entire twisted discrepancy. No cocycle
condition on $U$ is used independently of the intertwining identity.
