# Analytic weighted characters of central Hecke tests

`GalleryHeckeWeightStatement` combines the central Hecke action with the half-shift formula for the weighted trace in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, especially (2.4) and Proposition 2.3. It concerns a nonarchimedean local field, with a split component of the parameter Levi, `GalleryModels`, `GalleryCompact`, a root set $R$ with Levi space $a$, `GalleryArrangement` with coordinates $L$ and vertices $J(S)$, and normalized pairs from the base vertex $J(P)$. Assume the base inducing twist acts on a closed central subgroup $Z$ by the smooth unitary character $\zeta$. The Haar and quotient measures are those of `GalleryHecke`.

A central Hecke test $f$ admits a compact continuous lift and a compact open level of bi-invariance inside the Iwasawa compact. Fix any such level and lift $\phi$. Write $P_V$ for orthogonal projection onto the finite space of level-fixed vectors at zero, $T_\phi(x)$ for the integrated action at $Lx$, and $I(x)=P_V T_\phi(x) P_V$. For the completed normalized intertwiners $N_S(x)$ let $W(x)$ be the weight of the trace chambers
$$
d\longmapsto \operatorname{tr}\bigl(N_S(x)^{-1}N_S(x+d)I(x)\bigr).
$$
This is real analytic on the whole parameter space. On the dense open common regular locus, the same value is the weighted limit of
$$
\frac{m_S(x+d/2)}{m_S(x)}\operatorname{tr}\bigl(A_S(x)^{-1}A_S(x+d) I(x)\bigr),
$$
where $A_S$ is the raw intertwiner and $m_S$ the intertwining weight at $Lx$. These limits determine $W$ among continuous functions.

Let $Y=L^{-1}(\texttt{centralDirections})$. For every compact lift $\psi$ of $f$, the weight $w(x)$ computed with $T_\psi(x)$ in place of $I(x)$ equals $W(x)$ on $Y$. `AnalyticOnParameterSubspace` means real analyticity for the induced norm on the subspace, and $w$ has this property. The continuation from regular points takes place in the full space, without a density assumption inside $Y$.

For $x\in Y$, the weighted sum of $N_S(x)^{-1}N_S(x+d)P_V$ converges in operator norm as $d$ tends to zero through regular displacements. Its limit $Q$ satisfies
$$
w(x)=\operatorname{tr}(Q T_\psi(x)).
$$
Both $T_\psi(x)$ and $Q T_\psi(x)$ are trace class. If $a$ is the central space of $R$, then $w(x)=\operatorname{tr}(T_\psi(x))$. These assertions concern the given gallery and the Hecke test space.
