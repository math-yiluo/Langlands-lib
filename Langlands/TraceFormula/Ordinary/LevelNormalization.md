# Normalizing the quotient measure of an outside level

Arthur, *A stable trace formula I*, §1, p. 14 and §3, pp. 48–49,
uses the outside unit in the extension $f\times u^V$. This calculation
isolates the measure normalization needed to compare its integrated
action to the one on the local height subgroup $D$. Use Borel measurable
structures on the central quotients.

Let $\nu$ be a compatible quotient measure for the norm-one group $H$
and its central kernel $Z^1$. Let $U\subset Z^1\backslash H$ be the
outside level set. The measure `levelPush` is
$$
 m = (\mathrm{placeClass})_*(\nu|_U)
$$
on $Z_V\backslash D$. Compatibility gives full support of $\nu$, so
$m$ is nonzero since $U$ is open and contains the identity class. For
each $y\in D$, lift it by `corrected_surjective` to a pair $(c,x)$
with $x$ in the level subgroup. Right translation by $x$ preserves
$\nu|_U$ and projects on $U$ to right translation by $y$. The pushforward
therefore has right invariance (`levelPush_right`).

Assume the group scheme is locally of finite type and $D$ locally
compact. The restricted preimage of each compact set is compact by
`compact_level_preimage`, giving finiteness on compacts. The local
quotient is Hausdorff, locally compact and second countable, giving
regularity of $m$. With local measures `d` as in `LevelCharacter`, the
comparison theorem for right invariant regular quotient measures now
gives $m=c\,d_q$ for a finite positive scalar $c$ (`levelPush_eq_smul`).

`Measures.scale` multiplies the local ambient Haar measure and quotient
measure by the same scalar, preserving the central measure and Weil
formula. `exists_scale_atLevel` produces such a rescaling satisfying
`AtLevel` for $\nu$. For fixed measures, `atLevel_iff_volume` reduces
`AtLevel` to checking
$$
  \nu\bigl(\mathrm{placeClass}^{-1}(T)\cap U\bigr) = d_q(T)
$$
on any one measurable $T$ with $0<d_q(T)<\infty$. Multiplying the
scalar identity on $T$ by the inverse of this mass forces $c=1$.
