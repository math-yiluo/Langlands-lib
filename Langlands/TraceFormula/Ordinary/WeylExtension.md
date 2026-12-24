# Weyl representatives after enlarging a split torus

`Langlands.BruhatTits.SpecialCompact.HasWeylRepresentatives s K` means that the normalizer points in $K$ map onto the relative Weyl group for $s$. It isolates the consequence of the special parahoric normalizer theorem needed when a split torus acquires a larger split overtorus over a completion.

Let $T$ factor through a maximal split torus $S$ of $G$ over a field $k$. Assume the centralizer of $T$ is represented by a closed connected reductive subgroup $M$. Under the above condition on $S$ and $K$, `weyl_factor_of_extension` gives, for each $n$ normalizing $T$, an $m$ in $M(k)$ with $m^{-1}n$ in $K$.

Indeed $S$ and $nSn^{-1}$ both contain $T$. They factor through $M$ as maximal split tori by `range_le_torusCentralizer_of_factor` and `IsMaximalSplitTorus.isMaximalSplitTorus_factorHom`. The theorem `smoothMaximalSplitTorusConjugacy` in $M$ gives $z$ in $M(k)$ such that $u=zn$ normalizes $S$. Choose $p$ in $K$ representing the Weyl class of $u$. Then $a=up^{-1}$ centralizes $S$, hence $T$. Lifting $a$ to $M(k)$ gives the required $m=z^{-1}a$.
