# Endoscopic reflections on fixed cocharacters

For an endoscopic torus $T$, write $U$ for its fixed torus in the simply
connected cover and $S$ for its coinvariant torus. The composite
$U\xrightarrow{j}T_{\rm sc}\xrightarrow{r}T\xrightarrow{q}S$ induces
`push` on cocharacters over the algebraic closure. Here and below $T$ also
denotes the full torus of the resolution. This map compares the lattice of
the geometric character with the lattice on which the endoscopic Weyl group
acts in `MarkedIndexStatement`.

For an orbit root $a$ of period $d$, denote its two norms by $N\alpha$ and
$N\alpha^\vee$, its restriction by $\bar\alpha$, and its projected coroot
by $v$. Then
$$
 \operatorname{push}(N\alpha^\vee)=d v,\qquad
 \langle N\alpha,\operatorname{push}(z)\rangle=d\langle\bar\alpha,z\rangle.
$$
Indeed, composing each summand of the coroot sum with $q r$ gives the
same projected coroot. Restricting each term of the root sum to $U$
similarly gives the same character.

Suppose the orbit is selected by the geometric character $\kappa$. Put
$n=\langle\bar\alpha,z\rangle$ and let $s$ denote `Root.scale`. The
reflection of the pair $(sN\alpha,v)$ carries the image of $z$ to that of
$z-s n N\alpha^\vee$ by the two formulas above. Selection implies
$\kappa(N\alpha^\vee)^n=1$. In the long case the value is $-1$ and the
restriction is twice another restricted root, so $n$ is even. In the other
cases the value is $1$.

`Preserves` expresses this existence of a matching cocharacter with unchanged
value. Geometric automorphisms satisfying it in both directions induce a
subgroup `stabilizer` on points, since the witnesses compose. Under the
reduced root datum hypothesis each generating reflection is its own inverse,
so `weyl_le_stabilizer` includes the entire endoscopic Weyl group.
