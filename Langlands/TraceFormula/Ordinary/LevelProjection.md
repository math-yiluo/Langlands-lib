# Lifting local classes to the outside level

This is a topological step in the measure comparison for the test
$f\times u^V$ of Arthur, *A stable trace formula I*, §1, p. 14 and
§3, pp. 48–49. Write $H_0$ for `levelGroup` in the norm-one group $H$,
$D$ for the local height domain and $Z_V$ for its central subgroup.
The outside compact open subgroup is $K$.

## Lifts and fibres

The projection $x\mapsto x_V$ on $H_0$ defines `inside` with values in
$D$. The continuous homomorphism `corrected` is
$$
  Z_V\times H_0\longrightarrow D,\qquad (c,x)\longmapsto c x_V.
$$
It is surjective. Given $y\in D$, extend $y$ by $1$ outside $V$.
Its height lies in the global central image, so multiplication by a global
central $z$ puts it in $H$. The outside component is central by splitting,
hence the resulting $x$ belongs to $H_0$. Take $c=z_V^{-1}$.

A local central correction disappears on $Z_V\backslash D$. If $x,y\in H_0$
have the same class there, $xy^{-1}$ has central component in $V$ and
outside component $kz'$ with $k\in K$ and $z'$ central. Thus $xy^{-1}k^{-1}$
is in the norm-one centre $Z^1$, giving $Z^1x=Z^1ky$ (`fibre_eq`).
Right translation by $x\in H_0$ preserves the outside level set on
$Z^1\backslash H$, and `placeClass` there intertwines this translation
with right translation by $c x_V$ for any $c\in Z_V$.

## Compactness

Assume the group scheme is locally of finite type and $D$ is locally
compact. The closed subgroups $H_0$ and $Z_V$ are locally compact and second
countable. The open mapping theorem for groups makes `corrected` open,
so its composite with the quotient map to $Z_V\backslash D$ is an open
surjection. Images of compact neighbourhoods of lifts cover any given
compact set $T$ by finitely many such images. Projecting those compact
neighbourhoods onto $H_0$ yields a compact $C$ whose local classes cover
$T$ (`compact_level_lift`). By the fibre calculation the preimage of $T$
within the level set is contained in the image of $K\times C$ under
$(k,y)\mapsto Z^1ky$. It is closed by continuity and closedness of the
level set, hence compact (`compact_level_preimage`).
