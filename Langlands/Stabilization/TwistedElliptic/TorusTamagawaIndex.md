# The Tamagawa index formula for tori

Let $K\xrightarrow{k} B\xrightarrow{\pi} H$ be a `CentralSequence` of
tori over a number field $F$. Write $X_T$ for the group of $F$-rational
characters of $T$, $\Gamma_T$ for its rational subgroup in $T(\mathbb A_F)$
and $P$ for the image of $B(\mathbb A_F)$ in $H(\mathbb A_F)$.

`TorusTamagawaIndexStatement` takes proofs of connected reductivity and
positive real numbers $x,y,z$ satisfying `HasConnectedOrder` for $K,B,H$,
respectively. It asserts positivity of the three indices

$$
 L=[X_K:k^* X_B],\qquad E=[\Gamma_H\cap P:\pi\Gamma_B],\qquad
 D=[H(\mathbb A_F):\Gamma_H P]
$$

and the equality

$$
 x z E = y L D.
$$

Here $L,E,D$ are `characterIndex k`, `liftingIndex π` and `adelicIndex π`
from [CentralTamagawaIndex](CentralTamagawaIndex.md). Positivity excludes
infinite index under the natural-number convention for subgroup indices.

This is the specialization of `CentralTamagawaIndexStatement` obtained by
requiring that $B$ and $H$ also be tori. In this case one can compare the
three orders using the cohomology sequence of geometric adelic classes.
The index on invariant classes in [TorusFixedClassIndex](TorusFixedClassIndex.md)
accounts for the difference between the adelic and rational lifting indices
after including the localization kernels.
