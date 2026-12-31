# Finite index of central character restriction

`CentralSequence.characterIndex_pos` bounds the index of the image of rational
characters of $B$ in the characters of the central kernel $K$.
Choose a split component $i\colon A\to K$. Restriction $i^*$ is injective by the
central split torus character theorem. The composite $k\circ i$ is a closed
central split torus in $B$, so `finiteIndex_range_characterRestrict` applies
to it. By injectivity of $i^*$,

$$
[X_F(A):i^*k^*X_F(B)] =
[X_F(K):k^*X_F(B)]\,[X_F(A):i^*X_F(K)].
$$

The left side is nonzero in Lean's natural number index convention. Thus the
first factor is nonzero, as required for the character factor in `CentralTamagawaIndex`.
