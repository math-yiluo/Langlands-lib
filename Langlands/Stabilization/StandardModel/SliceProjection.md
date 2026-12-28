# Image of the normalizer of a translated torus

This is an auxiliary calculation for comparing Weyl groups in the argument of
Arthur, *Unipotent Automorphic Representations: Global Motivation*, §8,
pp. 60–66. Let $G$ be a complex reductive matrix group, $H=G^0$, and $s\in G$
of finite order. Let $A$ be a maximal torus of $C_H(s)^0$ and choose a maximal
torus $T$ of $H$ containing $A$. By `RegularSlice`, $T=C_G(A)^0$, the element
$s$ normalizes $T$, and $A=(T^s)^0$.

Write $N$ for the stabilizer in $H$ of the translate $sA$ under conjugation.
By `RegularSlice.inclusion`, $N\le N_H(T)$. The theorem `SliceProjection.image`
identifies its image in $N_H(T)/T$. For $x\in N_H(T)$ it proves

$$
 xsx^{-1}\in sT\quad\Longleftrightarrow\quad
 \exists y\in N,\quad y^{-1}x\in T.
$$

Thus the image consists of the classes commuting with $sT$ in $N_G(T)/T$.
The equivalence concerns existence of lifts. It leaves their multiplicities
in $N/A$ open.

## Proof

* Put $B=N_G(T)$. Its identity component centralizes $T$ and hence lies in
  $C_G(T)^0=T$. The reverse inclusion follows from connectedness of $T$.
  The algebraicity of $B$ and reductivity of its identity component give
  `identity` and `red`.
* `fixed_translate` uses commutativity of $T$ to show $C_T(st)=C_T(s)$ for
  $t\in T$. Thus if $x\in B$ carries $s$ into $sT$, conjugating the connected
  fixed subgroup in $B^0$ shows that $x$ normalizes $A$ (`fixed_normalizer`).
* For any torsion element $u\in sT$, the elements $u$ and $s$ are in the same
  component of $B$. The connected centralizer of $s$ in $B^0$ is $A$, itself
  a torus. Apply `ComponentSlice.overlap` in $B$ to maximal tori at $u$ and
  $s$. This gives $a\in B^0=T$ with $aua^{-1}\in sA$ (`correct`).
* Take $u=xsx^{-1}$. Then $y=ax$ normalizes $A$ and sends $s$ into $sA$,
  so it stabilizes $sA$. Since $y$ normalizes $T$ and $xy^{-1}=a^{-1}\in T$,
  we have $y^{-1}x\in T$ (`lift`). Conversely, if $y$ is such a lift, then
  $xy^{-1}\in T$. Conjugation by this element preserves $sT$, which contains
  $ysy^{-1}$. This proves the reverse implication.
