# Geometric actions of matrix normalizers

Fix a matrix pairing $P$ with original datum $U$ and marked dual torus $S$. The relation `P.Paired w x` from `MarkedNormalizer` says that the geometric automorphism $w$ on torus points and conjugation by $x$ on $S$ are dual actions. The isomorphism used for pullback on the dual side induces $w^{-1}$ on geometric points. The results below give an internal comparison of the torus actions in Labesse (2004), IV.3, pp. 517–518, with normalizers for the matrix data of Kottwitz–Shelstad (1999), §§2.1 and 7.1–7.2.

## Detecting the action

`Paired.normalizes` and `exists_paired_iff` use the alignment criterion to show that a matrix admits a paired action exactly when it normalizes $S$. `Paired.one_iff` shows that an action is trivial exactly when the matrix centralizes $S$ pointwise. In one direction geometric points detect the identity morphism of the split torus. In the other direction the injective marking and faithfulness of dual pullback on cocharacters detect that morphism.

For $w,v$ paired with $x,y$, the product $x^{-1}y$ is paired with $w^{-1}v$. Thus `Paired.eq_iff` gives
$$
 w=v \iff x^{-1}y\in Z(S).
$$
For $x,y$ in the ambient dual group, an ambient marking identifies this centralizer inside the group with the full torus $T$, giving `Paired.eq_iff_coset`.

## Bijections

Suppose $R$ consists exactly of the actions paired with matrices in a set $X$. Let $T_0$ be a subgroup such that $x^{-1}y\in T_0$ detects $x^{-1}y\in Z(S)$ for $x,y\in X$. Then `pairedCosetsEquiv` identifies $R$ with the cosets $xT_0$ for $x\in X$ normalizing $S$. The proof chooses a matrix for each action. Equality of cosets detects equality of actions, and every normalizing representative supplies an action.

* `weylClassesEquiv` takes $X=U.\mathrm{dual}$ and $T_0=S$. The dual model gives the centralizer property. The geometric Weyl elements admit torus isomorphisms by `endoscopicTransport` and `points_of_carries`, and `weyl_iff` identifies their paired matrices in $X$.
* `autClassesEquiv` takes $X=U.\mathrm{aut}$ and $T_0=T$. Under an ambient marking and `P.Transports`, the two directions of transport give the required set of actions. In the reverse direction a given matrix has only one paired action. This yields a bijection from the geometric automorphism group `A.Aut` to `P.autCosets U`.
