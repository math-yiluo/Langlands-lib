# Dominant families in a component

The commuting-pair comparison in Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8 uses conjugacy classes in a
component of a complex reductive group. This module constructs a family
for studying these classes directly in the matrix model.

Write $H=G^0$ and let $s$ be a finite-order element of $Hr$, with
$s^k=1$ for $k>0$. Let $T$ be a torus of the connected centralizer
$C=C_H(s)^0$ with $C_C(T)^0\subseteq T$. The family consists of

$$r^{-1}a(st)a^{-1},\qquad a\in H,\quad t\in T.$$

Here $r^{-1}$ moves the family into $H$, the same connected group for all
choices of $s$ in the component. `dominant` proves polynomial density in
$H$ even after requiring a finite set of weights to separate at $t$.
Translate the testing polynomial by $r^{-1}$. For each $a$ the resulting
Laurent polynomial on $T$ vanishes everywhere by `RegularTorsion.avoiding`.
`TorsionCoset.dense_translate` extends vanishing to $sH$.

Choose the weights of `TorsionCoset.power_weights`, so that $t^k$ has
the centralizer of the whole torus. Adjoin entries of $a$ and its inverse,
torus coordinates with inverses, inverses of character differences and
the displayed entries. Under any complex specialization of this finitely
generated algebra, the group and torus variables still give such a pair.
`TorsionCoset.central` then puts $C_H(st)^0$ inside $T$. The result
`family` records this containment at every specialization.
