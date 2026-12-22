# Norm-one restriction for the compact and Hecke topologies

Let $G$ be real reductive of inner type, $A_G$ its real split central
component, $M={}^0G$ its norm-one subgroup and $\zeta$ a continuous
circle character of $A_G$. Use the test spaces and inductive limits of
`Archimedean` with Arthur's inverse character convention from *A stable
trace formula I*, §1, pp. 13–14 of the retained PDF. The left and right
compact finiteness condition is as in Arthur, *On elliptic tempered
characters*, §1, p. 82. Write $g=a(g)\pi(g)$ for the central and
norm-one projections.

`Arch.Split.compactEquiv` and `Arch.Split.heckeEquiv` identify the
compact and Hecke spaces on $G$ with their ordinary counterparts on $M$
by continuous linear equivalences. Both send $f$ to its restriction,
with inverse $\varphi\mapsto [g\mapsto\zeta(a(g))^{-1}\varphi(\pi(g))]$.
The linear equivalences come from `ArchNormOne` and the identifications
for the trivial central subgroup in `ArchHecke`.

The proof of continuity has three parts.

1. For the compact-open topology of all mixed derivatives, restriction
   is continuous by precomposition with the inclusion after mapping the
   derivative words into the ambient Lie algebra. In the other direction,
   the undifferentiated extension uses continuous precomposition with
   $\pi$ and multiplication by a fixed continuous function. Induction on
   the derivative words uses `ArchSplitDerivative` to reduce each
   derivative to a sum of two terms controlled by shorter words.
2. Each support bound on $G/A_G$ maps to a compact bound on $M/\{1\}$
   by the descended projection. In reverse, take the compact image under
   the map from $M/\{1\}$ to $G/A_G$ induced by inclusion. These bounds
   are uniform over all functions supported on the respective pieces.
3. For the Hecke space, the maximal compact lies in $M$. Restriction
   transports each space of compact slices by linear precomposition in
   the two compact variables. Extension transports it in the opposite
   direction, with a scalar factor depending only on $g$ because the
   compact variables have trivial split projection. The images remain
   finitely generated.

The general lemmas `continuous_compact_of_pieces` and
`continuous_hecke_of_pieces` combine smooth continuity with these uniform
bounds. They factor each restricted map through one target piece and use
the universal property of the locally convex inductive limit.
