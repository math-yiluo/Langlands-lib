# Computing the ambient class order from a central extension

Let $K\to B\to H$ be a central extension over a number field with torus kernel, $B$ connected reductive and $H$ smooth and affine. Suppose the derived subgroup $D$ of $B$ is simply connected and $q:B\to Q$ presents the cocenter as an fppf quotient torus. Write $k$ for the inclusion of $K$.

`CentralAmbientPairStatement` asserts that for every torus resolution $R$ of the identity of $H$,
$$
\operatorname{Nat.card}(R.\mathrm{AmbientClassH1})=
\operatorname{Nat.card}\,\mathbb H^0(F,[C_K\xrightarrow{q\circ k} C_Q]).
$$
Here $C_U$ denotes geometric adelic classes, and the right hand complex is `TorusClassOrder.pair` in degrees $-2,-1$.

This internal comparison is motivated by the connected Tamagawa index formula. Pulling the resolving maximal torus back to $B$ gives two quotient descriptions, with kernels $K$ and the resolving torus of the simply connected cover. They lead to a common complex mapping to both sides. The statement needs no assumption that $K$ is induced.
