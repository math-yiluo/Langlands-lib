# Haar coordinates for a split height

`HeightSplit G A` consists of continuous group homomorphisms $h:G\to A$ and $z:A\to G$ with $hz=1_A$ (the identity map) and central image for $z$. Both groups are topological groups. The construction supplies the change of measure needed to treat the height Fourier coefficient of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206. The general group lemma here is derived from Haar uniqueness. It also applies to the multiplicative copy of a real vector space.

Write $K=\ker h$. `HeightSplit.coordinates` identifies $K\times A$ with $G$ by $(k,x)\mapsto k z(x)$. Centrality makes this a homomorphism. Its continuous inverse sends $g$ to $(g z(h(g))^{-1},h(g))$.

For second-countable locally compact groups with Borel measures and $A$ Hausdorff, fix Haar measures $\mu$ on $G$ and $m$ on $A$. For any $a\in G$, `HeightSplit.exists_fibre` gives an s-finite measure $\nu$ on $G$ concentrated on $h(ag)=1$ such that

$$
  ((g,x)\mapsto g z(x))_*(\nu\otimes m)=\mu.
$$

In the proof $K$ is closed. Push the product of its Haar measure $dk$ with $m$ through the coordinates to get a Haar measure $\mu'$ on $G$. Choose $r$ by $\mu=r\mu'$ using `Measure.isMulLeftInvariant_eq_smul`. Rescale $dk$ by $r$, leaving $m$ fixed. Push $r\,dk$ forward by $k\mapsto a^{-1}k$ to obtain $\nu$. The support assertion holds pointwise on this image, and the stated product formula follows by left invariance under $a^{-1}$. Thus the normalization works even when $a$ has nontrivial height.
