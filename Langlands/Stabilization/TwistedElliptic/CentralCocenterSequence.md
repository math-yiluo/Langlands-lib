# Exactness on cocenters

Take a central torus extension $K\xrightarrow{k} B\xrightarrow{\pi} H$ over a field with connected reductive groups and simply connected derived group of $H$. `CentralSequence.cocenters` constructs a commuting square with vertical arrows $q:B\to V$ and $r:H\to W$ the cocenter maps and bottom arrow $p:V\to W$. It gives the central torus extension $K\to V\to W$ with first map $q\circ k$.

The map on derived groups is a central isogeny and hence an isomorphism by simple connectedness of the target. Thus one simply connected group $D$ embeds into both groups, with the embeddings related by $\pi$. The cocenters exist by `cocenterQuotientExistence`. Descend $r\circ\pi$ through $q$ by fpqc descent since it kills $D$. The resulting map $p$ is surjective by composition, flat as a torus surjection and locally of finite presentation over the field.

The composite $K\to V$ is monic because $D$ embeds into $H$, and hence it is closed by the closed embedding theorem for tori. To compare its image and the kernel of $p$, pull back both subgroup functors along the fppf quotient $q$. On each test scheme a $B$-point mapping into $D$ in $H$ differs from a point of $D$ by a point of $K$. Conversely a point whose image in $V$ comes from $K$ differs from a point of $K$ by a point of $D$. These two inclusions give equality by `SubgroupFunctor.range_eq_of_comap_eq_of_fppf`.
