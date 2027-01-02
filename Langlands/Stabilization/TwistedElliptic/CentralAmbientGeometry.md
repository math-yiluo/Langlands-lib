# The preimage torus and its two quotients

For a central extension $K\xrightarrow{k} B\xrightarrow{\pi} H$ with torus kernel, write $D$ for the simply connected derived subgroup of $B$ and $Q$ for the cocenter. Given an identity resolution of $H$, let $W$ be its maximal torus and $S$ the torus in its simply connected derived cover. The internal lemma `CentralAmbientGeometry.diagram` constructs two exact sequences
$$
K\xrightarrow{j}V\xrightarrow{p}W,\qquad S\xrightarrow{s}V\xrightarrow{v}Q
$$
with $p\circ s$ the resolution differential and $v\circ j$ the map from $K$ to the cocenter.

* Form $V=B\times_H W$. The first sequence follows from the subgroup preimage construction. The central torus extension theorem makes $V$ a torus. As in `WeilZRegular`, its centralizer maps into the centralizer of $W$ since $V\to W$ is faithfully flat and quasi-compact. Self-centrality of $W$ thus gives maximality of $V$.
* The map on derived subgroups is a central isogeny. Uniqueness of the simply connected cover identifies the resolving cover with $D$ compatibly with projection to $H$. The pullback property now lifts the differential to $s$, a closed embedding since its composite into $B$ is one.
* The derived subgroup and $V$ have surjective product, so $V\to Q$ is surjective and hence flat as a surjection of tori. It is locally of finite presentation by finite type over the field. On every test scheme a point in its kernel comes from $D$ and maps into $W$. By the resolution preimage condition it comes from $S$. Conversely every point from $S$ lies in the derived group, proving the full kernel equality.
