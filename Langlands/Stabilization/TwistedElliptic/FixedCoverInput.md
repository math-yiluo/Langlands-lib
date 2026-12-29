# Fixed subgroups in the covering torus

`FixedCoverTorusStatement` is a geometric input to the elliptic comparison
of Labesse IV.1.3. It abstracts the fixed-subgroup calculation in
`EndoscopicTorusModelProof` to an automorphism preserving any Borel pair.

Over an algebraically closed field, let $C\to D\hookrightarrow G$ be a
simply connected derived cover. Suppose $\alpha$ preserves a Borel pair
$(B,T)$ and $A\hookrightarrow C$ represents the preimage of $T$. For an
automorphism $u$ of $A$ compatible with $\alpha$ on projection to $G$,
any closed subgroup $H\hookrightarrow A$ representing the fixed subgroup
of $u$ is a split torus. The preimage and the fixed subgroup are equalities
of subgroup functors, so the assertion concerns the whole fixed group.
