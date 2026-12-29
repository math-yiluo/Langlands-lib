# Placing rational tori in a geometrically preserved pair

`preservedAmbientTorus` proves `PreservedAmbientTorusStatement`. Write
$i:I\hookrightarrow G^*$ for the stable model and $\alpha$ for the
geometric automorphism $\operatorname{Int}(q)\theta^*$.

First factor the given map $S\to I^\circ$ through its closed torus image.
Use `exists_maximalTorus_extension_of_finiteType` twice. Extend this image
to a maximal torus $A$ of $I^\circ$, and extend $A$ inside $G^*$ to a
maximal torus $T$. The composite of the factor maps gives the required
factorization over the number field.

Over the algebraic closure, `StableModel.identityGeometricIso` and
`Centralizer.exists_stableIdentityIso` identify $I^\circ$ with the
identity component $H$ of the full fixed group of $\alpha$, compatibly with
the maps into $G^*$. Maximality of $A$ and $T$ persists under base change.
In an initial preserved Borel pair with torus $U$, choose a cocharacter
fixed by $\alpha$ whose dynamic centralizer is $U$, using
`QuasiSemisimpleFixed.exists_fixed_cocharacter`. The cocharacter factors
through $H$ by connectedness of the multiplicative group.

The lemma `move_regular` conjugates this cocharacter into $A$ by a point
of $H$. The conjugation commutes with $\alpha$, so the conjugated Borel
pair is still preserved. Its torus represents the dynamic centralizer
of the new cocharacter. Since this cocharacter factors through $T$, that
centralizer contains $T$. Maximality of $T$ gives equality of the two
geometric subgroup functors.
