# From ambient conjugacy to a norm coroot

This module applies the length criterion of `StableCorootLength` to an admissible torus. It supplies the last step of the geometric coroot comparison in `StableCorootImageProof`.

`StableCoroot.length_eq` considers conjugate cocharacters of a split maximal torus of a connected reductive group. The theorem `exists_weylCocharacterAction_eq_of_homConjugate` gives a Weyl element carrying one to the other. Choose a normalizer representative. Its action permutes the roots, since it preserves the root set and acts injectively on the character lattice. Reindexing the finite sum of squares by this permutation and using invariance of the character–cocharacter pairing proves equality of the canonical squared lengths.

For `EndoscopicTorus.Geom.coroot_of_conjugate`, let $v$ be a cocharacter of the fixed cover torus and $y$ its image in the ambient torus. Suppose a root $a$ pairs to two with $y$. Let $z$ be its coroot orbit sum, and assume that $z$ and $z-\langle a,z\rangle y$ are conjugate in the ambient group. The length equality applies. The image $y$ is fixed by the twist and lies in the coroot span by `MarkedIndex.Frame.fixed` and `MarkedIndex.mem_span`.

The length criterion gives $y=z$ or $y=2z$ with $\langle a,z\rangle=1$. The norm coroot of `orbitOf` maps to $z$. Injectivity of `toTorusX` recovers the conclusion on the fixed cover torus. In the doubled case `short_orbitOf` identifies the restricted root as multipliable.
