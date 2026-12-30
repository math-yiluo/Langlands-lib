# A rational wall for adjacent chambers

Let $A$ be a split torus mapping by $i$ into an affine group locally
of finite type over a field. Identify its real cocharacter space with
a Euclidean subspace $a$ by $e$. Assume the nonzero projections of
the finite set $R$ onto $a$ form precisely `actualRootVectors i hA e`.
Take generic cocharacters $\mu,\nu$ satisfying `RealizesChamber`
for chambers $P,Q$ adjacent along $v$.

`GalleryDirectionStatement` asserts that there is an `IsWallDirection`
between their rational evaluations. Its vanishing relative roots are
exactly those whose Riesz vectors lie in $\mathbb R v$. Thus the wall
has a vanishing root, its vanishing forms are rationally proportional
and change sign, and all other forms have the same strict sign at the
wall and both endpoints.

The construction uses a positive combination of the rational endpoints
annihilating the separating form. The extra identification of the
vanishing roots keeps track of the Euclidean coordinate used for
adjacent parameter comparisons.
