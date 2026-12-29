# Integral representatives of chambers

Let $A$ be a split torus mapping by $i$ to a smooth connected affine
group over a field. Give its real cocharacter space coordinates in a
subspace $a$ of a finite-dimensional Euclidean space by a linear
isomorphism $e$. Assume that $R$ satisfies `IsRootSet` and that the
nonzero projections of its members onto $a$ are exactly the vectors
`actualRootVectors i hA e` representing evaluation of the relative
roots of $i$.

`RealizesChamber` means that the integral cocharacter has the same
sign on every relative root as a single regular point of the given
chamber, using these coordinates. `GalleryRealizationStatement`
asserts the existence of a choice of such representatives for all
chambers in `parabolics R a`. The choice satisfies `GallerySigns`.
Every representative is generic for $i$ and its composite with $i$
has centralizer equal as a subgroup functor to the centralizer of $i$.

This criterion combines finite integral sign realization with the
centralizer theorem for generic cocharacters. The projection hypothesis
ensures both regularity on the actual roots and the availability of
ambient root vectors testing the two signs. Identifying those
projections for a particular group is a separate geometric input.
