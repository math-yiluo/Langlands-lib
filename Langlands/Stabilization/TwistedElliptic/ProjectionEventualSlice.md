# Projection slices outside growing sets of places

For a subgroup $S$ of an adelic group, `awayCut S U s` is the part of
$S\cap U$ trivial on $s$, as a subset of the full group away from $s$.
Here $U$ can be any compact identity neighborhood in the ambient group.
This construction allows two projections to use independent ambient
neighborhoods while still using the same neighborhood in the kernel.

`eventually_hasSlice_cut` considers maps $K\xrightarrow{k} B\xrightarrow{\pi} H$
with $k$ a closed embedding on adeles and $\pi$ open on adeles. Suppose
$S=\pi^{-1}(T)$ and $k$ takes values in $S$. Fix compact identity neighborhoods
$W,U,V$ in the three ambient adelic groups. For all sufficiently large finite
sets $s$ the cuts of $S$ and $T$ have `HasSlice` with kernel set the part
of $W$ trivial on $s$. No exactness assumption is needed for this set identity.
`eventually_hasSlice_image` applies the result to the full groups with
neighborhoods pulled back through closed embeddings.

The key observation is that, on a compact set, vanishing at a sufficiently
large finite set of coordinates forces membership in any given identity
neighborhood. Indeed the nonidentity coordinate loci cover the complement of
the interior of the neighborhood in that compact set. Apply this to $UU$ and
$U^{-1}$ to get the subgroup property, and to $k^{-1}(U)$ and $W$ to identify
the kernel cut. For the projection, the inclusion of the image follows from
compactness of $\pi(U)$. The reverse inclusion uses openness of $\pi$ to
lift to $U$ and then resets the components on $s$ to the identity. Such
truncations remain in $U$ for large $s$ by the same observation applied to the
compact coordinate hull of $U\cup\{1\}$. The hull argument adapts
`Ordinary.Spectral.isCompact_coordinateHull` to arbitrary field universes,
using uniform integrality of regular functions on compact sets. Finally
`hasSlice_subgroup` gives the asserted fiber description.
