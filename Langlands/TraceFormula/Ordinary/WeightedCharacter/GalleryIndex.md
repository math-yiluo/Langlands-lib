# One index per restricted root line

Fix a chamber $P$ of the Levi space $a$. A `GalleryIndex` is a finite subset $A$ of the ambient root set $R$ whose restrictions are nonzero, with exactly one representative for each line spanned by a nonzero restricted root. All representatives are negative in $P$.

`GalleryIndexStatement` gives existence of such a set. For every choice, each representative is positive on one side of some adjacent pair and negative on the other. For every adjacent pair there is exactly one representative whose sign changes.

This is the indexing convention needed for chamber products such as `muNormalize` in `RegularNormalization`. In particular $A\cap S$ records the lines separating $P$ from $S$. It uses one orientation per wall even in the presence of multiple roots. The actual length of a representative is unrestricted, so a one-variable factor must use the corresponding coordinate scale. The assertions follow from root sign symmetry and gallery induction on the Euclidean arrangement of `Langlands.GMFamily`.
