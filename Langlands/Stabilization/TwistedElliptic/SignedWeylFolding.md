# One representative on the fixed and quotient tori

`Geom.orbitOperator` sums the composites of a root with its coroot over one period. This endomorphism of the ambient torus is invariant under conjugation by the twist by cyclic reindexing. For pairwise orthogonal roots, the product of the reflections is the identity minus this sum, as in `WeylFolding.exists_isNormalizingPoint_one_sub_sum`.

For `a`, use the orbit of `cc a`. This leaves an orthogonal orbit unchanged and replaces an adjacent root by its sum with its unique adjacent translate. The new orbit is orthogonal, so the product has a normalizing representative. After passing to the quotient, all translated coroots contribute the same scaled cocharacter. The root sum is unchanged by `cc`, giving the endoscopic root-coroot composite. On the fixed cover torus, all translated roots instead have the same scaled restriction. The coroot sum gives the second component of `prePair` after accounting for the scale.

`folded_representative` applies these identities to the same point. It carries the specified endoscopic reflection and conjugates the fixed cover inclusion by the restricted reflection formula.
