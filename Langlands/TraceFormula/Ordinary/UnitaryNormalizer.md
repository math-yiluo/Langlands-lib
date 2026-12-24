# Representatives of the Levi normalizer in a unitary compact

`RepresentsNormalizer j K` says every element normalizing the image of a group homomorphism $j$ belongs to the product of this image and $K$. The lemma `RepresentsNormalizer.map` transports the property along compatible group isomorphisms.

Given a closed star-stable matrix realization of a diagonal dynamic parabolic and Levi pair over an `RCLike` field, `representsNormalizer_unitary` proves this property for the specified Levi and the inverse image of the unitary group. It strengthens the information available from the ordered decomposition in `Dynamic.IsDiagonalLeviPair.isLeviCompatibleDecomposition_affineUnitarySubgroup`.

Indeed the matrix image of the Levi lies in the block Levi. It contains the diagonal weight value at two by the cocharacter evaluation formula. It is star-stable since conjugate transpose preserves the block diagonal condition and the ambient matrix image. The matrix of any point normalizing the Levi therefore has normal weights by `HasNormalWeights.of_normalizes`. Decompose the point as $pu$ with $p$ in the parabolic and $u$ in the unitary compact. By `HasNormalWeights.mem_blockLevi` the matrix of $p$ is block diagonal. The exact matrix membership test for the diagonal pair lifts $p$ to the specified Levi.
