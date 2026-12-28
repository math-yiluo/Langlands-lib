# The two parity characters on a regular slice

Assume the full centralizer in the neutral group of the slice torus $A$ is the ambient torus $T$. The chamber functional used by `SliceSpectrum` pulls back through the integral restriction of characters. `dual` expresses it as a dot product on the ambient lattice. It is regular by `restrict_root`, so `exists_ordered` equips the given ambient chart with a compatible choice of positive roots.

Under `MatrixSchemeStatement` and `MatrixRootSchemeStatement`, the ambient parity character is the product over all positive roots because every root has an opposite. For a compatible chamber, `parity_restrict` groups this product and the slice product by their common restricted weights. The two exponents of each character agree by `ambient_card` and `SliceSpectrum.joint_card`, both computing the dimension of one restricted tangent weight space. This compares multiplicities even when several ambient roots have the same restriction.

Conjugation by $s$ acts trivially on the restriction to $A$, so its lattice map preserves the ambient positive roots. Reindexing their product proves invariance on $T$. In particular the character is trivial at each $s^{-1}xsx^{-1}$ for $x\in T$. Together these identities give `matches_of_ordered`, the hypothesis `Matches` used in `twisted_formula`.
