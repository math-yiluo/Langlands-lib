# Detecting a block Levi factor by normality

Let $D$ be the diagonal matrix with entries $2^{e_i}$ for integer weights $e_i$. Over an `RCLike` field, `HasNormalWeights e g` means that $B=g^{-1}Dg$ is normal. This condition allows the unitary decomposition for diagonal Levi pairs in `Dynamic.LeviCompatiblePolarIwasawa` to detect Levi representatives of normalizers.

Suppose $M$ is a subgroup of the block Levi for $e$, closed under conjugate transpose and containing $D$. If $g$ normalizes $M$, then $B$ belongs to $M$ and is central there, since $D$ is scalar on each weight block. In particular it commutes with its adjoint. This proves `HasNormalWeights.of_normalizes`.

For `HasNormalWeights.mem_blockLevi`, the columns of $X=g^{-1}$ are eigenvectors of $B$. Distinct weights give distinct eigenvalues. Apply `inner_eq_zero_of_normal_eigenvectors` to see that $X^*X$ is block diagonal. Its inverse $gg^*$ is therefore block diagonal. In a factorization $g=pu$ with $p$ block parabolic and $u$ unitary, this inverse equals $pp^*$. Hence $p^*$ lies in the same parabolic as $p$. The two triangularity conditions together say that $p$ belongs to the block Levi.
