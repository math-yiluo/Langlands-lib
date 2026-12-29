# Combining the boundary modes of several parabolics

For a finite family of rows of spectral values $s_i$, `HasBoundaryModePairing` describes one face. For every positive normal distance $t$ it assumes a pairing

$$
g(t,i,k)=\sum_j e^{-(d_{ji}+d_{jk})t}\langle b_{ji},b_{jk}\rangle.
$$

The rates are positive. When $b_{ji}\ne 0$, the threshold satisfies $q_j=s_i+d_{ji}^2$. Distinct thresholds in the indexing family have mutually orthogonal coefficient spaces, including distinct indices with equal threshold values. The dimension bound applies to the range of the linear map whose columns are $\sum_j b_{ji}$.

`HasBoundaryModePairing.of_expansion` starts from the inner product of two vector-valued exponential sums. If a common finite-dimensional subspace contains their coefficients, its dimension bounds the boundary rank. Multiplying the pairing by a nonnegative constant is allowed. The proof uses `scaled_mode_inner` from `RankOneBoundaryModes` to absorb the square root of that constant in each coefficient, eliminate cross terms by orthogonality and keep all coefficients in the same subspace.

## Several faces

`HasRayBoundaryData.of_faces` assumes that the one-sided tail pairing at displacement $a\ge0$ equals the sum of the face integrals over $t>v_p a$, where each speed $v_p$ is nonnegative. Every face may use its own Hilbert space and finite index type. The proof uses their Hilbert direct sum and indexes the combined terms by pairs consisting of a face and one of its indices. Embedding each coefficient in its own coordinate preserves the within-face inner products and gives orthogonality across faces. Positive decay gives integrability of every exponential term, justifying the finite sum under each integral.

The combined boundary map takes values in the image of the product of the individual ranges under the coordinate inclusion. The dimension of that product is the sum of the individual dimensions. This proves the rank bound required by `RayBoundaryCount`, with no independence assumption on the images of the original rows.
