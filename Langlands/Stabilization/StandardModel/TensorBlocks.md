# Tensor coordinates along a direct sum

`TensorBlocksStatement` gives the block calculation used in the first step of Arthur, *The Endoscopic Classification of Representations*, §4.6, pp. 213–215, Lemma 4.6.1, (4.6.2), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, pp. 140–142, Lemma 5.8.1, (5.8.9). It is derived by splitting the two indices of a tensor along the summands of the defining representation. Arthur describes the rectangular matrix action on p. 213 and both squares on p. 214. Mok gives the matrix action over the index-two subgroup just before (5.8.4).

Let $I$ be finite and linearly ordered. Each $V_i$ is a finite **basis index set**, so the basis of the direct sum is indexed by $\Sigma_i V_i$. Write $D(A)$ for the block diagonal matrix with blocks $A_i$, and $X_{ij}$ for `part V X i j`. The linear equivalence `Total V` to `Pieces V` sends $X$ to all its ordered blocks. For arbitrary square matrices $A_i,B_i$ and any complex $\eta$, the two action formulas are

$$
 (D(A)XD(B)^t)_{ij}=A_i X_{ij}B_j^t,\qquad
 (D(A)(\eta X^t)D(B)^t)_{ij}=A_i (\eta X_{ji}^t)B_j^t.
$$

Here $t$ is ordinary transpose. In unitary tensor coordinates the second formula exchanges the two block indices, as needed for signed interchange. Both ordered blocks remain available for $i\ne j$.

For $\eta^2=1$, `Signed` is the eigenspace $X^t=\eta X$. Restriction to the diagonal and strictly upper blocks gives a linear equivalence with `Upper V η`, the product of the $\eta$-eigenspaces on the individual summands and one unrestricted rectangular matrix for each $i<j$. The lower block is $X_{ji}=\eta X_{ij}^t$. Congruence by $D(A)$ preserves the eigenspace. This gives the symmetric and exterior square conventions for $\eta=1$ and $-1$ respectively, without any factor of two.

This calculation applies once a basis adapted to the summands is given. It does not assert irreducibility of multiplicity representations or identify the induced representations in (5.8.4).
