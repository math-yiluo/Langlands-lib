# Multiplicity spaces in a tensor block

`MultiplicityTensorsStatement` is a linear algebra step in the decompositions of Arthur, *The Endoscopic Classification of Representations*, §4.6, pp. 213–215, Lemma 4.6.1, (4.6.2), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, pp. 140–142, Lemma 5.8.1, (5.8.9). Both proofs first separate the action of the centralizer from the standard representation of the parameter group with its plane factors still present. This page gives the underlying tensor identities. It does not decompose the resulting multiplicity representations into irreducibles.

Use finite basis sets $U,V$ for two multiplicity spaces and $I,J$ for their respective parameter spaces. Write $M_{UV}$ for the rectangular space of complex matrices and $M_U=M_{UU}$. The first linear equivalence is

$$
 M_{UV}\otimes M_{IJ}\simeq M_{U\times I,V\times J},\qquad X\otimes Y\longmapsto X\otimes_K Y,
$$

where $\otimes_K$ denotes the Kronecker product. For arbitrary square matrices $A,B,C,D$ on $U,V,I,J$ respectively,

$$
 (A\otimes_K C)(X\otimes_K Y)(B\otimes_K D)^t
   =(AXB^t)\otimes_K(CYD^t).
$$

Thus even when the second parameter matrix is evaluated at the conjugate group element as on Mok p. 140 before (5.8.4), the transpose in this calculation is ordinary transpose.

Write $S_\delta(U)$ for `TensorBlocks.Signed U δ`, the space of $X$ satisfying $X^t=\delta X$. On the diagonal, `Full` identifies

$$
 (S_1(U)\otimes M_I)\oplus(S_{-1}(U)\otimes M_I)\simeq M_{U\times I}.
$$

Each injection on pure tensors is again the Kronecker product. For $X\in S_\delta(U)$ the signed interchange $\eta(X\otimes_K Y)^t$ equals $X\otimes_K (\eta\delta Y^t)$ for any $\eta,\delta\in\mathbb C$. In the unitary application this gives the sign passed to the parameter matrix before the plane decomposition. Both Asai signs occur in Mok's list on p. 141.

For $\eta^2=1$, `Squares` gives the classical square decomposition

$$
 (S_1(U)\otimes S_\eta(I))\oplus(S_{-1}(U)\otimes S_{-\eta}(I))\simeq S_\eta(U\times I).
$$

The same pure tensor injections apply, with no normalization factor. For the symmetric square the two signs agree. For the exterior square they are opposite. These are the squares in Arthur's list on p. 214, applied here to a summand with multiplicity. The formulas also allow zero spaces.
