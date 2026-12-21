# The centralizer and its component quotient

`ParameterImage L P` retains the matrix homomorphism of a representative
$\psi_G:\mathcal L_\psi\times\mathrm{SL}_2(\mathbb C)\to{}^LG$, with
$P=\mathcal L_\psi$. In `Endoscopy.Generic.MatrixLGroup` coordinates the
first coordinate is `matrix` and the second is `projection` on $P$. The
field `overWeil` requires the pair to lie in the matrix L-group. This is a
restriction of the data to what is used in forming the centralizer. It
does not characterize which homomorphisms come from automorphic parameters.

## Ordinary and twisted centralizers

James Arthur, *The Endoscopic Classification of Representations* (2013),
§1.4, p. 32 and §4.1, pp. 168–169, (4.1.10), defines

$$
 S_\psi=\operatorname{Cent}(\operatorname{im}\psi_G,\widehat G),
 \qquad \overline S_\psi=S_\psi/Z(\widehat G)^{\Gamma_F},
 \qquad \mathcal S_\psi=S_\psi/(S_\psi^0 Z(\widehat G)^{\Gamma_F}).
$$

In the matrix realization an element of the dual group has second
coordinate one, so commutation can be checked on first coordinates.
`centralizer` is $S_\psi$, `scalars` restricts `Coefficient.fixedG` for
the untwisted L-group to $S_\psi$, and `Components` is $\mathcal S_\psi$.
`componentKernel` uses the identity component for the complex topology.
Its normality follows from continuity of conjugation and centrality of the
fixed centre. `proj` is the quotient map. The element `distinguished` is
the image of $(1,-I)$, central in $S_\psi$, and `s` is its class $s_\psi$.
`Generic` means that the Arthur factor acts trivially.

For a matrix $\theta$, `twisted` cuts the centralizer out of the coset
$\widehat G\theta$. In Arthur's application one takes the twist of the
ambient general linear group. The set need not contain the identity.

## Statement

`ParameterImageStatement` gives the inclusion of the fixed centre in
$S_\psi$, centrality of `distinguished`, $s_\psi^2=1$ and $s_\psi=1$
under `Generic`. For each point $y$ of the twisted set, it asserts that
$x$ belongs to this set exactly when $xy^{-1}\in S_\psi$.

Finally, given any surjective homomorphism $d:S_\psi\to X$ into a
commutative group with kernel $S_\psi^0$, the statement identifies
$\mathcal S_\psi$ with $X/d(Z(\widehat G)^{\Gamma_F})$. It specifies the
map on every representative. This is the quotient calculation used with
the determinant signs in Chung Pang Mok, *Endoscopic classification of
representations of quasi-split unitary groups* (arXiv:1206.0882v5), §3.4,
p. 74, (3.4.14)–(3.4.15). Surjectivity and the kernel description for a
specific system of signs are separate geometric assertions.
