# Matrix quotients and component groups

For $S=S_\psi$ and $Z=Z(\widehat G)^\Gamma$, Arthur, *The Endoscopic
Classification of Representations*, §4.1, printed pp. 168–169, (4.1.10) and
the definition immediately following it, uses

$$
 \bar S_\psi=S/Z, \qquad \mathcal S_\psi=\pi_0(\bar S_\psi).
$$

These are the groups used in Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv v5, §5.1, pp. 102–103,
in particular in (5.1.13). The same presentation works for central quotients
in Arthur (4.1.9) and Mok (5.1.9).

## Realizations

`MatrixRegular` expresses a function by a polynomial in the entries of the
matrix and its inverse. These coordinates generate the regular functions on
a closed matrix subgroup because the inverse determinant is the determinant
of the inverse. `CentralQuotient` requires a surjective group homomorphism
with central kernel and regular matrix entries.

For subgroups $S,Z$ of the same general linear group, `Barred S Z` presents
a reductive matrix group $K$ with such a projection $q:S\to K$. Its kernel
viewed in the ambient group must be precisely $Z$. The field
`component_image` records $q(S^0)=K^0$ in the intrinsic subgroup topologies.
This condition on a presentation expresses the usual identity component
property of surjective algebraic group morphisms over $\mathbb C$. Existence
of a presentation is a separate assertion. All the constructions here use
the actual matrix map and connected components.

## Two descriptions of the component group

`Barred.component_kernel` uses the inverse image of the image of $S^0$ to
obtain $q^{-1}(K^0)=S^0\vee\ker q$. The scoped normality instance follows
by continuity of conjugation, as in `EllipticCartanNormalizerComponents`.
The map `Barred.toComponents` is $S\to K\to K/K^0$. It is surjective by
composition and has kernel $S^0\vee\ker q$. Applying the first isomorphism
theorem gives `Barred.componentEquiv`, the multiplicative equivalence

$$
 S/(S^0\vee\ker q)\ \simeq\ K/K^0.
$$

The formula `Barred.componentEquiv_mk` on representatives shows that the
class of an element of the original centralizer goes to the component of its
image under $q$.
