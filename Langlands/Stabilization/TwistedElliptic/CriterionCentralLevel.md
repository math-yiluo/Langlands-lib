# Finite fields of definition for central factor sets

These lemmas isolate finite-level data for the central defect in the geometric realization argument for Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2, pp. 513–515. The proofs use the finite scheme centre, maximal-torus centralizers and functoriality on points.

## The centre and the arguments

For a semisimple group $G/F$ over a number field, `central_level` takes the cardinality of the geometric points of the finite scheme centre as a common exponent. Their images in $G$ are all defined over some common finite Galois extension $D/F$. Indeed, apply `factor_geom` to the constant cochain with each value, then take an upper bound of the finitely many resulting fields. Over any larger finite Galois field $E$, centrality descends by faithful flatness. Since every maximal torus is its own centralizer, these points lift to $T(E)$ for **every** maximal torus $T\to G$ over $F$.

Write $m_\sigma$ for the locally constant cochain over the geometric adeles and $z(\sigma,\tau)$ for the central geometric point whose diagonal image is $m_\sigma\sigma(m_\tau)m_{\sigma\tau}^{-1}$. In `central_cocycle`, injectivity and equivariance of the diagonal reduce the identity

$$
\sigma(z(\tau,j))z(\sigma,\tau j)=z(\sigma\tau,j)z(\sigma,\tau)
$$

to associativity and commutation with the central factors. The proof of `central_arguments` factors $m$ through a finite Galois level $L$. Compatibility of the Galois action with extension of coefficients shows that the two arguments of $z$ factor through restriction to $L$ as well.

## Returning to geometric points

`SolvesFactorSets F L E B` means that each two-cocycle for $\operatorname{Gal}(E/F)$ in the module $B$, with a common positive annihilator for its values and arguments factoring through restriction to $L$, is an explicit coboundary.

For finite Galois subfields $L\subseteq E\subseteq\overline F$, `realize_on_module` assumes this property and an injective equivariant map from the multiplicative version of $B$ into $G(\overline F)$ whose image contains all values of $z$. It chooses preimages using lifts of automorphisms. Independence of lifts follows from the factorization of the arguments and transitivity of restriction. The cocycle identity and the exponent bound follow by injectivity. Solving in $B$ and inflating gives a locally constant geometric cochain with defect $z$.
