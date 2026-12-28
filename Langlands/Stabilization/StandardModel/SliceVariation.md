# Root signs for different lifts of a torus action

`SliceSpectrum.variation` extends the fixed-point calculation of `SliceParity` to two normalizer elements $b,c$ inducing the same character matrix $M$. Suppose $b$ fixes the torsion element $t$ and $c$ fixes the torsion element $t z^2$, with $z$ written in torus coordinates. Let $F$ be the action of $b$ on torus points. The ratio of the two signs, final over initial, is the character `SliceSpectrum.parity` at $F(z)z^{-1}$.

First, `eigen_product` writes the sign at $t$ as the product of $-l$ over positive labels $(a,l)$ whose weight is sent to the negative side. Indeed, on such a label the reorientation in `SliceSpectrum.orient` replaces $l$ by $l^{-1}$. Writing $J(1)=1$ and $J(l)=1-l$ otherwise, multiplication by $-l$ takes $J(l^{-1})$ to $J(l)$ except at $l=1$, where it changes the sign. The product of the nonzero $J$ factors cancels because reorientation permutes the labels. The remaining factors give the sign by `SliceSpectrum.factors`.

The shift of the base point sends $l$ to $l\,a(z)^{-2}$. For each label, the shifted factor times $a(z)$ equals the old factor times the reoriented weight evaluated at $F(z)$. Multiplication over the shift bijection and reorientation permutation proves the formula. This argument imposes no order-two restriction on $F(z)z^{-1}$.
