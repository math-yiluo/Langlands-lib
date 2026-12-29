# Twisting the geometric adelic action

Let $F$ be a number field, $K=\overline F$, $B=K\otimes_F\mathbb A_F$, and $G$ a simply connected semisimple group over $F$. Suppose $n$ is a locally constant cochain on $\operatorname{Gal}(K/F)$ with values in $G(K)$ and its defect

$$n_\sigma\,\sigma(n_\tau)\,n_{\sigma\tau}^{-1}$$

belongs to the scheme centre. Write $N=\Delta n$ for the image under the diagonal inclusion into $G(B)$. `Adelic.exists_twisted_action` constructs a simply connected group $H$ over $F$ and an isomorphism $\psi:G(B)\to H(B)$ which identifies the diagonal subgroups and satisfies

$$\sigma(\psi(x))=\psi\big(N_\sigma\,\sigma(x)\,N_\sigma^{-1}\big).$$

## Construction

`factor_geom` applies `Adelic.factor_cochain` with test algebra $F$, embedding the values in $G(K\otimes_F F)$ and retracting by the right unit isomorphism of the tensor product. This gives $c$ on a finite Galois subextension $E$ which inflates to $n$. Centrality for $c$ can be tested after the faithfully flat extension $E\subset K$ by `mem_center_of_flat_surjective`. The order of factors in the descent construction is $c_{st}^{-1}c_s s(c_t)$. After scalar extension it is a conjugate of the defect of $n$, hence equals that defect by centrality.

`GaloisCocycle.exists_projectiveTwist` now gives $H$ with a natural isomorphism on points over the cover $\operatorname{Spec}E$. Its isomorphism of base changes and `isSimplyConnected_fieldExtension_iff` give simple connectedness of $H$. Evaluate the natural isomorphism at the inclusion $E\to K\to B$ to obtain $\psi$. Naturality along $K\to B$ proves the assertion on diagonal subgroups, using surjectivity of the isomorphism on $K$-points for the reverse implication. Naturality along the automorphism of $B$ on the first factor, followed by the descent identity on $E$, gives the displayed action formula.

This is the inner twisting step for comparing two cochains with the same central defect in the obstruction argument of Labesse, *Stable twisted trace formula, elliptic terms* (2004), §IV.2. The construction uses only the indicated finite Galois descent and point comparisons.
