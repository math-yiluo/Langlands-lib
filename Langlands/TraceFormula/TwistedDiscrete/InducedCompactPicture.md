# Isometric compact picture of the induced Hilbert space

Let $X$ be an `InducingParabolic`. Let $V$ be a complete complex subspace of the canonical Levi quotient $L^2([M])$ containing `leviSection` for every inducing form and every $k\in K$. The full quotient space is allowed. Using the discrete subspace requires a proof of this containment.

`compactSection` regards the normalized Levi restriction as a continuous $V$-valued function. `exists_compactPicture` gives a number $C>0$ and a complex linear isometric embedding

$$
J\colon H_P \longrightarrow L^2(K,V)
$$

where $H_P$ is the weighted induced Hilbert space and $K$ carries probability Haar measure. If $x$ is represented by an inducing form $\phi$, then $Jx$ is the class of $\sqrt{C}\,\operatorname{compactSection}(\phi)$. There is no assertion of surjectivity.

The same $C$ compares the inner product of classes $x,y$ represented by $\phi(\cdot a),\psi(\cdot b)$ with the integral of their translated Levi slice pairings.

$$
\langle x,y\rangle = C\int_K \langle
 \operatorname{leviAt}(\phi,ka),\operatorname{leviAt}(\psi,kb)\rangle\,dk.
$$

This follows from `exists_leviSection_pairing` and the representatives given by `leviAt_ae`. Taking both translations equal to the identity shows that the pairs of weighted classes and scaled compact sections preserve inner products. The argument behind `dense_of_inducing_forms` is the defining closed-span construction of the induced space. The proof of `isometry_of_dense_graph` extends the pairs to a continuous linear map with `exists_continuousLinearMap_of_inner_eq`, checks norm preservation on their linear span and passes to its closure. It therefore does not require an initial choice of representatives for the completed space.
