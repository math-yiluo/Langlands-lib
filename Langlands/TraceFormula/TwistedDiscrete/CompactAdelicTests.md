# Discreteness from compact adelic tests

Consider a representation $\rho$ of $G(\mathbb A)$ on a complex Hilbert space $E$, where $G$ is affine over a number field and locally of finite type. For a subspace $V$, `HasCompactAdelicTests` requires that for every smooth compactly supported adelic test $h$ the operator
$$
V\to E,\qquad y\mapsto \int h(g)\rho(g)y\,dg
$$
is compact. Use the library Haar measure throughout. Suppose a smooth relative dimension is given, the representation preserves norms and its orbits are continuous.

* `HasCompactAdelicTests.compact` extends compactness on a closed invariant $V$ to every continuous compactly supported weight.
* `HasCompactAdelicTests.le_discretePart` then proves $V\subseteq E_{\rm disc}$, where the discrete part is the closed span of the closed irreducible subrepresentations.
* `HasHilbertSchmidtTests.discretePart_eq_top` applies this to the whole representation when all smooth tests give Hilbert–Schmidt operators. This implication needs no assumption about the split centre.

The argument generalizes the approximation in `GroupSchemeFullAEL2CuspidalCompactnessProof`. For a continuous compactly supported $f$, choose a compact identity neighborhood $B$ and put $D=B\operatorname{supp}(f)\cup\operatorname{supp}(f)$ with closed support. Apply `exists_rightConvolution_approximation_in_nhds` to $x\mapsto f(x^{-1})$ on $D^{-1}$, with test $h$ supported in $B$ and error $\varepsilon/(1+\operatorname{vol}(D))$. Inversion of the argument gives the same bound for $h*f-f$ on $D$. Both functions vanish outside $D$. The product measure shear $(a,b)\mapsto(a,ab)$ and Fubini give integrability of the convolution. Integrating the bound proves `exists_testConvolution_L1`.

Integration preserves $V$ by closedness and invariance. The restriction of $\rho(h*f)$ factors through the bounded action of $\rho(f)$ on $V$, followed by the compact map $\rho(h)|_V$. The integral norm estimate gives approximation in operator norm. Compact operators form a closed set. Now `invariantSubspaceDiscreteDecomposition` supplies closed irreducible subspaces whose closed span is $V$, proving the inclusion.
