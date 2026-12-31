# Integral primitives over unramified completions

`unramified_two` takes a two-cocycle in the local points of a torus split by a finite Galois extension. Suppose the cocycle is integral and each variable factors through restriction to that extension. At an unramified finite place the theorem gives an integral cochain $b$ with
$$
b_\sigma\,\sigma(b_\tau)\,z_{\sigma,\tau}=b_{\sigma\tau}
$$
that factors through the same restriction.

The proof adapts the evaluation argument of `AdelicTorusUnramified` to degree two. A section of the surjection to the local decomposition group and integrality give a cochain in the local units tensored with the cocharacter lattice. Injectivity and equivariance of integral evaluation transport the cocycle identity to that module. By `integral_vanishing` in `AdelicTorusUnits` the class vanishes in degree two. Evaluate the resulting primitive and invert it for the indicated sign convention. Injectivity of the decomposition homomorphism gives the claimed factorization.
