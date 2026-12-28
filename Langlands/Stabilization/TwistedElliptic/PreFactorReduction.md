# From coroot images to the pre-endoscopic factorization

`preFactor_of_stableCorootImage` proves `PreFactorStatement` assuming
`StableCorootImageStatement`. It implements the lattice argument in
Labesse, *Stable twisted trace formula: elliptic terms* (2004),
Lemma II.4.4, pp. 495–496, and gives the descent to the base field.

## Testing the character

Let \(g:S_{\rm sc}\to U_{\rm sc}\) be the map at the aligned special
point. Suppose \(\kappa\) kills every image under \(g_*\). Apply the
comparison to a coroot. An image equal to a norm coroot \(b\) is a
generator of `preLattice` because \(\kappa(b)=1\). In the other case
the image is \(2b\) for a multipliable restricted root.
Then \(\kappa(b)^2=1\). If \(\kappa(b)=1\), add the generator \(b\)
to itself. If \(\kappa(b)=-1\), the doubled element is itself among
the prescribed generators in `preCoroots`.

## Integral generation and descent

`LatticeTorus.factor_of_coroots` works for a maximal torus of any simply
connected group over a perfect field. After base change to an algebraic
closure the torus is split and maximal, and the group remains simply
connected. For a reduced root datum supplied by `rootDatumExistence`,
`splitSimplyConnectedCorootSpan` gives integral generation of the
cocharacter lattice by its coroots. The preimage of the prescribed
sublattice under the induced linear map contains these generators,
so it contains every cocharacter.

In `LatticeTorus.factor`, let \(P.i:A\to U\) realize the prescribed
sublattice \(Y\). Restrict the codomain of \(g_*\) to \(Y\), then
compose with the inverse of `P.latticeEquiv` to obtain a map to
\(X_*(A)\). Its composite with \((P.i)_*\) is \(g_*\), so injectivity
of \((P.i)_*\) and Galois equivariance of both given maps imply
equivariance of the lift. `Endoscopy.Rigid.exists_hom_of_latticeMap`
realizes it by a homomorphism \(j\) over the ground field. Equality on
geometric cocharacters gives \(P.i\circ j=g\) by `hom_ext_geometric`.
This works for an arbitrary sublattice, including one with torsion in
the quotient.
