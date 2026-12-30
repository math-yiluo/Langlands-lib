# Transport of the ambient covering torus and quotient

`GeometricCovers.align_ambient` starts from an isomorphism of the stable
covering tori compatible with the stable cover comparison. It constructs
three further isomorphisms over the algebraic closure, for the ambient
torus, the torus on the ambient cover and the quotient torus.

The proof pulls subgroup functors back along the comparison isomorphisms.
An isomorphism preserves centralizers because, after every change of test
scheme, its map on points and the inverse map preserve commutation. A
commuting square with two isomorphisms also identifies the ranges of its
other two sides. Apply these facts to the stable subgroup and the image
of the stable covering torus. Their intersection in the formula
\(S = I \cap Z_G(\operatorname{im}(S_{\mathrm{sc}}))\) is thereby identified.

The resolution specifies the range of the ambient torus as the centralizer
of \(S\). It specifies the range of the ambient covering torus as the full
inverse image of this centralizer. Base change commutes with both operations,
so equality of the respective ranges gives isomorphisms of the represented
closed subgroups commuting with their inclusions.

Finally the comparison of ambient tori transports the full kernel of the
second quotient to the kernel of the first. The two fppf quotients are
quasi-compact since they are maps of affine tori over the algebraic closure.
The isomorphism supplied by `FppfQuotientComparison.iso` therefore completes
the quotient square.
