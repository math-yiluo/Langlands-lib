# Degree-one comparison for an aligned elliptic pair

`MatrixPairing.NormMark.comparison` constructs a type equivalence
between the image of `CentralDifference.projection` on components
and `DegreeOneCokernel` for the resolution of a special point.
In particular these two indices agree. This is the degree-one part
of the comparison of Labesse, *Stable twisted trace formula, elliptic
terms*, IV.1, p. 511 with Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §6.4, pp. 99–100.

The inputs are an elliptic endoscopic pair over a number field and
its matrix pairing, `NormMark`, an `Alignment` with the special point,
reductivity of the ambient matrix model, and a diagonal Cartan for the
endoscopic dual. The marking requires the marked endoscopic torus to
be conjugate in the ambient dual to the image of the dual norm.

## Construction

The signed projection of the cocharacters of the image torus is
Galois equivariant. `NormMark.range_eq` identifies its image with
the relative characters. Restrict its codomain to this submodule.
The matrix twist has finite order, so `imageProjection_eq_zero_iff`
gives the integral kernel of this surjection. These two facts give
`relativePresentation`. The sign makes the map between the ambient
and relative presentations equal to pullback minus the identity,
by `imageProjection_v`.

`LatticePresentation.transport` precomposes a projection with the
inverse isomorphism on the target torus of a presentation. The
commuting square transports the kernel in both directions. Apply
this construction to the ambient and relative rows using the
isomorphisms in the alignment. The inverse square for the quotient
map gives commutativity on the new rows. Ellipticity supplies the
invariant kernel condition in `Elliptic.latticeSquare`. The resulting
`LatticeSquare.comparison` gives the asserted equivalence.
