# The geometry of two special factorizations

`SpecialFactorGeometryStatement` isolates the choice of representatives and lifts in `SpecialFactorTransferStatement`. It is an internal formulation modeled on `AlignedFactorization`, with an inner twisting cochain on each side. It concerns any alignment and correction inducing the given transport, and assumes descent for the two special spaces.

For related cosets, the statement asks for representatives, factorizations and equivalences of the two simply connected covers on geometric adelic points. `SpecialProduct` describes how to pass from the first factorization to the second. The equivalences preserve and reflect geometric points. A geometric stable cochain $k$ and a geometric ambient point $p$ translate the two cover factors on the right, after the corresponding source torus actions. In these coordinates, the stable and ambient twists change by conjugation by the inverse of the translated stable factor, using its lift in the ambient case. The toral twist of the second factorization comes from the source toral action on a geometric point. The quotient coordinate transforms by the given transport on classes.

The statement also asks for an extension of the correction to the enlarged source torus. Acting on $k_σ$ by a Galois translate of a stable torus point produces that correction after taking classes. The corresponding action on its lift gives the product of the induced correction and the next component of the transport.

`SpecialFactorGeometryReductionStatement` says these data suffice for transfer of the two defects. The statements impose no choice of the defects in advance.
