# Matched cusp forms at the auxiliary place

At a finite place with one extension place, the completed tensor algebra is a field. The matrix isomorphism `uniqueFiniteLocalMatrixEquiv` identifies its general linear group with the actual completion group upstairs. Its forward map is the unique coordinate of `finiteTensorGLCoordinates`.

`auxiliaryCuspFormTensor` assumes the local matching assertion `TwistedSupercuspidalCuspFormMatchingStatement` and a σ-intertwiner for the pulled-back irreducible supercuspidal representation. It gives a lower cusp form and an upper cusp form in actual completion coordinates. The grouped upper test is concordant with the lower test for the prescribed Haar measures and has nonzero twisted trace for the given intertwiner.

The proof carries supercuspidality and irreducibility to the completed tensor algebra. It applies local matching there, then pulls the resulting upper test back along the inverse matrix isomorphism. The product over the unique extension place recovers the very same test, so the matching and twisted trace persist for the original measures. On each block unipotent subgroup the field isomorphism transports Haar measure and the integrals of the translated tests. This gives vanishing constant terms in the actual completion.

The auxiliary-place use of local cusp-form matching follows Henniart–Lemaire, *Changement de base et induction automorphe pour GL(n) en caractéristique non nulle*, II.6.3–6.4. The coordinate and Haar transports follow from the completed tensor comparison and change of variables for the block unipotent subgroups.
