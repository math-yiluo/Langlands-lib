# Ellipticity from the joint fixed torus

For the matrix comparison of Labesse IV with Kottwitz–Shelstad §2.1, `MatrixPairing.translatedDatum_isElliptic` proves ellipticity of every translation constructed from an ambient marking, a full lift, a compatible central class and a continuous translation section. It applies even if neither connected centralizer contains the other. The initial pairing is for an elliptic endoscopic pair as in `MatrixPairing`.

## Connected subsets of the joint image

`jointImage` is the image in the ambient matrix group of the subgroup of the dual torus fixed by the twist and by Galois. In `jointImage_central` let $S$ be any preconnected subset of this image containing the identity. Lift its elements to points of the dual torus. The lifts are unique because the torus embedding is faithful. Their evaluations on all cocharacters are continuous by `coordinates_continuous`, using diagonalization of the embedding.

On the cocharacters coming from the simply connected covering torus, `jointFixed_exponent` bounds these evaluations by a common finite group of roots of unity. Here the finite order of the twist follows from its matrix realization. Each coordinate is therefore constant on $S$ and takes the value one. The description of the ambient centre by restriction to the covering torus gives centrality of $S$. Applying this to the identity component of a fixed centre gives `elliptic_of_jointImage`.

## The fixed centre of a translation

An element of the translated fixed centre commutes with the marked torus, so the centralizer condition of the marking places it in the full torus. There it commutes with the multipliers used in the translation. Cancelling them shows that it commutes with the original twist and with the original normal lifts of Weil elements. Thus its unique torus coordinate is fixed by the twist and by the image of the Weil group. The Galois action on the cocharacter lattice has open kernel, so density gives invariance under the full Galois group. This proves `translated_fixedCentre`, the inclusion needed for the ellipticity criterion. The existence of a continuous translation section is a separate question.
