# Images of maximal tori through eligible central quotients

`TorusImageProof.image` starts with a full Weyl system upstairs and
constructs one downstairs whose torus is exactly its image. This
supplies the pair required in `WeylQuotient.comparison` for the
finite-centre comparison of Arthur, *Unipotent Automorphic
Representations: Global Motivation*, §8, Lemma 8.2.

The quotient restricted to the given torus has Laurent entries by
regularity, so `LaurentImage.torus_range` supplies a chart on the
image. Every element normalizing this image lifts to an element of
the original normalizer by `WeylQuotient.lift_normalizer`. Thus every
normalizer coset downstairs is represented by the image of one of
the finitely many representatives upstairs. The target is connected,
so the image torus lies in its neutral group.
`NormalizerEnumeration.exists_fibre` now gives the required system.

`TorusImageProof.reduce` obtains the starting system from the full
Weyl enumeration hypothesis and removes `WeylQuotient.TorusImage`
from `WeylQuotient.reduce`. The reductivity hypothesis on connected
centralizers and the earlier global hypotheses remain.
