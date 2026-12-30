# A common finite image space in the compact picture

Fix a Levi inclusion and one unrestricted discrete label at radius $t$. The
`CommonPicture` data identify the Hilbert spaces of the relative twists
isometrically with the space at one base twist. Each section transfers to a
section with the same values on the compact subgroup. For a norm-one Hecke
test $g$, `commonRange` is the span of the images of its operators at **all**
twists after these identifications.

`finite_commonRange` assumes a `CompactModel` and finite inducing profiles.
The left translates of $g$ on the compact subgroup admit a fixed finite
sampling formula by `SectionRank`. The profile bound for $g$ puts every
sample of an output section into a single finite-dimensional space $V$ of
inducing vectors. Translating the output and evaluating at the identity
gives the same sampling formula for its compact restriction. Thus all the
transferred sections have restrictions in the image of one linear map from
$V^n$, where $n$ is the number of samples. Restriction at the base twist is
injective on sections, so the inverse image of this interpolation space is
finite-dimensional. Its image in the Hilbert space contains `commonRange`.

This is a derived estimate for handling the test operators in the trace
integrals of Arthur, *A stable trace formula I. General expansions*, §3,
pp. 47–49, (3.14)–(3.15). The identifications and compact model are hypotheses.
