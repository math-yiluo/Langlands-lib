# Realizing character coordinates at a finite Galois level

Fix a finite Galois intermediate field $E$ of $\bar F/F$ splitting a torus
$U$. In `ApproximationLevel`, `realize` first inverts the character coordinate
isomorphism over $E\otimes_F\mathbb A_F$ and then applies the map of points
induced by $E\hookrightarrow\bar F$. Injectivity follows from affineness and
injectivity of the tensor inclusion. This realization commutes with torus
maps and intertwines the absolute Galois action with the action through
restriction to $E$. `realize_diag` shows that character coordinates in
principal ideles give a point in the image of $U(\bar F)$, hence the identity
in the quotient by diagonal points.

## Comparison at infinity

The scalar comparison in `project_eq` uses the idempotent
$e=1\otimes(1,0)$, with $1$ in the infinite adeles and $0$ in the finite
adeles. Under $E\otimes_F\mathbb A_F\simeq\mathbb A_E$ its image is
$(1,0)$. Elements $a,b$ with the same infinite component therefore satisfy
$ae=be$. For each infinite place $v$ of $F$ the projection to
$E\otimes_F F_v$ sends $e$ to one, so the projected elements agree.

Apply this observation to every character value. Equality at all embeddings
implies equality of the infinite components by `Arch.infinity_ext`.
Characters separate points over $E\otimes_F F_v$, and the projection
commutes with extension from $E$ to $\bar F$. Hence `realize_infinity`
compares the actual points over $\bar F\otimes_F F_v$ for every $v$.

## Descending the values and the arguments

`values_level` applies `Elliptic.exists_levelMap_eq` to each point in a
finite set and takes the compositum of the resulting fields. Tensor
functoriality transports each representative to every larger splitting level.
For a locally constant two-variable cochain, compactness gives finite image.
Right invariance in both arguments under the fixing subgroup of some finite
Galois extension follows from
`AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂`. `cochain_level`
combines these two levels, chooses lifts of the finite Galois automorphisms,
and uses right invariance to recover the cochain under inflation.
