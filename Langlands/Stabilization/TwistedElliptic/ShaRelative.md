# Relative kernels and rational multiplicity

Let \(f:G\to H\) be a homomorphism of smooth affine groups over a
number field \(F\) in `Type`, with \(G\) connected.
`ShaOne.relativeHasseEquiv` identifies the classes in `ShaOne G`
mapping to the neutral element of \(H^1(F,H)\) with the fibre of
`NumberFieldHasseKernel.map f` over the trivial torsor. In particular
`ShaOne.card_relative` gives equality of `Nat.card` for these two
descriptions of the relative kernel used in rational multiplicities.

The construction is a restriction of the comparison in `ShaTorsor`.
`ShaOne.map` first applies `GaloisH1.map` to a locally constant
class. Applying \(f\) to a geometric adelic coboundary gives the
coboundary for the image, since postcomposition with \(f\) commutes
with both the diagonal and the Galois action.

`ShaOne.toHasse_neutral` compares the constant cocycle with the values
of the trivial scheme coboundary. For `ShaOne.toHasse_map`, represent
the torsor by a scheme cocycle and the locally constant class by a
Galois cocycle. `ShaOne.galoisClass_toHasse` supplies a change of
cochain between their Galois values. Its image under \(f\) identifies
the two image classes by injectivity in `numberFieldHasseKernelGalois`.
Thus the forward embedding preserves the distinguished point and
commutes with the map of kernels. Its injectivity for \(H\) suffices to
detect the neutral fibre, so connectedness is needed only for
surjectivity on the source.
