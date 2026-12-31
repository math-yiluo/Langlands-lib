# Uniform finite-dimensional images in the upper compact picture

For the split diagonal torus in $\mathrm{SL}_2$ over a number field, fix
`C : TestCompacts` with maximal compact `C.K`, a discrete class in the image
of the torus main term and a Haar measure on the ambient norm-one group.
For each `f : C.normOne`, `fixedSectionsOp_block` produces one finite-dimensional
subspace of the compact picture at parameter zero. It contains the images of
both `fixedSectionsOp` and its adjoint at every real parameter.

The underlying bound `InducingKernel.finite_images` works in the whole
$L^2(K,dk)$ of an Iwasawa chart, for fixed finite $dk$ and a fixed left-finite
test. Pull the finite space of functions supplied by `LeftFinite` back to
continuous functions by the injective forgetful map. This finite-dimensional
space is closed. Every kernel column belongs to it by `column_mem`, so the
continuous output profile belongs to it by `profile_mem`. Its image in
$L^2$ therefore works simultaneously for all continuous inducing weights and
all choices of Levi and unipotent measures finite on compact sets.

Lift the norm-one test to an ordinary test. `leftFinite_ordinary` and
`fixedSectionsOp_val` give the bound in the ambient $L^2$ uniformly even in
the class and the ambient Haar measure. `sectionBlock` pulls a subspace back
along the inclusion of the zero-parameter picture. Its injection into the
original subspace preserves finite dimensionality. For the adjoint, Haar
unimodularity gives inversion invariance, so `action_adjoint` and the
commutation of isometric conjugation with adjoints identify the operator
with the action of the adjoint test. Take the sum of the two subspaces.

This is an internal finite-dimensional reduction for pairing the induced
action with the outside factors of Arthur, *A stable trace formula I*, §3,
(3.7)–(3.10) and Lemma 3.2, pp. 42–45. The bound concerns images. It imposes
no estimates on the dependence of the matrix entries on the real parameter.
