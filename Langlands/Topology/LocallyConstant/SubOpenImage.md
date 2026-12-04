# Smaller opens of an open subspace

Module `Langlands.Topology.LocallyConstant.SubOpenImage`.

Let `X` be a topological space (an object of `TopCat`), `O` an open of `X`, and `V` an
open of the subspace `O`. The open embedding `O.isOpenEmbedding` of `O` into `X` has the
functor `O.isOpenEmbedding.functor` on opens, which sends `V` to its image in `X`.

- `subOpenImageHomeomorph O V : V ≃ₜ O.isOpenEmbedding.functor.obj V` is the
  homeomorphism onto the image given by Mathlib's `IsEmbedding.homeomorphImage`.
  `subOpenImageHomeomorph_apply_coe` records that it does not move points of `X`.
- `subOpenImage_le O V` states that the image of `V` is contained in `O`.
- `subOpenLocallyConstantEquiv O V R N` is the `R`-linear equivalence
  `LocallyConstant (O.isOpenEmbedding.functor.obj V) N ≃ₗ[R] LocallyConstant V N`
  given by composition with `subOpenImageHomeomorph O V` and its inverse, for a semiring
  `R` and an `R`-module `N`. `subOpenLocallyConstantEquiv_apply` evaluates it.

These are elementary facts of point-set topology. They are used to compare sections of
a sheaf pulled back to `O` with locally constant functions on smaller opens of `O`, for
instance when a sheaf of modules on `X` is shown to be constant on `O`.
