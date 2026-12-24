# Tensor factors of an intrinsic semistandard Weyl comparison

`RGroup.intrinsicTensor` is the normalized product-induction tensor
equivalence for a semistandard parabolic and an actual smooth inducing
object. Its two factors are the normalized induction of that object and
the normalized induction of its smooth contragredient. Compactness of
the quotient follows from the given compact factorization.

`RGroup.WeylIntrinsicTensorStatement` concerns two semistandard indices
with cocharacter presentations, equal compact subgroups and a compact
Weyl lift between their Levis. Fix an irreducible admissible inducing
representation, a Levi model, normalization data and a comparison family
satisfying `WeylSections.IsActualFamily`. For every actual representative
of the unitary orbit, the comparison on its coefficient fiber is given
in these tensor coordinates by a pair of linear maps. The target uses
the inducing representative pulled back by the specified Weyl lift.

This is the intrinsic counterpart of `RGroup.WeylTranslatedTensorStatement`.
The cocharacter comparison at the trivial twist of the representative is
read in the two intrinsic fibers by `WeylComparison.comparisonAtOne`.
The statement concerns individual representatives and imposes no choice
of factors varying with the unitary parameter.
