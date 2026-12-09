# Cyclic induction matching for grouped adelic tensors

`cyclicInductionGroupedTensorMatching` gives matching at the level consisting of every infinite place and a finite set of finite base places. The lower test is an adelic tensor. The upper test uses an archimedean product indexed by the base places, with each factor defined on the corresponding full scalar extension. Its finite part is presented as a linear combination of tensors over the upper places. The hypotheses identify the regrouped finite sum with a product of tests on the scalar extensions, give local weighted matching at the retained places, and put the two tests at one retained finite place in the regular semisimple locus after restriction of scalars.

The upper factorization is also available on its own as `weilGroupedTensorFactorization`. It requires the two product identities and equality with the specified factors at retained places.

The infinite coordinate square comes from `cyclicWeilAdelicMap_infiniteProjection` and `infiniteWeilMatrixCoordinates_infiniteLocalGL`. The proof uses `weilFiniteGlobalizationTensor_apply` to regroup each summand. All summands have the same integral-tail indicator. On that tail the supplied finite product identity applies, and off the tail each term vanishes. The two product identities give the adelic factorizations by `isAdelicFactorization_of_products`. The local matching and support hypotheses then give `CyclicInductionMatchingAtLevel`.

This is the tensor assembly for the local-to-global orbital-integral comparison in Henniart–Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)*, §7.3. The grouped coordinates and the finite linear combination are the form used to express the adelic tests in the Library.
