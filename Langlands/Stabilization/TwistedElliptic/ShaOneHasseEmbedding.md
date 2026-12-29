# From adelically trivial classes to the torsor Hasse kernel

`ShaOneHasseEmbeddingStatement` asserts the existence of an embedding
\[
  \operatorname{ShaOne}(G) \hookrightarrow \operatorname{NumberFieldHasseKernel}(F,G)
\]
for every number field `F : Type u` and every group scheme `G` over
`Spec F` with affine underlying scheme and locally finite type structure
morphism. For each class `c`, its image
has a scheme cocycle representative `ξ` on the algebraic closure cover,
trivial on the pullback at every place. Evaluating `ξ` at the Galois
automorphisms gives exactly the values of some locally constant cocycle
`z` representing `c`.

This is an internal comparison of `ShaOne` in `ConnectedTamagawa` with
the quotient of locally trivial cocycles in `NumberFieldHasseKernel`.
It extends the direction used by `ShaOne.toHasse` in `ShaLocal` to arbitrary
universes, using the finite type hypothesis to descend an adelic point to
a finite Galois level as in `Elliptic.exists_levelMap_eq`. The geometric
adelic coboundary then specializes at every completion,
and scheme cohomology relations imply Galois cohomology relations by
`TwistedConjugacy.schemeClasses`. It gives a bound on the number of
adelically trivial classes without asserting surjectivity or finiteness
of the torsor kernel.
