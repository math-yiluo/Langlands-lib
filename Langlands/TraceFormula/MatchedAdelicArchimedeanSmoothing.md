# Matched archimedean smoothing on the two infinite adelic groups

Let `L/K` be an extension of number fields, `σ` a `K`-automorphism of `L`, `m` a
natural number, and `μF a` a Haar measure on `GL_n` of the completion of `K` at each
infinite place `a`.

## Product measure

`infiniteAdelicProductHaar F n μ` is the measure on the infinite adelic group
`InfiniteAdelicGL F n` obtained by pushing the product of the local measures `μ v`
forward along the inverse of the completion coordinates `infiniteAdelicGLCoordinates`.
It is a Haar measure when every `μ v` is (`isHaarMeasure_infiniteAdelicProductHaar`).
For this measure, `convolution_archimedeanTensorTest` says that convolving the tensor
of compactly supported continuous local tests `f v` on the left with the tensor of
their positive convolution powers of index `k` gives the tensor of the powers of index
`k + 1`. Here `infiniteCompactConvolutionPower v n (μ v) (f v) k` is the convolution
of `k + 1` copies of `f v`, so index `0` is `f v` itself.

## The structure

`MatchedAdelicArchimedeanSmoothing K L n σ m μF` consists of:

- Haar measures `μE a` on `GL_n` of the local algebra `K_a ⊗_K L` (`LocalBaseChangeAlgebra`) at each infinite
  place `a` of `K`, and Haar measures `μL w` on `GL_n` of the completion of `L` at each
  infinite place `w`;
- the equality `μE_map`: in the Weil matrix coordinates
  `infiniteWeilMatrixCoordinates K L a n`, the measure `μE a` is the product of the
  measures `μL w` over the places `w` above `a`;
- measures `νF` and `νE` on the two infinite adelic groups, with the equalities
  `νF = infiniteAdelicProductHaar K n μF` and `νE = infiniteAdelicProductHaar L n μL`
  and the resulting Haar property;
- for every exponent `k`, compactly supported continuous local tests `lower k a` and
  `upper k w`, smooth in the sense of `IsSmoothInfiniteLocalTest`;
- the convolution identities: for `νF`, the tensor of `lower 0` convolved with the
  tensor of `lower k` is the tensor of `lower (k + 1)`, and likewise for `νE` and
  `upper`;
- the matching: at each infinite place `a` of `K` and each `k`, the product over the
  places `w` above `a` of `upper k w`, read in the Weil matrix coordinates, and
  `lower k a` are concordant (`AreConcordant`) for the local Galois action of `σ`, the
  exponent `m + 1`, and the measures `μF a` and `μE a`.

The measure equalities are part of the structure, so the measures for which matching
holds are the same local measures whose products are used in the two adelic
convolution identities.

## The statement

`MatchedAdelicArchimedeanSmoothingStatement K L n σ m μF` assumes that `L/K` is
unramified at the infinite places and that `IsCyclicAlgebra σ (m + 1)` holds: `L` has
degree `m + 1` over `K`, the automorphism `σ` has order `m + 1`, and the elements fixed
by `σ` are those of `K`. For every family `f` of smooth compactly
supported seed tests at the infinite places of `K` it asserts a structure `T` as above
with four further properties tying it to the seeds:

1. `T.lower 0 a = infiniteCompactConvolutionPower a n (μF a) (f a) m`, the convolution
   of `m + 1` copies of the seed at `a`;
2. `T.upper 0 w = infiniteUpperTest K L a n (f a) q` for every place `w = q.1` above
   `a`, the seed at `a` pulled back along the identification of the completion of `L`
   at `w` with the completion of `K` at `a`, which exists because `w` is unramified;
3. `T.lower k a` is the positive convolution power of index `k` of `T.lower 0 a` for
   the measure `μF a`;
4. `T.upper k w` is the positive convolution power of index `k` of `T.upper 0 w` for
   the measure `T.μL w`.

So a different seed family gives a different family of tests, and the tests at every
exponent are determined by the seeds and the local measures.

## Proof

`matchedAdelicArchimedeanSmoothing` applies `splitArchimedeanSmoothingTests` at every
infinite place `a` of `K` to the seed `f a`. That gives `μE a`, Haar measures on the
completions of `L` above `a` whose product is `μE a` in the Weil matrix coordinates,
smoothness of the convolution powers on both sides, and their concordance at every
exponent. Each infinite place `w` of `L` lies above exactly one infinite place of `K`,
its restriction; this regroups the measures and the pulled-back seeds into families
indexed by the infinite places of `L` (`fromAbove`, with `fromAbove_apply` identifying
the regrouped family at a place above `a` with the original one). The adelic measures
are taken to be the two product measures, so their equalities hold by definition, and
the convolution identities are `convolution_archimedeanTensorTest`, which rests on
`finiteProductSmoothingPowers` and the recursion for positive convolution powers. The
four seed properties hold by construction, using that the power of index `0` is the
function itself.

`MatchedAdelicArchimedeanConvolutionFamily` records the convolution recurrences and matching with a choice of adelic measures. `matchedAdelicArchimedeanConvolutionFamily` proves existence with this data. `MatchedAdelicArchimedeanSmoothing` also records how the measures factor, and its existence theorem specifies the initial tests and their convolution powers.
