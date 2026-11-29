# Positive smooth matching kernels at split infinite places

## Setting

Let `K` be a number field, `L` a field that is a finite-dimensional
`K`-algebra, `w` an infinite place of `K`, `sigma` a `K`-algebra
automorphism of `L`, and `n`, `m` natural numbers. Write `A = K_w` for the
completion, `B = A ⊗_K L` for the local base change algebra
`LocalBaseChangeAlgebra K L (Sum.inl w)`, and `G₀ = GL_n(K_w)`, a locally
compact second countable group with its Borel structure.

The statement `PositiveSplitInfiniteKernelsStatement` assumes

* `IsCyclicShiftSplit K L A sigma (m + 1)`: there is an `A`-algebra
  isomorphism `B ≃ A^(m+1)` that carries `id ⊗ sigma` to the cyclic shift
  `(x_j) ↦ (x_{j+1})`, indices modulo `m + 1`;

and quantifies over a Haar measure `lowerHaar` on `G₀` and a point
`target ∈ G₀`.

## Statement

There are an `A`-algebra isomorphism `c : B ≃ A^(m+1)` carrying
`id ⊗ sigma` (`localGalois K L sigma (Sum.inl w)`) to the cyclic shift, and a
smooth compactly supported function `bump` on `G₀` (an element of
`smoothCompactKernels`), with the following properties. Let
`coords = infiniteSplitMatrixCoordinates K L w n m c` be the induced
identification `GL_n(B) ≃ G₀^(m+1)`, and put

* `upperHaar`, the image under `coords⁻¹` of the product measure
  `lowerHaar^(m+1)`;
* `upperTest(g) = ∏_j bump(coords(g)_j)` on `GL_n(B)`;
* `lowerTest = positiveConvolutionPowerKernel lowerHaar bump m`, the
  convolution of `m + 1` copies of `bump` for `lowerHaar`.

Then

1. `upperHaar` is a Haar measure, and `upperTest` is continuous with
   compact support;
2. `bump(g⁻¹) = conj(bump(g))` and `lowerTest(g⁻¹) = conj(lowerTest(g))`
   for all `g ∈ G₀`;
3. `upperTest` is invariant under the entrywise action of `id ⊗ sigma` on
   `GL_n(B)`;
4. for every `k ≥ 0`, with `positiveConvolutionPower μ f k` the convolution
   of `k + 1` copies of `f` for `μ`:
   * the powers `positiveConvolutionPower upperHaar upperTest k` and
     `positiveConvolutionPower lowerHaar lowerTest k` are concordant
     (`AreConcordant`) for `id ⊗ sigma`, the degree `m + 1` and the
     measures `lowerHaar`, `upperHaar`;
   * `positiveConvolutionPower lowerHaar lowerTest k` takes real
     nonnegative values, and is positive at `target`.

The module also proves `archimedeanMatrixTensor_plotSmooth`: for a
connected reductive affine group scheme `G` over `K`, continuous group
homomorphisms from the infinite adelic group of `G` to the groups
`GL_n(K_w)` (finitely many for each infinite place `w`), and a smooth
compactly supported kernel for each of them, the product of the pulled-back
kernels belongs to `InfinitePlotSmoothFunctions K G`.

## Proof

`positiveSplitInfiniteKernels` proves the statement. The isomorphism `c` is
the one given by the splitting hypothesis. `positiveSymmetricSmoothKernel`
applied to the compact set `{target}` gives a smooth compactly supported
`bump` with real nonnegative values, `bump(g⁻¹) = bump(g)`, and positive at
the identity and at `target`; hence `bump` is fixed by
`adjointGardingKernel`, and so is `lowerTest` by
`adjoint_positiveConvolutionPowerKernel`, which is item 2. Item 3 holds
because the entrywise action of `id ⊗ sigma` permutes the coordinates
cyclically and `upperTest` is a product over all coordinates.
`infiniteSplitSmoothingPowers` gives item 1 and the concordance of all
powers. `nonnegativeSmoothingPowers` states that the convolution powers of
a continuous compactly supported function with real nonnegative values are
real and nonnegative, and are positive at every point where the function
is positive provided it is positive at the identity. Applied to `bump` it
shows that `lowerTest` is real, nonnegative, and positive at the identity
and at `target`; applied to `lowerTest` it gives the last item.

`archimedeanMatrixTensor_plotSmooth` uses
`finiteDimensionalUnitHomSmooth`: a continuous homomorphism from the
infinite adelic Lie group to the units of a finite-dimensional algebra is
smooth. The product of the compositions is then smooth, and
`reductive_isPlotSmooth_iff_contMDiff` identifies smoothness with
plot-smoothness.

## Sources

At an infinite place that splits completely, matching functions are
obtained from a tensor on the upper group and the convolution of its
factors on the lower group: Arthur–Clozel (1989), Ch. 1, §5. The positivity
and symmetry of the chosen kernels are internal requirements of the trace
comparison in which they are used and are not taken from that source.
