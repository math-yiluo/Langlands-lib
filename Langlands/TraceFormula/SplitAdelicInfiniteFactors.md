# Matched smoothing factors on the infinite adelic groups

## Setting

Let `K` be a number field, `L` a field that is a finite-dimensional
`K`-algebra, `sigma` a `K`-algebra automorphism of `L`, and `n`, `m` natural
numbers. Write `GLₙ` for the general linear group scheme over `K` and
`Wₙ = weilGroup K L GLₙ` for its Weil restriction from `L`. For an infinite
place `w` of `K` put

* `G₀ w = GL_n(K_w)`, and
* `W₀ w = GL_n(K_w ⊗_K L)`, the matrix group over
  `LocalBaseChangeAlgebra K L (Sum.inl w)`,

both with their Borel structures. The infinite adelic groups of `GLₙ` and
`Wₙ` are identified with the products over the infinite places by

* `lowerCoordinates = archimedeanTensorCoordinates K GLₙ (localGLHomeomorph K n (Sum.inl w))_w`,
  a topological group isomorphism onto `∏_w G₀ w`, and
* `upperCoordinates = archimedeanTensorCoordinates K Wₙ (localPointsHomeomorph K L n (Sum.inl w))_w`,
  a topological group isomorphism onto `∏_w W₀ w`.

`SplitAdelicInfiniteFactorsStatement` assumes

* `Wₙ` is connected reductive (`IsConnectedReductive`);
* every infinite place splits with the cyclic order:
  `IsCyclicShiftSplit K L K_w sigma (m + 1)` for all `w`, that is, there is a
  `K_w`-algebra isomorphism `K_w ⊗_K L ≃ K_w^(m+1)` carrying `id ⊗ sigma` to
  the cyclic shift of the coordinates;

and quantifies over a Haar measure `lowerHaar w` on each `G₀ w` and a point
`target w ∈ G₀ w` for each `w`.

## Statement

There are a measure `upperHaar w` on each `W₀ w`, a function `g w` on each
`G₀ w` and a function `f w` on each `W₀ w` with the following properties.
Let

* `mG`, `mW` be the images of the product measures `∏ lowerHaar w`,
  `∏ upperHaar w` under the inverses of `lowerCoordinates`,
  `upperCoordinates`;
* `aG(x) = ∏_w g w (lowerCoordinates x w)` on the infinite adelic group of
  `GLₙ`, and `aW(x) = ∏_w f w (upperCoordinates x w)` on that of `Wₙ`.

Then

1. every `upperHaar w` is a Haar measure, and `mG`, `mW` are Haar measures;
2. every `g w` and every `f w` is continuous with compact support;
3. `aG` and `aW` belong to `InfinitePlotSmoothFunctions`, and are continuous
   with compact support;
4. `aG(x⁻¹) = conj(aG(x))` and `aW(x⁻¹) = conj(aW(x))`;
5. for every adelic point `x` of `Wₙ`, the value of `aW` at the infinite
   component of `adelicAut K (unitGaloisAut K L GLₙ sigma) x` equals its value
   at the infinite component of `x`;
6. for every `k ≥ 0`, with `positiveConvolutionPower μ h k` the convolution
   of `k + 1` copies of `h` for `μ`:
   * `positiveConvolutionPower mG aG k` is the product over `w` of
     `positiveConvolutionPower (lowerHaar w) (g w) k` in the coordinates
     `lowerCoordinates`, and the same holds for `mW`, `aW`, `upperHaar`, `f`
     and `upperCoordinates`;
   * for every `w`, the local powers
     `positiveConvolutionPower (upperHaar w) (f w) k` and
     `positiveConvolutionPower (lowerHaar w) (g w) k` are concordant
     (`AreConcordant`) for `id ⊗ sigma` (`localGalois K L sigma (Sum.inl w)`),
     the degree `m + 1` and the measures `lowerHaar w`, `upperHaar w`;
   * the lower local power takes real nonnegative values and is positive at
     `target w`.

## Proof

`splitAdelicInfiniteFactors` proves the statement. For each infinite place,
`positiveSplitInfiniteKernels` gives a splitting `c_w` carrying `id ⊗ sigma`
to the cyclic shift and a smooth compactly supported kernel `bump_w` on
`G₀ w`. With `coords_w = infiniteSplitMatrixCoordinates K L w n m c_w` the
identification `W₀ w ≃ (G₀ w)^(m+1)`, the witnesses are

* `upperHaar w`, the image of `(lowerHaar w)^(m+1)` under `coords_w⁻¹`;
* `g w = positiveConvolutionPowerKernel (lowerHaar w) bump_w m`, the
  convolution of `m + 1` copies of `bump_w`;
* `f w (x) = ∏_j bump_w(coords_w(x)_j)`.

Items 1, 2 and the local parts of item 6 are the conclusions of
`positiveSplitInfiniteKernels` at each place; `mG` and `mW` are Haar measures
as images of product Haar measures under topological group isomorphisms. The
tensors are continuous as finite products of continuous functions, and have
compact support because a product of compactly supported functions on a
finite product has compact support and the coordinate maps are
homeomorphisms. Plot-smoothness is `archimedeanMatrixTensor_plotSmooth`,
applied to `GLₙ` with one homomorphism per place and to `Wₙ` with the
`m + 1` coordinate homomorphisms per place; the second application uses the
connected reductive hypothesis, the first
`isConnectedReductive_generalLinear`. Item 4 follows factor by factor from
the symmetry of `bump_w` and of its convolution power. For item 5,
`AdelicGroupPoints.atPlace_map` and `localPointsEquiv_twist` identify the
local component of the twisted point with the entrywise image under
`id ⊗ sigma`, under which `f w` is invariant. The global factorization in
item 6 is `finiteProductSmoothingPowers` for the two product decompositions.

## Sources

At an infinite place that splits completely, matching functions are a tensor
on the upper group and the convolution of its factors on the lower group:
Arthur–Clozel (1989), Ch. 1, §5. The positivity, the symmetry and the
factorization of convolution powers are internal requirements of the
fixed-level trace comparison in which the factors are used and are not taken
from that source.
