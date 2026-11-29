# Split adelic cutoffs in the actual local groups

## Setting

Let `L/K` be a finite extension of number fields, `v` a finite place of
`K`, and `m`, `n` natural numbers. Write `G = GL_n` over `K`
(`cyclicBaseGroup K n`), `W = Res_{L/K} GL_n` (`cyclicWeilGroup K L n`),
`HG`, `HW` for their adelic norm-one subgroups and `RG`, `RW` for the
rational points in them, `A = K_v`, `B = A ⊗_K L`
(`LocalBaseChangeAlgebra K L (Sum.inr v)`) and `C = A^(m+1)`.

`RationalSplitAdelicCutoffStatement K L m n v` has the form
`GeneralLinearWeilAdelicTwistStatement → …`. The hypothesis is the
comparison of the adelic points of `W` with `GL_n(𝔸_L)`; the Library proves
it as `generalLinearWeilAdelicTwist`. After it the statement quantifies
over:

* a `K`-algebra automorphism `σ` of `L` with `IsCyclicAlgebra σ (m + 1)`;
* an `A`-algebra isomorphism `c : B ≃ C` carrying `id ⊗ σ`
  (`localGalois K L σ (Sum.inr v)`) to the forward cyclic shift
  `splitCyclicShift A (m + 1)`, `(x_i) ↦ (x_{i+1})` with indices modulo
  `m + 1`; it induces `e : GL_n(B) ≃ GL_n(C)` and, with
  `κ = splitGLCoordinates`, coordinates in `GL_n(A)^(m+1)`;
* a finite place `w` of `L` and compact sets `CG ⊆ HG`, `CW ⊆ HW` such that
  every element of `CG` is regular elliptic at `v`, and for every `x ∈ CW`
  the norm `N(x) = ∏_{j=0}^{m} σ^j(x)`, read in `GL_n(𝔸_L)` through
  `cyclicWeilAdelicMap`, is regular elliptic at `w`;
* `δ ∈ GL_n(L)` and `γ ∈ GL_n(K)`, norm associated for `σ` and `m + 1`, with
  `γ` regular semisimple; `D ∈ RW` and `Q ∈ RG` are their rational
  norm-one points, `δ_v` and `γ_v` their images in `GL_n(B)` and
  `GL_n(A)`, and `tuple = κ(e(δ_v))`, with ordered product `P`;
* an element `a ∈ GL_n(A)` with `a γ_v a⁻¹ = P`, an open set `upper`
  containing `tuple`, and an open set `lower` containing `P` and consisting
  of regular elliptic elements;
* Haar measures `ρF` on `GL_n(A)` and `ρE` on `GL_n(C)` with
  `IsSplitProductHaar ρF ρE`; `ρB = finiteSplitHaar K L v m n c ρE` is the
  transport of `ρE` to `GL_n(B)`.

## Statement

There are Schwartz–Bruhat functions `φ` on `GL_n(B)` and `f` on `GL_n(A)`
such that, with `shift(g) = f(a g a⁻¹)` (`conjugateOrdinaryTest a f`):

1. `ρB` is a Haar measure, and `φ` and `shift` are concordant for
   `id ⊗ σ`, the degree `m + 1` and the measures `ρF`, `ρB`;
2. `φ(δ_v) = 1`, and the support of `φ` lies in the preimage of `upper`
   under the split coordinates;
3. the support of `f` lies in `lower`, and the support of `shift` consists
   of regular elliptic elements;
4. `shift ≥ 0` everywhere and `shift(γ_v) > 0`;
5. (ordinary isolation) for every function `fOne` on `HG` supported in `CG`
   such that `fOne(x) ≠ 0` implies `f(x_v) ≠ 0`: if `q ∈ RG` and
   `fOne(x⁻¹ q x) ≠ 0` for some `x ∈ HG`, then `q` is conjugate to `Q` by an
   element of `RG`;
6. (twisted isolation) for every function `φOne` on `HW` supported in `CW`
   such that `φOne(x) ≠ 0` implies `φ(x_v) ≠ 0`: if `r ∈ RW` and
   `φOne(x⁻¹ r θ(x)) ≠ 0` for some `x ∈ HW`, where `θ` is the automorphism
   of `HW` induced by `σ`, then `r` is `θ`-twisted conjugate to `D` by an
   element of `RW`.

Item 5 is stated for `f`, before conjugation by `a`, and for functions
supported in the given compact set `CG`; concordance and positivity at
`γ_v` are stated for `shift`. The statement asserts no isolation for a
function on `HG` supported in `CG` whose values are controlled by `shift`
instead of `f`: the hypothesis `fOne(x) ≠ 0 ⟹ f(x_v) ≠ 0` cannot be replaced
by `fOne(x) ≠ 0 ⟹ shift(x_v) ≠ 0`.

If `b` is an adelic point with component `a` at `v` and `F` is an adelic
test with factor `f` at `v`, then `x ↦ F(b x b⁻¹)` has factor `shift` at
`v`, and its support is `b⁻¹ (supp F) b`. Item 5 gives information about
this conjugated test only through `F`: one needs the support condition for
`F` itself, that is `supp F ⊆ CG` (equivalently the conjugated test is
supported in `b⁻¹ CG b`, not in `CG`), and in addition a comparison of the
orbital values of the two tests, which this module does not contain. If the
conjugated test is the one known to be supported in a compact set `C`, the
statement has to be applied with a compact bound containing `b C b⁻¹`,
all of whose elements are regular elliptic at `v`.

## Proof

`rationalSplitAdelicCutoff` proves the statement. `adelicOrbitIsolation`,
applied to the same data, gives Schwartz–Bruhat functions `ψ_0, …, ψ_m` on
`GL_n(A)` whose split tensor and convolution product
`f = convolutionProduct ρF ψ` are concordant for the cyclic shift on `C`,
with the tensor equal to one at `e(δ_v)` and supported over `upper`, `f`
supported in `lower`, nonnegative and positive at `P`, and with the two
isolation properties. Put `φ = finiteSplitTensor K L v m n c ψ`, the
pullback of the split tensor along `e`.

`splitFiniteConcordance` shows that `ρB` is a Haar measure and transports
concordance from `(C, cyclic shift, ρE)` to `(B, id ⊗ σ, ρB)`.
`concordanceConjugateTest` shows that replacing the ordinary function by
its conjugate `shift` preserves concordance. The support of `shift` is the
conjugate of a subset of `lower` (`conjugateOrdinaryTest_tsupport_subset`),
and regular ellipticity is invariant under conjugation
(`isRegularElliptic_mul_conj_inv_iff`). Finally
`shift(γ_v) = f(a γ_v a⁻¹) = f(P) > 0`.

## Sources

Test functions with small support near a prescribed elliptic element at an
auxiliary place, which reduce the geometric side of the trace formula to
one orbit, are used in Arthur–Clozel (1989), Ch. 1, §4, and
Henniart–Lemaire (2011), I.6.7–I.6.8. At a split place the norm is the
ordered product of the coordinates up to conjugation (Arthur–Clozel, Ch. 1,
§5), which is the reason for the conjugating element `a`.
