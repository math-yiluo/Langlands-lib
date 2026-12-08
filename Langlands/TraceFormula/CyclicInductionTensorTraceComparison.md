# The cyclic induction trace identity for adelic tensor tests

Let `L/K` be an extension of number fields in one universe, `l` a natural number, `b` a
`K`-basis of `L` indexed by `Fin l`, and `m` a natural number. Let `H = GL_m` over `L` and
`G = GL_{ml}` over `K`. The local data are those of `CyclicInductionUniformTraceComparison`:
the embeddings `ι_i : GL_m(K_i ⊗_K L) → GL_{ml}(K_i)` given by the basis `1 ⊗ b_j`, the
restrictions `ω_i` of a homomorphism `ω : G(𝔸_K) → S¹`, local Haar measures `μG i`, `μH i`,
transfer factors `Δ_i`, and the identification `Φ_H : Res_{L/K} GL_m (𝔸_K) → H(𝔸_L)`.
`M` is a bounded operator on `L²` of the automorphic quotient of `G` and `c` a real number.

`CyclicInductionLevelTests … S C` (from `CyclicInductionUniformTraceComparison`) says that a
conclusion `C f φ` holds for all convolutions `f = f₁ * f₂`, `φ = φ₁ * φ₂` of
Hilbert–Schmidt functions with cuspidal right factor that are factorized at the level `S` by
local functions matched at the places of `S`, together with the support conditions listed
there. `CyclicInductionTraceIdentity … M c f φ` is the identity
`tr R_H(f) = l · c · tr (R_G(φ) ∘ M)` with integrability and trace class. The theorem
`cyclicInductionUniformTraceComparison` gives a `c > 0` for which the level tests with this
conclusion hold at every level containing a starting level. This module specializes such a
statement at one level to tests that are tensors of local tests.

## Statement

`CyclicInductionTensorTraceComparisonStatement` fixes a finite set `s` of finite places of
`K`, with level `S = ∞ ∪ s` (`numberFieldLevelPlaces K s`), and `SU`, the finite places of
`L` above `s` (`numberFieldExceptionalPreimage s`). The tests are:

- `bK a`, a continuous compactly supported function on `GL_{ml}(K_a)` for each infinite
  place `a` of `K`, and `fK v`, a Schwartz–Bruhat function on `GL_{ml}(K_v)` for `v ∈ s`;
- `bL w`, a continuous compactly supported function on `GL_m(L_w)` for each infinite place
  `w` of `L`;
- a finite index type `Idx`, coefficients `cU k ∈ ℂ` and, for each `k`, Schwartz–Bruhat
  functions `fL k w` on `GL_m(L_w)` for `w ∈ SU`;
- for `v ∈ s`, a Schwartz–Bruhat function `FU v` on `GL_m(K_v ⊗_K L)`.

Let `φ` be the tensor test (`test`) on `GL_{ml}(𝔸_K)` with archimedean factor
`⊗_a bK a` (`archimedeanTensorTest`) and finite factors `fK`, and let `f_k` be the tensor
test on `GL_m(𝔸_L)` with archimedean factor `⊗_w bL w` and finite factors `fL k`; both are
read on the group-scheme points through `GeneralLinearGroupPoints.adelicHomeomorph`.
Suppose that:

1. the level tests at `S` hold with the conclusion `CyclicInductionTraceIdentity … M c`;
2. `0 < m` and `0 < l`;
3. for Haar measures `νK`, `νL` on the archimedean groups, `⊗_a bK a = aK * aK'` and
   `⊗_w bL w = aL * aL'` for smooth compactly supported kernels
   (`ArchimedeanGL.SmoothCompactKernel`);
4. at each infinite place `a` of `K`, `bK a` matches, for `ι_a`, `ω_a`, `Δ_a`, `μG a`,
   `μH a` (`AreWeightedTransferMatching`), the function `x ↦ ∏_{w | a} bL w (x_w)` on
   `GL_m(K_a ⊗_K L)`, with `x_w` the coordinates `infiniteWeilMatrixCoordinates`;
5. for all families `x_v ∈ GL_m(K_v ⊗_K L)`, `v ∈ s`,
   `∑_k cU k · ∏_{v ∈ s} F_{k,v}(x_v) = ∏_{v ∈ s} FU v (x_v)`, where `F_{k,v}` is the product
   over the places of `L` above `v` of the tests `fL k` (`finiteWeilLocalTensorTest`);
6. at each `v ∈ s`, `fK v` matches `FU v`;
7. at one `v₀ ∈ s`, `fK v₀` is supported on regular semisimple elements and `FU v₀` on
   elements whose image under `ι_{v₀}` is regular semisimple;
8. `fK v` has vanishing constant terms (`HasVanishingConstantTerms`) at one `v ∈ s`, and
   every `fL k w` has vanishing constant terms at one common `w ∈ SU`;
9. `fK v` is supported on regular elliptic elements at one `v ∈ s`, and every `fL k w` at
   one common `w ∈ SU`.

Then the right action `R_H(f_k)` on the full `L²` space is trace class with image in the
cuspidal subspace (`fullAEL2CuspidalSubmodule`) for every `k`, the same holds for `R_G(φ)`,
and `CyclicInductionTraceIdentity … M c (∑_k cU k · f_k) φ` holds:
`tr R_H(∑_k cU k f_k) = l · c · tr (R_G(φ) ∘ M)`.

The upper test is a linear combination because the local test on `GL_m(K_v ⊗_K L)` matched
with `fK v` need not be a single product over the places of `L` above `v`; condition 5 asks
only that the combination is a product over the places of `K`. The archimedean upper tests
are a single tensor.

## Proof

`cyclicInductionTensorTraceComparison` proves the statement.

**Trace class and cuspidal image.** For one tensor test on `GL_n(𝔸_F)` with `0 < n`, an
archimedean factor that is a convolution of two smooth kernels, and a finite factor with
vanishing constant terms at one place, the private lemma `tensorTest_traceClass` writes the
test as a convolution `g₁ * g₂` of two smooth tensors (`exists_globalizationTensorConvolution`).
Both are Hilbert–Schmidt on the cuspidal spectrum
(`generalLinearTensorCuspidalHilbertSchmidt_of_pos`), and the radical integrals of `g₂`
vanish (`globalizationTensorRadicalVanishing`). `groupSchemeFullL2TraceClass` gives the
trace class property. The integrated action of `g₁ * g₂` is the composition of the two
integrated actions (`integratedActionConvolution`), and the action of `g₂` maps into the
cuspidal subspace (`groupSchemeCuspidalImage`), which the action of `g₁` preserves; this is
the private lemma `convolution_cuspidalRange`. The lemma applies to each `f_k` and to `φ`.

**Local functions.** On the lower side the local functions are
`baseMatrixTensorFactors K (m*l) s bK fK`: `bK a` at infinite places and `fK v` at `v ∈ s`.
On the upper side they are built with `tensorLocalFactors` on the Weil restriction: the
grouped archimedean products `weilInfiniteTensorLocal`, `FU v` at `v ∈ s`, and the
characteristic functions of `localIntegralFamily` outside `s`, all read on
`GL_m(K_i ⊗_K L)` through `localPointsEquiv`. Continuity and compact support at the places of
`S` come from `baseChangeLocalTensorTest` and from `FU v` being Schwartz–Bruhat. Matching at
the infinite places is condition 4, through `baseMatrixTensorFactors_infinite` and
`weilMatrixTensorFactors_infinite`. At `v ∈ s` it is condition 6.

**Convolutions.** The lower convolution is `exists_globalizationTensorConvolution`. On the
upper side the finite test `∑_k cU k · (⊗_{w ∈ SU} fL k w)` is a compactly supported locally
constant function on the finite adelic group (private `finiteTestSum`). The private lemma
`exists_tensorConvolution`, from `adelicTensorConvolutionNormalization`, writes its tensor
with `⊗_w bL w` as a convolution `f₁ * f₂`, where `f₂` is the tensor of `aL'` with this
finite test. Since each `f_k` is the product of its archimedean and finite values
(`test_eq_mul`), the convolution is `∑_k cU k · f_k`.

**Cuspidal right factors.** For the lower side this is `globalizationTensorRadicalVanishing`.
On the upper side, every two-sided translate of `f₂`, restricted to `GL_m(L_w)` at the common
cusp-form place `w`, is `∑_k cU k` times translates of the tensors of `fL k`. These have
vanishing constant terms by `hasVanishingConstantTerms_globalizationTensor`, and so does
their sum (`hasVanishingConstantTerms_sum`). `generalLinearCuspFormLocalVanishing` and
`generalLinearRadicalIntegralVanishing` then give the vanishing of the radical integrals.

**Elliptic supports.** The topological support of `∑_k cU k · f_k` lies in the union of the
supports of the `f_k` (private `tsupport_finsetSum_subset`). On the support of a tensor test
the component at a finite place of its level lies in the support of the local factor
(`adelicFactorizationLocalControl`), so it is regular elliptic (private
`tensorTest_regularElliptic`).

**Factorizations.** The lower factorization is `baseTensor_isAdelicFactorization`. Each
`f_k ∘ Φ_H` factorizes at `S` by `weilTensorLocalFactors`
(`weilTensor_isAdelicFactorization`), with the same integral subgroups outside `S`. The
private lemma `isAdelicFactorization_finsetSum` says that the linear combination factorizes
by the upper local functions above once, at every point, `∑_k cU k` times the products of the
local factors of `f_k` equals the product of the upper local functions. The archimedean
factors do not depend on `k`. At `v ∈ s` the factor of `f_k` is `finiteWeilLocalTensorTest`
(`weilMatrixTensorFactors_finite`), so condition 5 gives the equality.

**Nonregular orbits.** Since the upper local function at `v₀` is `FU v₀`, it is supported on
elements with regular semisimple image, and `inductionAverage_zero_on_nonregular_orbit`
gives the vanishing of the averaged upper test on the conjugates of rational elements with
nonregular image.

Applying condition 1 to these data gives the identity for `f₁ * f₂` and `φ₁ * φ₂`, which
are `∑_k cU k · f_k` and `φ`.

The finite test sum and its evaluation identities also apply to an arbitrary fixed smooth
archimedean kernel. The support of the sum is contained in the union of the supports of
its summands.

## Source

The trace identity is the comparison of Henniart–Herb (1995), 7.7, in the form of
`CyclicInductionUniformTraceComparison`. Its specialization to tensor tests, with a linear
combination of tensors on the upper side, is internal to the Library: it is the routine
passage from factorizable tests to the hypotheses of the level tests.
