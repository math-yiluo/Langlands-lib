# Positive archimedean tests and positive integrated operators

Module `Langlands.TraceFormula.LowerArchimedeanPositivityOperators` collects the
analytic facts behind the archimedean positivity used on the ordinary side of
the cyclic base change comparison
(`CyclicScalarLowerArchimedeanPositivity`): a test of the form
`(b^♯ ⋆ b)^{⋆ m}`, with `b^♯(x) = conj (b x⁻¹)`, acts in every unitary
representation as a power of `T† T`, so its `operatorTrace` is a nonnegative
real number, nonzero when `T` is a nonzero trace-class operator.

Throughout, `H` is a complex Hilbert space, `operatorTrace` is the Library's
totalized trace (the `tsum` of the diagonal coefficients over a fixed Hilbert
basis, which is `0` when that family is not summable; for a trace-class
operator it agrees with the usual operator trace) and
`integratedIsometricAction μ π hn hm f hf` is the operator `∫ f(g) π(g) dμ(g)`
of an isometric representation `π`.

## Operators on a Hilbert space

For a bounded operator `T : H →L[ℂ] H` and `k : ℕ`:

* `exists_star_mul_self_pow_eq`: `(T† T)^(k+1) = W† W` for some bounded `W`
  (`W = (T† T)^j` if `k + 1 = 2j`, and `W = T (T† T)^j` if `k + 1 = 2j + 1`).
* `inner_star_mul_self_apply`: `⟪x, (W† W) x⟫ = ‖W x‖²`.
* `eq_zero_of_star_mul_self_eq_zero`: `W† W = 0` implies `W = 0`.
* `star_mul_self_pow_ne_zero`: if `T ≠ 0`, then `(T† T)^(k+1) ≠ 0`
  (strong induction on `k` with the two cases above).
* `operatorTrace_star_mul_self_pow_nonneg`: there is a real `x ≥ 0` with
  `operatorTrace ((T† T)^(k+1)) = x`. No trace-class hypothesis is needed
  because the statement concerns the totalized sum: `operatorTrace` is the
  `tsum` over the fixed basis `(e_i)` of `‖W e_i‖²`, which is `0` if this
  family is not summable (for example for `T` the identity of an
  infinite-dimensional space, whose usual positive trace is infinite), and
  `Complex.ofReal_tsum` identifies the complex sum with the real one. The
  number `x` is the usual finite trace of the traced power `(T† T)^(k+1)`
  whenever this power is trace class (`operatorTraceBasis`). Trace class of
  `T` suffices for that but is not necessary: for `T e_j = j⁻¹ e_j` on `ℓ²`,
  `T` is not trace class while every power `(T† T)^(k+1)` is. In the
  application the powers are trace class, since they are the operators of
  smooth tests on cuspidal summands.
* `operatorTrace_star_mul_self_pow_ne_zero`: if `T` is trace class and
  `T ≠ 0`, then `operatorTrace ((T† T)^(k+1)) ≠ 0`. Here `(T† T)^(k+1)` is
  trace class (`isTraceClass_postcomp`), so `operatorTraceBasis` computes its
  trace in the fixed basis as the summable sum of `‖W e_i‖²`; if it vanished,
  `W` would vanish on the basis, hence on its dense span, hence `W = 0`,
  contradicting `W† W = (T† T)^(k+1) ≠ 0`.

## The adjoint of an integrated operator

`integratedIsometricAction_conjInv`: for a group `G` with an
inversion-invariant measure `μ` (`μ.IsInvInvariant`), an isometric
representation `π` and integrable `f` such that `g ↦ conj (f g⁻¹)` is
integrable, the integrated operator of `g ↦ conj (f g⁻¹)` is the adjoint of
the integrated operator of `f`. The proof moves the inner product inside the
integrals (`integral_inner`, `integral_conj`), substitutes `g ↦ g⁻¹`
(`integral_inv_eq_self`) and uses `⟪π(g⁻¹) x, y⟫ = ⟪x, π(g) y⟫`
(`inner_map_inv_eq`).

## Local tests at an infinite place

For an infinite place `a` of a field `F`, `n : ℕ` and compactly supported
continuous tests on `GL_n(F_a)`:

* `infiniteConjInvTest a n b` is the test `x ↦ conj (b x⁻¹)`.
* `infiniteCompactConvolution a n μ b c` is the convolution `b ⋆ c` for a Haar
  measure `μ`, as a compactly supported continuous function (continuity and
  compact support come from `splitFiberConvolution_continuous_hasCompactSupport`
  for the two-term list `![b, c]`).
* `isSmoothInfiniteLocalTest_conjInv`: `b^♯` is smooth if `b` is (in the real
  or complex matrix chart, `x ↦ conj (b x⁻¹)` is the composite of `b`, matrix
  inversion on the unit group, and complex conjugation).
* `isSmoothInfiniteLocalTest_infiniteCompactConvolution` is the Library's
  `isSmoothInfiniteLocalTest_convolution` for this convolution, and
  `isSmoothInfiniteLocalTest_const_smul` says constant multiples of smooth
  tests are smooth.
* `isInvInvariant_infiniteLocalHaar`: every Haar measure on `GL_n(F_a)` is
  invariant under inversion. The modular character is trivial on the scalar
  matrices (they are central), so it is trivial
  (`GeneralLinearUnimodularity.character_eq_one`); the measure is then right
  invariant (`Measure.isMulLeftInvariant_eq_smul`) and inversion invariant
  (`Langlands.isInvInvariant_of_isMulRightInvariant`).

## Tensors over the infinite places

For a number field `F`, `n : ℕ` and Haar measures `m a` on the `GL_n(F_a)`,
write `G∞ = InfiniteAdelicGL F n`, `m∞ = infiniteAdelicProductHaar F n m` and
`test b = archimedeanTensorTest F n b` for the tensor `x ↦ ∏_a b_a(x_a)`.

* `archimedeanTensorTest_conjInv`: `test (b^♯) x = conj (test b x⁻¹)`.
* `archimedeanTensorTest_compactConvolution`: the tensor of the local
  convolutions `b_a ⋆ c_a` is the convolution of `test b` and `test c` for
  `m∞` (the Library's `convolution_archimedeanTensorPair`).
* `isInvInvariant_infiniteAdelicProductHaar`: `m∞` is inversion invariant,
  being the image of the product of inversion-invariant local measures under
  the group isomorphism with the product of the `GL_n(F_a)`.
* `integratedIsometricAction_archimedeanPositivePower`: for an isometric
  representation `σ` of `G∞` with measurable orbit maps, local tests `b_a`
  with `test b` integrable, and `f_a = b_a^♯ ⋆ b_a`, the integrated operator
  of the tensor of the `(k+1)`-fold local convolution powers
  `infiniteCompactConvolutionPower a n (m a) f_a k` equals `(T† T)^(k+1)`,
  where `T` is the integrated operator of `test b`. The proof: the integrated
  operator of `test b^♯` is `T†` (`integratedIsometricAction_conjInv` with
  `archimedeanTensorTest_conjInv`), the integrated operator of a convolution
  is the composite of the integrated operators (`integratedActionConvolution`),
  so the operator of `test f` is `T† T`, and induction on `k` with
  `convolution_archimedeanTensorTest` gives the powers.

## Matched pairs in a cyclic extension

Let `L/K` be a finite extension of number fields that is unramified at the
infinite places, and `σ` a `K`-automorphism of `L` with
`IsCyclicAlgebra σ (k+2)`. Let `mF a`, `mL w` be Haar measures at the infinite
places of `K` and `L`.

* `exists_infiniteUpperTest_compactConvolution`: for an infinite place `a`
  of `K`, a place `q` above it, Haar measures `μ` on `GL_n(K_a)` and `ν` on
  `GL_n(L_q)` and tests `g`, `h` at `a`, there is `c : ℂ` such that the
  `ν`-convolution of `c · g_q` and `h_q` is `(g ⋆ h)_q`, where `φ_q` is the
  pullback of `φ` along the canonical isomorphism `GL_n(L_q) ≅ GL_n(K_a)`
  (`infiniteUpperTest`). The constant compares `ν` with the image of `μ`
  (`Measure.isMulLeftInvariant_eq_smul`), and convolution commutes with the
  isomorphism (`convolutionIntegral_comp_continuousMulEquiv`).
* `exists_matchedArchimedeanConvolutionPower`: for smooth local tests `g_a`,
  `h_a` with `f_a = g_a ⋆ h_a`, there is
  `A : MatchedAdelicArchimedeanConvolution K L n σ (k+2) mF mL` whose lower
  value at every `a` is `infiniteCompactConvolutionPower a n (mF a) f_a (k+1)`,
  the `(k+2)`-fold power of `f_a`. The lower convolution at `a` has left test
  `f_a`, right test the `(k+1)`-fold power of `f_a` and value the `(k+2)`-fold
  power; the upper convolution at a place `q` above `a` has left test `c · g_q`,
  right test `h_q` and value `f_q`; the concordance at `a` is the case of the
  first power in `splitArchimedeanSmoothingTests` (applied with `k+1`).
* `exists_matchedArchimedeanPositivePower`: for smooth local tests `b_a` with
  `test b` integrable for `infiniteAdelicProductHaar K n mF`, there are such an
  `A` and an integrability proof for its lower value
  `archimedeanConvolutionValue K n mF A.lower` such that, for every isometric
  representation `τ` of `InfiniteAdelicGL K n` with measurable orbit maps, the
  integrated operator of the lower value is `(T† T)^(k+2)`, `T` the integrated
  operator of `test b`. It combines the two previous results with
  `g_a = b_a^♯`, `h_a = b_a`.

## Mathematical origin

The positivity of `tr π(f^* ⋆ f)` in a unitary representation `π`, with
`f^*(x) = conj f(x⁻¹)`, is the standard fact that `π(f^* ⋆ f) = π(f)^* π(f)`
is a positive operator. The matched pairs adapt the archimedean matching of
`splitArchimedeanSmoothingTests` (at infinite places that split, as in
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula*, Chapter I, §5, base change of a tensor `φ_1 ⊗ ⋯ ⊗ φ_l` is
represented by the convolution `φ_1 ⋆ ⋯ ⋆ φ_l`) so that the lower test is
prescribed instead of the upper one.
