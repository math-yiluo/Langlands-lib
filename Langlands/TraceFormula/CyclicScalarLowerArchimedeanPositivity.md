# Archimedean positivity on the ordinary scalar cuspidal spectrum

Module `Langlands.TraceFormula.CyclicScalarLowerArchimedeanPositivity` states
and proves `CyclicScalarLowerArchimedeanPositivityStatement`: in the factored
cyclic trace comparison, the archimedean test can be chosen so that the
archimedean trace of every ordinary summand is a nonnegative real number and
that of one prescribed summand `Q₀` is nonzero. Then, in a sum over ordinary
summands of the comparison's weights in which the finite factors agree, the
archimedean factors cannot cancel.

## Statement

The data are number fields `K` and `L` with `L` a finite-dimensional
`K`-algebra, `r : ℕ` (write `n = r + 1`), a `K`-automorphism `σ` of `L`,
measures `mF a` on `GL_n(K_a)` and `mL w` on `GL_n(L_w)` at the infinite
places, scalar cuspidal spectra `D : CyclicScalarCuspidalSpectra K L r σ`,
factors `C : CyclicScalarFactoredSpectra K L r σ mF mL D` and `l : ℕ`.

For `A : MatchedAdelicArchimedeanConvolution K L n σ l mF mL` write
`bF = archimedeanConvolutionValue K n mF A.lower` for its lower archimedean
test on `InfiniteAdelicGL K n`, `dF = GeneralLinearGroupPoints.infiniteHomeomorph K n`
for the identification of the infinite points of the group scheme `GL_n` over
`K` with `InfiniteAdelicGL K n`, and `μ∞F` for the image of
`infiniteAdelicProductHaar K n mF` under `dF⁻¹`. For an ordinary summand `Q`,
`C.lower Q` carries the infinite factor: a Hilbert space `(C.lower Q).H` with
an isometric representation `(C.lower Q).σ` of the infinite points. Its
integrated operator against `bF ∘ dF` is the archimedean operator whose trace
enters the ordinary weight of `Q` in `CyclicScalarFactoredSpectralComparisonStatement`.

`CyclicScalarLowerArchimedeanPositivityStatement K L r σ mF mL D C l` says: if
`L/K` is unramified at the infinite places (`IsUnramifiedAtInfinitePlaces K L`),
`IsCyclicAlgebra σ l`, `2 ≤ l`, and all `mF a` and `mL w` are Haar measures,
then for every `Q₀ : D.ordinary` there are `A` as above and a proof `hbF` that
`bF ∘ dF` is `μ∞F`-integrable such that

* for every `Q : D.ordinary`, the trace of the integrated operator of
  `bF ∘ dF` in `(C.lower Q).σ` is a real number `x ≥ 0`, and
* for `Q₀` this trace is nonzero.

Here "trace" is the Library's `operatorTrace`, the totalized sum of diagonal
coefficients in a fixed Hilbert basis (`0` for a nonsummable diagonal). For
the operators of this statement it is the usual operator trace: a smooth
matched lower test acts by a trace-class operator on the infinite factor of
every ordinary summand (`schemeArchimedeanTraceTransport` with
`generalLinearCuspidalArchimedeanTraceClass`, as in the proof of
`cyclicScalarFactoredSpectralComparison`).

The integrated operator depends on `hbF` only through the weight `bF ∘ dF`,
so the statement applies to the operators of the comparison for the same `A`.

`cyclicScalarLowerArchimedeanPositivity` proves the statement for all data.

## Proof

1. Transport the infinite factors to matrix coordinates: `τ_Q` is
   `(C.lower Q).σ` composed with `dF⁻¹`, isometric and with measurable orbit
   maps for `infiniteAdelicProductHaar K n mF`. For `Q₀`, `τ_{Q₀}` is
   continuous in the group variable (`archCont`) and topologically irreducible
   (from `archIrreducible`).
2. Every smooth compact kernel acts in `τ_{Q₀}` by a trace-class operator:
   `schemeArchimedeanIntegratedAction_eq` identifies the operator with the one
   in scheme coordinates, which is trace class by
   `schemeArchimedeanTraceTransport` with
   `generalLinearCuspidalArchimedeanTraceClass`, the occurrence of the factor
   in the cuspidal space (`archOccurrence`) and
   `GeneralLinearGroupPoints.adelicHomeomorph_ofInfinite`.
3. `archimedeanTensorTraceDetection` (with the identity operator) gives smooth
   local tests `b_a` at the infinite places of `K` such that the integrated
   operator `T₀` of their tensor in `τ_{Q₀}` is trace class with nonzero trace;
   in particular `T₀ ≠ 0`.
4. Write `l = k + 2`. `exists_matchedArchimedeanPositivePower` (module
   `LowerArchimedeanPositivityOperators`) gives `A` whose lower test is the
   tensor of the `l`-fold convolution powers of `b_a^♯ ⋆ b_a`, with
   `b_a^♯(x) = conj (b_a x⁻¹)`, and which acts in every `τ_Q` as
   `(T_Q† T_Q)^(k+2)`, `T_Q` the integrated operator of the tensor of the
   `b_a` in `τ_Q`. By `schemeArchimedeanIntegratedAction_eq` this is also the
   operator of `bF ∘ dF` in `(C.lower Q).σ`.
5. `operatorTrace_star_mul_self_pow_nonneg` gives the nonnegative real trace
   for every `Q`, and `operatorTrace_star_mul_self_pow_ne_zero` (with `T₀`
   trace class and nonzero) the nonvanishing for `Q₀`.

## Mathematical origin

In Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (Annals of Mathematics Studies 120, 1989), Chapter I, §6.3
(p. 55), the representations in the comparison of the trace formula and its
twisted form are separated "by using their components at infinity and their
Hecke eigenvalues", with all infinite places split, to reach the identity
(6.2). The Library's comparison is organized by fibres of Hecke characters and
keeps the archimedean factors in the weights; this statement replaces the
separation at infinity by positivity: with a test of the form
`(f^* ⋆ f)^{⋆ m}` the archimedean traces of all ordinary summands are
nonnegative reals (`π(f^* ⋆ f) = π(f)^* π(f)` in a unitary representation),
and one of them is nonzero. The statement is derived content of this
adaptation; the hypotheses `IsUnramifiedAtInfinitePlaces K L` and `2 ≤ l` are
those under which the Library's archimedean matching
(`splitArchimedeanSmoothingTests`) is available.
