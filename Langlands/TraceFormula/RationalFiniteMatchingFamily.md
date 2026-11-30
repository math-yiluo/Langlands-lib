# The finite local factors for a rational norm pair with a prescribed split place

## Setting

Let `K` be a number field and `L` a field that is a finite-dimensional
`K`-algebra, both in the universe of small types (`K L : Type`), and let
`n = r + 1` be a positive matrix rank. For a finite place `v` of `K` write

* `A_v = FiniteCompletion K v` for the completion of `K` at `v`;
* `B_v = A_v ⊗_K L` (`LocalBaseChangeAlgebra K L (Sum.inr v)`) for the local
  algebra;
* `σ_v = id ⊗ σ` (`localGalois K L σ (Sum.inr v)`) for the automorphism of
  `B_v` over `A_v` induced by a `K`-algebra automorphism `σ` of `L`.

The groups `GL_n(A_v)`, `GL_n(B_v)` and `GL_n(A_v^{m+1})` carry their Borel
measurable structures. `SchwartzBruhat G` is the space of locally constant
compactly supported complex functions on `G`.
`AreConcordant τ d μ μ' φ f` is the concordance of Henniart–Lemaire (2011),
I.2.5, for a ring automorphism `τ`, the degree `d`, Haar measures `μ` on the
lower group and `μ'` on the upper group, an upper function `φ` and a lower
function `f`.

For functions `ψ_0, …, ψ_m` on `GL_n(A_v)`, `splitTensor ψ` is the function
`g ↦ ∏_j ψ_j(g_j)` on `GL_n(A_v^{m+1})`, where `g_j` is the image of `g`
under the `j`-th coordinate projection. For Schwartz–Bruhat functions
`ψ_j` and a Haar measure `ρ` on `GL_n(A_v)`,
`convolutionProduct ρ ψ = ψ_0 * (ψ_1 * (⋯ * ψ_m))` is their iterated
convolution for `(f * g)(x) = ∫ f(y) g(y⁻¹ x) dρ(y)`.

For an `A_v`-algebra isomorphism `c : B_v ≃ A_v^{m+1}`,
`localSplitGLHomeomorph K L v m n c : GL_n(B_v) ≃ GL_n(A_v^{m+1})` is the
induced homeomorphic group isomorphism, and
`finiteSplitHaar K L v m n c ρE` is the image of a measure `ρE` on
`GL_n(A_v^{m+1})` under its inverse, a measure on `GL_n(B_v)`.

## Statement

`RationalFiniteMatchingFamilyStatement K L r` asserts the following for

* a `K`-algebra automorphism `σ` of `L` and a natural number `m` with
  `IsCyclicAlgebra σ (m + 1)`;
* `delta ∈ GL_n(L)` and `gamma ∈ GL_n(K)` with
  `IsNormAssociated σ (m + 1) delta gamma` (the norm
  `delta · σ(delta) ⋯ σ^m(delta)` is conjugate in `GL_n(L)` to the image of
  `gamma`) and `gamma` regular semisimple (its characteristic polynomial is
  separable);
* a finite place `vCusp` of `K` and an `A_{vCusp}`-algebra isomorphism
  `split : B_{vCusp} ≃ A_{vCusp}^{m+1}` carrying `σ_{vCusp}` to the forward
  cyclic shift `splitCyclicShift A_{vCusp} (m + 1)`;
* Haar measures `ρF` on `GL_n(A_{vCusp})` and `ρE` on
  `GL_n(A_{vCusp}^{m+1})` and Schwartz–Bruhat functions `ψ_0, …, ψ_m` on
  `GL_n(A_{vCusp})` such that `splitTensor ψ` and `convolutionProduct ρF ψ`
  are concordant for the cyclic shift:
  `AreConcordant (splitCyclicShift A_{vCusp} (m + 1)) (m + 1) ρF ρE
  (splitTensor ψ) (convolutionProduct ρF ψ)`.

Then there are, for every finite place `v` of `K`, measures `μF v` on
`GL_n(A_v)` and `μE v` on `GL_n(B_v)` and Schwartz–Bruhat functions `f v`
on `GL_n(A_v)` and `φ v` on `GL_n(B_v)` such that

1. `μF v` and `μE v` are Haar measures for every `v`;
2. `AreConcordant σ_v (m + 1) (μF v) (μE v) (φ v) (f v)` for every `v`;
3. at `vCusp`: `μF vCusp = ρF`,
   `μE vCusp = finiteSplitHaar K L vCusp m n split ρE`,
   `f vCusp = convolutionProduct ρF ψ`, and `φ vCusp` is the composition of
   `splitTensor ψ` with `localSplitGLHomeomorph K L vCusp m n split`;
4. for every `v ≠ vCusp`: `f v (x)` is a nonnegative real number for every
   `x`, and `f v` takes the value `1` at the image of `gamma` in
   `GL_n(A_v)`.

No sign or value is asserted for `f vCusp`, and the measures at the places
`v ≠ vCusp` are not prescribed.

## Proof

The theorem `rationalFiniteMatchingFamily` proves the statement. The groups
`GL_n(A_v)` and `GL_n(B_v)` are locally compact
(`finiteBaseChangeLocalGroups`), so each carries the Haar measure
`Measure.haar`. With these measures, `positiveConcordance_atRationalNorm`
gives at every finite place `v` concordant Schwartz–Bruhat functions
`gE v`, `gF v` with `gF v ≥ 0` and `gF v` equal to `1` at the image of
`gamma`.

At `vCusp`, `splitFiniteConcordance` shows that
`finiteSplitHaar K L vCusp m n split ρE` is a Haar measure and that
concordance for the cyclic shift with the measures `ρF`, `ρE` pulls back
along `localSplitGLHomeomorph` to concordance for `σ_{vCusp}` with the
measures `ρF` and `finiteSplitHaar … ρE`. Applied to the hypothesis it gives
the concordance of `finiteSplitTensor K L vCusp m n split ψ`, the
Schwartz–Bruhat function `splitTensor ψ ∘ localSplitGLHomeomorph`, with
`convolutionProduct ρF ψ`.

The four families are the Haar measures and the functions `gF`, `gE`,
replaced at `vCusp` by `ρF`, `finiteSplitHaar … ρE`,
`convolutionProduct ρF ψ` and `finiteSplitTensor … ψ`. Items 1 to 4 are
checked separately at `v = vCusp` and at `v ≠ vCusp`.

## Sources

The statement is an internal auxiliary result. Concordance is
Henniart–Lemaire (2011), *Changement de base et induction automorphe pour
`GL_n` en caractéristique non nulle*, I.2.5. The choice of concordant
factors at the finite places after a global pair has been fixed follows
Henniart–Lemaire, I.6.8, and Arthur–Clozel (1989), *Simple algebras, base
change, and the advanced theory of the trace formula*, Ch. 1, §4. The
description of a split place, at which the upper function is a tensor and
the lower function the convolution of its factors, is Arthur–Clozel (1989),
Ch. 1, §5.
