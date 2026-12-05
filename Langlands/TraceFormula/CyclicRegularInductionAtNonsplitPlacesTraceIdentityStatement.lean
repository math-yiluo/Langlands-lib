import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement
import Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement
import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement
import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftStatement
import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.Global.FiniteCompletionLocalField
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor

/-!
# The trace identity at the second non-split place for cyclic automorphic induction

Let `E/F` be a cyclic extension of number fields of prime degree `l` with generator `σ`,
unramified at the infinite places, and `v₀ ≠ v₁` finite places of `F` with exactly one place
`w₀`, respectively `w₁`, of `E` above them. Let `T` be a cuspidal representation of `GL_{m+1}`
over `E` with unitary central character, supercuspidal at `w₀`, whose conjugates by the
nontrivial powers of `σ` have supercuspidal components at `w₀` not isomorphic to that of `T`.
Assume the fundamental lemma, the matching cusp forms and the nonvanishing `κ`-lifts of the
Library (`CyclicInductionFundamentalLemmaStatement`,
`CyclicInductionSupercuspidalCuspFormMatchingStatement`,
`CyclicInductionGenericUnitaryNonvanishingLiftStatement`). Then the comparison of the simple
trace formula of `GL_{m+1}` over `E` with the simple trace formula of `GL_{(m+1)l}` over `F`
weighted by `κ ∘ det` gives, at `v₁`, a finite family of cuspidal representations of
`GL_{(m+1)l}` over `F` weakly induced from `T`, with `κ`-intertwiners at `v₁` and coefficients,
and a nonzero constant `a₀`, such that the weighted sum of their twisted traces at `v₁` equals
`a₀` times the sum of the traces of the conjugates `τ ∘ σ₁^j` of an irreducible admissible
component `τ` of `T` at `w₁`, on every pair of `κ`-matching functions supported in the regular
elliptic set.

This is the global part of Henniart–Herb, *Automorphic induction for `GL(n)` (over local
non-archimedean fields)* (1995), 7.7 and 8.10–8.13 (printed pp. 167–169 and 177–179), for a
given cuspidal representation, read at the place `v₁`. Statement only. See the paired
Markdown.
-/

noncomputable section

universe uF uE uV uW

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance inductionTraceIdentityRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionTraceIdentityContinuousAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionTraceIdentitySmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionTraceIdentityFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance inductionTraceIdentityLocalSpaceAddCommGroup {F : Type*} [Field F]
    [NumberField F] {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- **The trace identity at `v₁`.** The fundamental lemma for unramified cyclic automorphic
induction, the matching cusp forms for a supercuspidal representation with pairwise
non-isomorphic conjugates and the nonvanishing `κ`-lift of a generic unitary representation,
for local fields in the universes of the completions of `F` and `E`, imply the following.

Let `E/F` be cyclic of prime degree `l` with generator `σ` (`IsCyclicAlgebra σ l`), unramified
at the infinite places, both adele quotients compact, and let `v₀ ≠ v₁` be finite places of `F`
with exactly one place `w₀`, respectively `w₁`, of `E` above them. Let `T` be a cuspidal
operator realization of `GL_{m+1}` over `E` with unitary central character and `P` a spectral
presentation of `T` whose component at `w₀` is supercuspidal, and for `0 < i < l` let the
conjugate of the class of `T` by `σ ^ i` have a presentation whose component at `w₀` is
supercuspidal and not isomorphic to that of `P`. Let `r + 1 = (m + 1) l`, let `P₁` be a
spectral presentation of `T` whose component `τ` at `w₁`, a representation of
`GL_{m+1}(E_{w₁})`, is irreducible and admissible, and `σ₁` the automorphism of `E_{w₁}` over
`F_{v₁}` extending `σ`.

Then there are a continuous character `κ` of `F_{v₁}^×` with kernel the norm group of
`E_{w₁}`, an `F_{v₁}`-basis `b` of `E_{w₁}` and a nonzero `e₀ ∈ E_{w₁}` with
`σ₁ e₀ = (-1)^{(m+1)(l-1)} e₀`, such that for all Haar measures `μG` on `GL_{(m+1)l}(F_{v₁})`
and `μH` on `GL_{m+1}(E_{w₁})` there are `a₀ ≠ 0`, finitely many cuspidal operator
realizations `Ξ i` of `GL_{r+1}` over `F` with spectral presentations `D i`, each weakly
induced from the class of `T`, with `κ`-intertwiners `A i` of their components `π_i` at `v₁`
(read on `GL_{(m+1)l}(F_{v₁})`) and coefficients `c i`, such that
`∑ i, c i · tr (π_i(φ) ∘ A i) = a₀ · ∑_{j < l} tr (τ ∘ σ₁^j)(f)` for all Schwartz–Bruhat
functions `φ` on `GL_{(m+1)l}(F_{v₁})` vanishing outside the regular elliptic set and `f` on
`GL_{m+1}(E_{w₁})` vanishing outside the elements with regular elliptic image under the
embedding defined by `b`, with `κ`-matching orbital integrals, and all proofs that the
`τ ∘ σ₁^j` are admissible. -/
def CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement : Prop :=
  CyclicInductionFundamentalLemmaStatement.{uF, uE} →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{uF, uE, uE} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{uF, uE, uF, uE} →
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ) (_ : l.Prime) (hcyc : IsCyclicAlgebra σ l),
    ∀ (v₀ : FinitePlace F) (w₀ : FinitePlacesAbove E v₀),
      (∀ w : FinitePlacesAbove E v₀, w = w₀) →
    ∀ (v₁ : FinitePlace F) (w₁ : FinitePlacesAbove E v₁),
      v₁ ≠ v₀ → ∀ (hw₁ : ∀ w : FinitePlacesAbove E v₁, w = w₁),
    ∀ (m : ℕ) (T : CuspidalOperatorRealization E m)
      (P : CuspidalSpectralPresentation.{uE, uW} T),
      HasUnitaryCentralCharacter T →
      (P.localComponent w₀.1).IsSupercuspidal →
      (∀ i : ℕ, 0 < i → i < l →
        ∃ (U : CuspidalOperatorRealization E m)
          (Q : CuspidalSpectralPresentation.{uE, uW} U),
          T.isoClass.IsGaloisConjugate (σ ^ i) U.isoClass ∧
          (Q.localComponent w₀.1).IsSupercuspidal ∧
          (Q.localComponent w₀.1).isoClass ≠ (P.localComponent w₀.1).isoClass) →
    ∀ (r : ℕ) (hr : r + 1 = (m + 1) * l) (P₁ : CuspidalSpectralPresentation.{uE, uW} T),
      (P₁.localComponent w₁.1).IsIrreducible → (P₁.localComponent w₁.1).IsAdmissible →
      letI : Module.Finite F E := hcyc.1
      haveI : IsGalois F E := (IsCyclicAlgebra.isGalois_and_zpowers hcyc).1
      let : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
      letI := FiniteCompletion.valuativeRel v₁
      letI := FiniteCompletion.valuativeRel w₁.1
      haveI := FiniteCompletion.isNonarchimedeanLocalField v₁
      haveI := FiniteCompletion.isNonarchimedeanLocalField w₁.1
      haveI := LocalFieldTopology.generalLinear_t2Space (FiniteCompletion F v₁) ((m + 1) * l)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion F v₁)
        ((m + 1) * l)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (FiniteCompletion F v₁) ((m + 1) * l)
      haveI := LocalFieldTopology.generalLinear_t2Space (FiniteCompletion E w₁.1) (m + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (FiniteCompletion E w₁.1)
        (m + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (FiniteCompletion E w₁.1) (m + 1)
      letI : MeasurableSpace (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)) := borel _
      haveI : BorelSpace (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := borel _
      haveI : BorelSpace (GeneralLinear (m + 1) (FiniteCompletion E w₁.1)) := ⟨rfl⟩
      let σ₁ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
      let τ := (P₁.localComponent w₁.1).representation
      let ρ : GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁) →*
          GeneralLinear (r + 1) (FiniteCompletion F v₁) :=
        (GeneralLinear.reindex (R := FiniteCompletion F v₁) (finCongr hr)).symm.toMonoidHom
      ∃ (κ : (FiniteCompletion F v₁)ˣ →* Circle)
        (b : Module.Basis (Fin l) (FiniteCompletion F v₁) (FiniteCompletion E w₁.1))
        (e₀ : FiniteCompletion E w₁.1),
        Continuous κ ∧
        κ.ker = LocalClassField.normSubgroup (FiniteCompletion F v₁) (FiniteCompletion E w₁.1) ∧
        e₀ ≠ 0 ∧ σ₁ e₀ = (-1) ^ ((m + 1) * (l - 1)) * e₀ ∧
        ∀ (μG : Measure (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)))
          [μG.IsHaarMeasure]
          (μH : Measure (GeneralLinear (m + 1) (FiniteCompletion E w₁.1))) [μH.IsHaarMeasure],
        ∃ (a₀ : ℂ) (k : ℕ) (Ξ : Fin k → CuspidalOperatorRealization F r)
          (D : ∀ i, CuspidalSpectralPresentation.{uF, uV} (Ξ i))
          (hD : ∀ i, IsAdmissible (((D i).localComponent v₁).representation.comp ρ))
          (A : ∀ i, Module.End ℂ ((D i).localComponent v₁).Space) (c : Fin k → ℂ),
          a₀ ≠ 0 ∧
          (∀ i, (Ξ i).isoClass.IsWeakInductionOf.{uF, uE, uV, uW} T.isoClass ∧
            IsKappaIntertwiner κ (((D i).localComponent v₁).representation.comp ρ) (A i)) ∧
          ∀ (φ : SchwartzBruhat (GeneralLinear ((m + 1) * l) (FiniteCompletion F v₁)))
            (f : SchwartzBruhat (GeneralLinear (m + 1) (FiniteCompletion E w₁.1))),
            (∀ g, φ g ≠ 0 → IsRegularElliptic g) →
            (∀ h, f h ≠ 0 → IsRegularElliptic (restrictionEmbedding b (m + 1) h)) →
            AreKappaMatching b κ σ₁ e₀ μG μH φ f →
            ∀ hτ : ∀ j : Fin l,
              IsAdmissible (τ.comp (entrywiseAut (σ₁ ^ (j : ℕ)) (m + 1)).toMonoidHom),
              ∑ i, c i * twistedDistribution μG
                  (((D i).localComponent v₁).representation.comp ρ) (hD i) (A i) φ =
                a₀ * ∑ j : Fin l, Character.distribution μH
                  (τ.comp (entrywiseAut (σ₁ ^ (j : ℕ)) (m + 1)).toMonoidHom) (hτ j) f

end Langlands.TraceFormula
