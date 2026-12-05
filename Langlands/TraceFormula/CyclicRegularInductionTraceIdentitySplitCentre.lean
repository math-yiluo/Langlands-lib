import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement
import Langlands.Automorphic.HeckeDeterminantTwistSupercuspidalProof
import Langlands.Automorphic.HeckeTwist.NormPowerArithmeticTransport
import Langlands.Automorphic.Unramified.WeakInductionNormTwist
import Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction
import Langlands.BaseChange.CyclicInductionTwistLiftProof
import Langlands.BaseChange.CyclicInductionGenericUnitaryLiftHelpers
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Induction.BinaryProduct
import Langlands.Representation.Twist.PullbackProof

/-! # The split-centre reduction of the cyclic induction trace identity -/

noncomputable section

universe uF uE uV uW uV'

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance inductionTraceSplitCentreRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionTraceSplitCentreContinuousAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionTraceSplitCentreSmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance inductionTraceSplitCentreFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance inductionTraceSplitCentreLocalSpaceAddCommGroup {F : Type*} [Field F]
    [NumberField F] {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- At the unique place above `v₁`, a uniform local comparison with the characters of the
Galois conjugates of the inducing component. -/
def HasCyclicInductionTraceIdentityAt {F : Type uF} {E : Type uE}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    [Module.Finite F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (l : ℕ)
    (v₁ : FinitePlace F) (w₁ : FinitePlacesAbove E v₁) (hw₁ : ∀ w, w = w₁)
    {m r : ℕ} (hr : r + 1 = (m + 1) * l) {T : CuspidalOperatorRealization E m}
    (P₁ : CuspidalSpectralPresentation.{uE, uW} T) : Prop :=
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

/-- The cyclic induction trace identity with the inducing cuspidal realization acting
trivially on the positive split centre. -/
def CyclicRegularInductionAtNonsplitPlacesSplitCentreTraceIdentityStatement : Prop :=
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
      CuspidalPairPoles.IsTrivialOnSplitCentre T →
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
      HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v₁ w₁ hw₁ hr P₁

section LocalTwist

variable {K : Type uF} [Field K] {n : ℕ} {V : Type uV} {W : Type uV'}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {κ : Kˣ →* Circle} {π : Representation ℂ (GeneralLinear n K) V}
  {π' : Representation ℂ (GeneralLinear n K) W} {A : Module.End ℂ V}

private theorem kappaIntertwiner_twist
    (hA : IsKappaIntertwiner κ π A) (χ : GeneralLinear n K →* ℂˣ) :
    IsKappaIntertwiner κ (twist χ π) A := by
  refine ⟨hA.1, fun g => ?_⟩
  ext x
  have hx := LinearMap.congr_fun (hA.2 g) x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
  change (χ g : ℂ) • π g (A x) = (κ (GeneralLinear.determinant g) : ℂ) •
    A ((χ g : ℂ) • π g x)
  rw [hx, map_smul, smul_comm]

private theorem kappaIntertwiner_conj (hA : IsKappaIntertwiner κ π A) (e : π.Equiv π') :
    IsKappaIntertwiner κ π' (e.toLinearEquiv.conj A) := by
  refine ⟨fun h => hA.1 (e.toLinearEquiv.conj.injective (h.trans (map_zero _).symm)),
    fun g => ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  have he (z : V) : e.toLinearEquiv (π g z) = π' g (e.toLinearEquiv z) :=
    DFunLike.congr_fun (e.isIntertwining' g) z
  have hy := congrArg e.toLinearEquiv (LinearMap.congr_fun (hA.2 g) y)
  change π' g (e.toLinearEquiv (A (e.toLinearEquiv.symm (e.toLinearEquiv y)))) =
    (κ (GeneralLinear.determinant g) : ℂ) •
      e.toLinearEquiv (A (e.toLinearEquiv.symm (π' g (e.toLinearEquiv y))))
  rw [← he y, e.toLinearEquiv.symm_apply_apply, e.toLinearEquiv.symm_apply_apply]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, he] using hy

end LocalTwist

section GlobalTwist

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

private def presentationLocalTwist {K : Type*} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {r : ℕ} {S : CuspidalOperatorRealization K r}
    (D : CuspidalSpectralPresentation S) (χ : HeckeCharacter K) (v : FinitePlace K) :
    (D.heckeDeterminantTwist χ |>.localComponent v).representation.Equiv
      (twist (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom (D.localComponent v).representation) :=
  (D.heckeDeterminantTwistLocalComponentEquiv χ v).trans
    ((D.localComponent v).heckeDeterminantTwistRepresentationEquiv χ).symm

private theorem twiceTwistInv {K : Type*} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {r : ℕ} (T : CuspidalOperatorRealization K r)
    (χ : HeckeCharacter K) :
    (T.heckeDeterminantTwist χ).heckeDeterminantTwist χ⁻¹ = T := by
  obtain ⟨R, hi, hc⟩ := T
  show CuspidalOperatorRealization.mk ((R.heckeDeterminantTwist χ).heckeDeterminantTwist χ⁻¹) _ _ =
    CuspidalOperatorRealization.mk R hi hc
  congr 1
  exact OperatorRealization.heckeDeterminantTwist_heckeDeterminantTwist_inv R χ

omit [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] in
private theorem normPower_comp_ideleClassNorm (s : ℂ) :
    (HeckeCharacter.normPower F s).comp (ideleClassNorm (K := F) (L := E)) =
      HeckeCharacter.normPower E s := by
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  apply Units.ext
  change (HeckeCharacter.normPower F s (ideleClassNorm (K := F) (QuotientGroup.mk x)) : ℂ) =
    (HeckeCharacter.normPower E s (ideleClassMap E x) : ℂ)
  rw [ideleClassNorm_mk]
  change (HeckeCharacter.normPower F s (ideleClassMap F (ideleNorm (K := F) x)) : ℂ) = _
  rw [HeckeCharacter.normPower_apply, HeckeCharacter.normPower_apply,
    IdeleAbsoluteValue.ideleClass_class, IdeleAbsoluteValue.ideleClass_class,
    AdelicFunctoriality.full_ideleNorm]

private theorem normDet_entrywiseAut {K : Type uF} [Field K] {L : Type uE} [Field L]
    [Algebra K L] [Module.Finite K L] (a : L ≃ₐ[K] L) {m : ℕ} (g : GeneralLinear m L) :
    LocalClassField.normUnits K L (GeneralLinear.determinant (entrywiseAut a m g)) =
      LocalClassField.normUnits K L (GeneralLinear.determinant g) := by
  change LocalClassField.normUnits K L
    (GeneralLinear.determinant (Matrix.GeneralLinearGroup.map a.toRingHom g)) = _
  rw [Matrix.GeneralLinearGroup.map_det]
  apply Units.ext
  exact Algebra.norm_eq_of_algEquiv a (GeneralLinear.determinant g : L)

set_option linter.style.haveILetI false in
/-- A local trace comparison for a norm determinant twist yields the comparison
for the original inducing representation. -/
theorem HasCyclicInductionTraceIdentityAt.of_heckeDeterminantTwist
    [Module.Finite F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (l : ℕ)
    (v₁ : FinitePlace F) (w₁ : FinitePlacesAbove E v₁) (hw₁ : ∀ w, w = w₁)
    {m r : ℕ} (hr : r + 1 = (m + 1) * l) {T : CuspidalOperatorRealization E m}
    (P₁ : CuspidalSpectralPresentation.{uE, uW} T) (χ : HeckeCharacter F)
    (h : HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v₁ w₁ hw₁ hr
      (P₁.heckeDeterminantTwist (χ.comp (ideleClassNorm (K := F) (L := E))))) :
    HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v₁ w₁ hw₁ hr P₁ := by
  letI : w₁.1.asIdeal.LiesOver v₁.asIdeal := w₁.2
  let K := FiniteCompletion F v₁
  let L := FiniteCompletion E w₁.1
  letI := FiniteCompletion.valuativeRel v₁
  letI := FiniteCompletion.valuativeRel w₁.1
  haveI := FiniteCompletion.isNonarchimedeanLocalField v₁
  haveI := FiniteCompletion.isNonarchimedeanLocalField w₁.1
  let G := GeneralLinear ((m + 1) * l) K
  let H := GeneralLinear (m + 1) L
  haveI := LocalFieldTopology.generalLinear_t2Space K ((m + 1) * l)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace K ((m + 1) * l)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K ((m + 1) * l)
  haveI := LocalFieldTopology.generalLinear_t2Space L (m + 1)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace L (m + 1)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (m + 1)
  letI : MeasurableSpace G := borel _
  haveI : BorelSpace G := ⟨rfl⟩
  letI : MeasurableSpace H := borel _
  haveI : BorelSpace H := ⟨rfl⟩
  let ρ : G →* GeneralLinear (r + 1) K :=
    (GeneralLinear.reindex (R := K) (finCongr hr)).symm.toMonoidHom
  let σ₁ := uniquePlaceCompletionAutEquiv w₁ hw₁ σ
  let ρj (j : Fin l) : H →* H := (entrywiseAut (σ₁ ^ (j : ℕ)) (m + 1)).toMonoidHom
  let ν : HeckeCharacter E := χ.comp (ideleClassNorm (K := F) (L := E))
  let χG (η : HeckeCharacter F) : G →* ℂˣ :=
    (η.finiteComponent v₁).toMonoidHom.comp GeneralLinear.determinant
  let χH (η : HeckeCharacter F) : H →* ℂˣ :=
    ((η.finiteComponent v₁).toMonoidHom.comp (LocalClassField.normUnits K L)).comp
      GeneralLinear.determinant
  have hG_eq (η : HeckeCharacter F) :
      (η.finiteLocalDeterminant ((m + 1) * l) v₁).toMonoidHom = χG η :=
    MonoidHom.ext (η.finiteLocalDeterminant_eq_finiteComponent_det ((m + 1) * l) v₁)
  have hG_reindex :
      ((χ⁻¹).finiteLocalDeterminant (r + 1) v₁).toMonoidHom.comp ρ = χG χ⁻¹ := by
    apply MonoidHom.ext
    intro g
    change (χ⁻¹).finiteLocalDeterminant (r + 1) v₁ (ρ g) =
      (χ⁻¹).finiteComponent v₁ (GeneralLinear.determinant g)
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]
    congr 1
    apply Units.ext
    change (g.val.submatrix (finCongr hr) (finCongr hr)).det = g.val.det
    exact Matrix.det_submatrix_equiv_self (finCongr hr) g.val
  have hH_eq (η : HeckeCharacter F) :
      (HeckeCharacter.finiteLocalDeterminant (m + 1)
        (η.comp (ideleClassNorm (K := F) (L := E))) w₁.1).toMonoidHom = χH η := by
    apply MonoidHom.ext
    intro g
    change HeckeCharacter.finiteLocalDeterminant (m + 1)
        (η.comp (ideleClassNorm (K := F) (L := E))) w₁.1 g =
      η.finiteComponent v₁ (LocalClassField.normUnits K L (GeneralLinear.determinant g))
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det]
    exact finiteComponent_comp_ideleClassNorm η v₁ w₁ _
  have hH_aut (j : Fin l) : (χH χ).comp (ρj j) = χH χ := by
    apply MonoidHom.ext
    intro g
    change χ.finiteComponent v₁ (LocalClassField.normUnits K L
        (GeneralLinear.determinant (entrywiseAut (σ₁ ^ (j : ℕ)) (m + 1) g))) =
      χ.finiteComponent v₁ (LocalClassField.normUnits K L (GeneralLinear.determinant g))
    rw [normDet_entrywiseAut (σ₁ ^ (j : ℕ)) g]
  have hG_lc : IsLocallyConstant (χG χ⁻¹ : G → ℂˣ) := by
    rw [← hG_eq]
    exact (χ⁻¹).finiteLocalHeckeDeterminant_isLocallyConstant ((m + 1) * l) v₁
  have hH_lc (η : HeckeCharacter F) : IsLocallyConstant (χH η : H → ℂˣ) := by
    rw [← hH_eq]
    exact HeckeCharacter.finiteLocalHeckeDeterminant_isLocallyConstant (m + 1)
      (η.comp (ideleClassNorm (K := F) (L := E))) w₁.1
  have hG_open : IsOpen ((χG χ⁻¹).ker : Set G) := hG_lc.isOpen_fiber 1
  have hH_open : IsOpen ((χH χ).ker : Set H) := (hH_lc χ).isOpen_fiber 1
  have hG_weight : IsLocallyConstant (fun g => (χG χ⁻¹ g : ℂ)) :=
    hG_lc.comp Units.val
  have hH_weight (η : HeckeCharacter F) : IsLocallyConstant (fun g => (χH η g : ℂ)) :=
    (hH_lc η).comp Units.val
  unfold HasCyclicInductionTraceIdentityAt at h ⊢
  dsimp only at h ⊢
  obtain ⟨κ, b, e₀, hκ, hker, he₀, hsign, h⟩ := h
  refine ⟨κ, b, e₀, hκ, hker, he₀, hsign, ?_⟩
  intro μG _ μH _
  obtain ⟨a₀, k, Ξ', D', hD', A', c, ha₀, hind', htrace⟩ := h μG μH
  let Ξ (i : Fin k) := (Ξ' i).heckeDeterminantTwist χ⁻¹
  let D (i : Fin k) : CuspidalSpectralPresentation.{uF, uV} (Ξ i) :=
    (D' i).heckeDeterminantTwist χ⁻¹
  let π' (i : Fin k) := ((D' i).localComponent v₁).representation.comp ρ
  let π (i : Fin k) := ((D i).localComponent v₁).representation.comp ρ
  have eG (i : Fin k) : (twist (χG χ⁻¹) (π' i)).Equiv (π i) := by
    symm
    change Representation.Equiv (π i)
      (twist (χG χ⁻¹) (((D' i).localComponent v₁).representation.comp ρ))
    rw [← hG_reindex, ← twist_comp]
    exact BinaryTensor.compEquiv (presentationLocalTwist (D' i) χ⁻¹ v₁) ρ
  have hπ' (i : Fin k) : IsAdmissible (twist (χG χ⁻¹) (π' i)) :=
    (isAdmissible_twist_iff _ _ hG_open).mpr (hD' i)
  have hπ (i : Fin k) : IsAdmissible (π i) := isAdmissible_of_equiv (eG i) (hπ' i)
  let A (i : Fin k) := (eG i).toLinearEquiv.conj (A' i)
  refine ⟨a₀, k, Ξ, D, hπ, A, c, ha₀, ?_, ?_⟩
  · intro i
    refine ⟨?_, kappaIntertwiner_conj (kappaIntertwiner_twist (hind' i).2 _) (eG i)⟩
    have hi := weakInductionNormTwist.{uF, uE, uV, uW} F E (Ξ' i)
      (T.heckeDeterminantTwist ν) χ⁻¹ (hind' i).1
    change (Ξ i).isoClass.IsWeakInductionOf
      ((T.heckeDeterminantTwist ν).heckeDeterminantTwist ν⁻¹).isoClass at hi
    rwa [twiceTwistInv] at hi
  · intro φ f hφ hf hmatch hτ
    let τ (j : Fin l) := (P₁.localComponent w₁.1).representation.comp (ρj j)
    let τ' (j : Fin l) := ((P₁.heckeDeterminantTwist ν).localComponent w₁.1).representation.comp
      (ρj j)
    have eH (j : Fin l) : Representation.Equiv (τ' j) (twist (χH χ) (τ j)) := by
      have e := BinaryTensor.compEquiv (presentationLocalTwist P₁ ν w₁.1) (ρj j)
      rw [twist_comp, hH_eq χ, hH_aut j] at e
      exact e
    have hτχ (j : Fin l) : IsAdmissible (twist (χH χ) (τ j)) :=
      (isAdmissible_twist_iff _ _ hH_open).mpr (hτ j)
    have hτ' (j : Fin l) : IsAdmissible (τ' j) :=
      isAdmissible_of_equiv (eH j).symm (hτχ j)
    let φ' := schwartzBruhatWeight (fun g => (χG χ⁻¹ g : ℂ)) hG_weight φ
    let f' := schwartzBruhatWeight (fun g => (χH χ⁻¹ g : ℂ)) (hH_weight χ⁻¹) f
    have hmatch' : AreKappaMatching b κ σ₁ e₀ μG μH φ' f' :=
      AreKappaMatching.mul_det b κ σ₁ e₀ μG μH φ f
        ((χ⁻¹).finiteComponent v₁).toMonoidHom hmatch
    have hcancel : schwartzBruhatWeight (fun g => (χH χ g : ℂ)) (hH_weight χ) f' = f := by
      ext g
      change f g * (χH χ⁻¹ g : ℂ) * (χH χ g : ℂ) = f g
      have hinv : χH χ⁻¹ g * χH χ g = 1 := by
        change (χ⁻¹).finiteComponent v₁ _ * χ.finiteComponent v₁ _ = 1
        rw [HeckeCharacter.finiteComponent_inv]
        exact inv_mul_cancel _
      rw [mul_assoc, ← Units.val_mul, hinv, Units.val_one, mul_one]
    calc
      ∑ i, c i * twistedDistribution μG (π i) (hπ i) (A i) φ =
          ∑ i, c i * twistedDistribution μG (π' i) (hD' i) (A' i) φ' := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [A]
        rw [twistedDistribution_eq_of_equivalent μG (hπ' i) (hπ i) (eG i),
          twistedDistribution_twist_eq_weight μG _ hG_weight (π' i) (hD' i) (hπ' i)]
      _ = a₀ * ∑ j : Fin l, Character.distribution μH (τ' j) (hτ' j) f' :=
        htrace φ' f' (fun g hg => hφ g (left_ne_zero_of_mul hg))
          (fun g hg => hf g (left_ne_zero_of_mul hg)) hmatch' hτ'
      _ = a₀ * ∑ j : Fin l, Character.distribution μH (τ j) (hτ j) f := by
        refine congrArg (a₀ * ·) (Finset.sum_congr rfl fun j _ => ?_)
        rw [Character.distribution_eq_of_equiv μH (hτ' j) (hτχ j) (eH j),
          distribution_twist_eq_weight μH _ (hH_weight χ) (τ j) (hτ j) (hτχ j), hcancel]

end GlobalTwist

private theorem localClass_ne_under_heckeDeterminantTwist
    {K : Type uE} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    {m : ℕ} {S T : CuspidalOperatorRealization K m}
    (D : CuspidalSpectralPresentation.{uE, uW} S)
    (P : CuspidalSpectralPresentation.{uE, uW} T) (χ : HeckeCharacter K) (v : FinitePlace K)
    (h : (D.localComponent v).isoClass ≠ (P.localComponent v).isoClass) :
    ((D.heckeDeterminantTwist χ).localComponent v).isoClass ≠
      ((P.heckeDeterminantTwist χ).localComponent v).isoClass := by
  intro he
  obtain ⟨e⟩ := (((D.heckeDeterminantTwist χ).localComponent v).isoClass_eq_iff _).mp he
  let f := (presentationLocalTwist D χ v).symm.trans (e.trans (presentationLocalTwist P χ v))
  have f' := twistEquiv ((χ.finiteLocalDeterminant (m + 1) v).toMonoidHom)⁻¹ f
  rw [twist_inv_twist, twist_inv_twist] at f'
  exact h (((D.localComponent v).isoClass_eq_iff _).mpr ⟨f'⟩)

set_option linter.style.haveILetI false in
/-- The trace identity for cuspidal realizations trivial on the positive split centre
implies the identity for cuspidal realizations with unitary central character. -/
theorem cyclicRegularInductionTraceIdentity_of_splitCentre
    (hsplit : CyclicRegularInductionAtNonsplitPlacesSplitCentreTraceIdentityStatement.{uF, uE,
      uV, uW}) : CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW} := by
  intro hFL hCM hNV F E _ _ _ _ _ _ _ _ σ l hl hcyc v₀ w₀ hw₀ v₁ w₁ hne hw₁ m T P hT
    hsc hconj r hr P₁ hI hA
  obtain ⟨t, _, hT'⟩ := cuspidalUnitaryNormPowerTwist E m T hT
  let s : ℂ := (t : ℂ) * Complex.I
  let χ := HeckeCharacter.normPower F s
  let ν := HeckeCharacter.normPower E s
  have hsc' := heckeDeterminantTwistSupercuspidal E T P ν w₀.1 hsc
  have hconj' (i : ℕ) (hi₀ : 0 < i) (hi : i < l) :
      ∃ (U : CuspidalOperatorRealization E m)
        (Q : CuspidalSpectralPresentation.{uE, uW} U),
        (T.heckeDeterminantTwist ν).isoClass.IsGaloisConjugate (σ ^ i) U.isoClass ∧
        (Q.localComponent w₀.1).IsSupercuspidal ∧
        (Q.localComponent w₀.1).isoClass ≠
          ((P.heckeDeterminantTwist ν).localComponent w₀.1).isoClass := by
    obtain ⟨U, Q, hTU, hQ, hQP⟩ := hconj i hi₀ hi
    refine ⟨U.heckeDeterminantTwist ν, Q.heckeDeterminantTwist ν, ?_,
      heckeDeterminantTwistSupercuspidal E U Q ν w₀.1 hQ,
      localClass_ne_under_heckeDeterminantTwist Q P ν w₀.1 hQP⟩
    exact (IsoClass.isArithmeticTransport_isoClass_iff _ _ _).mpr
      (((IsoClass.isArithmeticTransport_isoClass_iff _ T U).mp hTU).heckeDeterminantTwist_normPower s)
  letI : Module.Finite F E := hcyc.1
  haveI : IsGalois F E := (IsCyclicAlgebra.isGalois_and_zpowers hcyc).1
  change HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v₁ w₁ hw₁ hr P₁
  apply HasCyclicInductionTraceIdentityAt.of_heckeDeterminantTwist σ l v₁ w₁ hw₁ hr P₁ χ
  rw [show χ.comp (ideleClassNorm (K := F) (L := E)) = ν from normPower_comp_ideleClassNorm s]
  exact hsplit hFL hCM hNV F E σ l hl hcyc v₀ w₀ hw₀ v₁ w₁ hne hw₁ m
    (T.heckeDeterminantTwist ν) (P.heckeDeterminantTwist ν) hT' hsc' hconj' r hr
    (P₁.heckeDeterminantTwist ν)
    ((P₁.heckeDeterminantTwist_localComponent_isIrreducible_iff ν w₁.1).mpr hI)
    ((P₁.heckeDeterminantTwist_localComponent_isAdmissible_iff ν w₁.1).mpr hA)

end Langlands.TraceFormula
