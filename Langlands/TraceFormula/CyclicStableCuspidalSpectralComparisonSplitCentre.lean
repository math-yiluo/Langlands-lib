import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement
import Langlands.TraceFormula.RegularTraceSumDeterminantUntwist
import Langlands.Automorphic.HeckeTwist.NormPowerArithmeticTransport
import Langlands.Automorphic.Unramified.WeakBaseChangeSplitCentre
import Langlands.Automorphic.HeckeDeterminantTwistSupercuspidalProof
import Langlands.Automorphic.AssociatedGammaAutomorphicTwist
import Langlands.BaseChange.CyclicAlgebraBaseChange
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Global.AdelicFunctoriality.NormReduction
import Langlands.Global.IdeleNormAbsoluteValue
import Langlands.Representation.Twist.PullbackProof
import Langlands.Representation.Twist.AlgebraProof
import Langlands.Representation.Character.WeightedTest

/-!
# The spectral comparison at a place with one place above: reduction to the split centre

`CyclicStableCuspidalSpectralComparisonOnSplitCentre` is
`CyclicStableCuspidalSpectralComparisonStatement` for number fields in a common universe, with
the additional hypothesis that the upper cusp is trivial on its split centre.
`CyclicStableCuspidalSpectralComparisonSplitCentreReductionStatement` asserts that it implies
`CyclicStableCuspidalSpectralComparisonStatement` for number fields in a common universe;
`cyclicStableCuspidalSpectralComparison_of_splitCentre` proves the implication. The local
conclusion of the comparison is named `CyclicStableLocalComparison`, and
`CyclicStableLocalComparison.of_heckeDeterminantTwist` removes compatible determinant twists
from it. See the paired Markdown.

The five `AddCommGroup` instances on the form spaces are those of
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`, made local here.
-/

noncomputable section

universe u uV uW uX

set_option autoImplicit false

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

/-- The local conclusion of `CyclicStableCuspidalSpectralComparisonStatement` for a
presentation `P` of the upper cusp and a finite family `D` of presentations of lower cusps:
there are admissibility proofs, a σv-intertwiner of `PiV`, coefficients and Haar measures at
`v` for which the twisted trace of `PiV` is the weighted sum of the traces of the local
components of the `D i` at `v`, on concordant regularly supported pairs with determinants in
the norm group. -/
def CyclicStableLocalComparison {F E : Type u} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)] (σ : E ≃ₐ[F] E) (l : ℕ)
    (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v) {r : ℕ}
    {T : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{u, uW} T)
    {k : ℕ} {S : Fin k → CuspidalOperatorRealization F r}
    (D : ∀ i, CuspidalSpectralPresentation.{u, uV} (S i)) : Prop :=
  letI : ValuativeRel (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).valuativeRel
  haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
    (v.adicCompletion F) (r + 1)
  haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F]
      (v.adicCompletion F ⊗[F] E) :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
      (P.localComponent w.1).Space :=
    (P.localComponent w.1).representation.comp
      (Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
          (finiteTensorMap v).toRingHom))
  ∃ (hπ : ∀ i, Langlands.IsAdmissible ((D i).localComponent v).representation)
    (hP : Langlands.IsAdmissible PiV) (A : SigmaIntertwiner σv (r + 1) PiV)
    (a : Fin k → ℂ),
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) :=
        borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
      ∃ (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion F)))
        (_ : μF.IsHaarMeasure)
        (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
        (_ : μE.IsHaarMeasure),
      ∀ (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
        (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F))),
        AreConcordant σv l μF μE φ f →
        IsSigmaRegularSupported σv l
          (φ : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) → ℂ) →
        IsRegularSupported (f : GeneralLinear (r + 1) (v.adicCompletion F) → ℂ) →
        (∀ g : GeneralLinear (r + 1) (v.adicCompletion F), f g ≠ 0 →
          GeneralLinear.determinant g ∈
            (Units.map (Algebra.norm (v.adicCompletion F) :
              (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F)).range) →
          twistedDistribution μE PiV hP A.toLinearMap φ =
            ∑ i, a i *
              Character.distribution μF ((D i).localComponent v).representation (hπ i) f

/-- **The spectral comparison for upper cusps trivial on the split centre.** The statement
`CyclicStableCuspidalSpectralComparisonStatement` for number fields in a common universe, with
the additional hypothesis that the upper cusp `T` is trivial on its split centre. -/
def CyclicStableCuspidalSpectralComparisonOnSplitCentre : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l →
    (∀ u : NumberField.InfinitePlace F, IsCyclicShiftSplit F E u.Completion σ l) →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
    ∀ (v₁ v₂ : Langlands.Global.FinitePlace F), v₁ ≠ v₂ →
      IsCyclicShiftSplit F E (v₁.adicCompletion F) σ l →
      IsCyclicShiftSplit F E (v₂.adicCompletion F) σ l →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      CuspidalPairPoles.IsTrivialOnSplitCentre T →
      T.isoClass.IsGaloisStable σ →
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) →
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) →
      (P.localComponent w.1).IsIrreducible → (P.localComponent w.1).IsAdmissible →
    ∃ (k : ℕ) (S : Fin k → CuspidalOperatorRealization F r)
      (D : ∀ i, CuspidalSpectralPresentation.{u, uV} (S i)),
      (∀ i, ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (S i) ∧
        CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf.{u, u, uV, uW}
          T.isoClass (S i).isoClass ∧
        ((D i).localComponent v).IsIrreducible ∧ ((D i).localComponent v).IsAdmissible) ∧
      CyclicStableLocalComparison σ l v w P D

/-! ## Norm pullbacks of norm powers -/

/-- The norm pullback of `‖·‖^s` is `‖·‖^s` of the extension field. -/
theorem normComp_normPower {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (s : ℂ) :
    (HeckeCharacter.normPower K s).normComp (L := L) = HeckeCharacter.normPower L s := by
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  apply Units.ext
  change (HeckeCharacter.normPower K s (ideleClassNorm (K := K) (QuotientGroup.mk x)) : ℂ) =
    (HeckeCharacter.normPower L s (ideleClassMap L x) : ℂ)
  rw [ideleClassNorm_mk]
  change (HeckeCharacter.normPower K s (ideleClassMap K (ideleNorm (K := K) x)) : ℂ) = _
  rw [HeckeCharacter.normPower_apply, HeckeCharacter.normPower_apply,
    IdeleAbsoluteValue.ideleClass_class, IdeleAbsoluteValue.ideleClass_class,
    AdelicFunctoriality.full_ideleNorm]

/-- The norm pullback of an inverse character is the inverse of the norm pullback. -/
theorem normComp_inv {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] (χ : HeckeCharacter K) :
    (χ⁻¹).normComp (L := L) = (χ.normComp (L := L))⁻¹ := rfl

/-! ## Removing the twist from the local comparison -/

section Untwist

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

/-- The norm on the completed tensor algebra is the single local field norm when exactly
one place lies above the base place. -/
private theorem uniquePlaceComponent_norm_det {n : ℕ} {v : Langlands.Global.FinitePlace F}
    (w : FinitePlacesAbove E v)
    (hw : ∀ q : FinitePlacesAbove E v, q = w) (g : GeneralLinear n (v.adicCompletion F ⊗[F] E)) :
    FiniteExtension.localUnitNorm v w.1 (GeneralLinear.determinant
        (Matrix.GeneralLinearGroup.map
          ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
            (finiteTensorMap v).toRingHom) g)) =
      Units.map (Algebra.norm (v.adicCompletion F) :
        (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F) (GeneralLinear.determinant g) := by
  classical
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.map_det]
  let x : v.adicCompletion F ⊗[F] E := GeneralLinear.determinant g
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := E) v) ((completedTensorComparison F E).1 v)
  change Algebra.norm (v.adicCompletion F) (e x w) = Algebra.norm (v.adicCompletion F) x
  rw [← Algebra.norm_eq_of_algEquiv e x, norm_pi]
  rw [Finset.prod_eq_single_of_mem w (Finset.mem_univ w)
    (fun q _ hq => (hq (hw q)).elim)]

private theorem continuous_tensorComponent_map (n : ℕ) {v : Langlands.Global.FinitePlace F}
    (w : FinitePlacesAbove E v) [TopologicalSpace (v.adicCompletion F ⊗[F] E)]
    [IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)] :
    Continuous (Matrix.GeneralLinearGroup.map (n := Fin n)
      ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
        (finiteTensorMap v).toRingHom)) := by
  let e := (Pi.evalAlgHom (v.adicCompletion F)
    (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v)
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  exact he.generalLinearGroup_map

variable [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)] {r : ℕ}

/-- The local component of a twisted presentation is the algebraic twist of the original
local component, on its original carrier. -/
private def presentationLocalTwistEquiv {K : Type u} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {A : CuspidalOperatorRealization K r}
    (D : CuspidalSpectralPresentation.{u, uX} A) (χ : HeckeCharacter K)
    (v : Langlands.Global.FinitePlace K) :
    ((D.heckeDeterminantTwist χ).localComponent v).representation.Equiv
      (twist (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom (D.localComponent v).representation) :=
  (D.heckeDeterminantTwistLocalComponentEquiv χ v).trans
    ((D.localComponent v).heckeDeterminantTwistRepresentationEquiv χ).symm

set_option maxHeartbeats 4000000 in
set_option linter.style.haveILetI false in
/-- A local comparison for the twists of `P` by `χ ∘ N ∘ det` gives the local comparison for
`P` and the untwisted family `D i ⊗ χ⁻¹`. -/
theorem CyclicStableLocalComparison.of_heckeDeterminantTwist {σ : E ≃ₐ[F] E} {l : ℕ}
    (hcyc : IsCyclicAlgebra σ l) {v : Langlands.Global.FinitePlace F}
    (w : FinitePlacesAbove E v) (hw : ∀ q : FinitePlacesAbove E v, q = w)
    {T : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{u, uW} T)
    {k : ℕ} {S : Fin k → CuspidalOperatorRealization F r}
    (D : ∀ i, CuspidalSpectralPresentation.{u, uV} (S i)) (χ : HeckeCharacter F)
    (h : CyclicStableLocalComparison σ l v w (P.heckeDeterminantTwist (χ.normComp (L := E))) D) :
    CyclicStableLocalComparison σ l v w P (fun i => (D i).heckeDeterminantTwist χ⁻¹) := by
  letI : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion F) (r + 1)
  haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  let ω := (χ.finiteComponent v).toMonoidHom
  let χF := ω.comp (GeneralLinear.determinant (n := r + 1))
  let χE := (ω.comp (Units.map (Algebra.norm (v.adicCompletion F) :
    (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F))).comp
      (GeneralLinear.determinant (n := r + 1))
  have hF_eq : (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom = χF :=
    MonoidHom.ext (χ.finiteLocalDeterminant_eq_finiteComponent_det (r + 1) v)
  have hFinv_eq : ((χ⁻¹).finiteLocalDeterminant (r + 1) v).toMonoidHom = χF⁻¹ := by
    apply MonoidHom.ext
    intro g
    change (χ⁻¹).finiteLocalDeterminant (r + 1) v g = (χF g)⁻¹
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
      HeckeCharacter.finiteComponent_inv]
    rfl
  have hE_eq : ((χ.normComp (L := E)).finiteLocalDeterminant (r + 1) w.1).toMonoidHom.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom)) = χE := by
    apply MonoidHom.ext
    intro g
    change (χ.normComp (L := E)).finiteLocalDeterminant (r + 1) w.1 ((Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom)) g) =
      χ.finiteComponent v (Units.map (Algebra.norm (v.adicCompletion F))
        (GeneralLinear.determinant g))
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
      HeckeCharacter.normComp_finiteComponent χ v w,
      uniquePlaceComponent_norm_det w hw g]
  have hF : IsOpen (χF.ker : Set (GeneralLinear (r + 1) (v.adicCompletion F))) := by
    rw [← hF_eq]
    exact χ.finiteLocalHeckeDeterminant_isOpen_ker (r + 1) v
  have hE : IsOpen (χE.ker : Set (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) := by
    rw [← hE_eq]
    exact ((χ.normComp (L := E)).finiteLocalHeckeDeterminant_isOpen_ker (r + 1) w.1).preimage
      (continuous_tensorComponent_map (r + 1) w)
  let eE₀ := presentationLocalTwistEquiv P (χ.normComp (L := E)) w.1
  have eE : Representation.Equiv
      (((P.heckeDeterminantTwist (χ.normComp (L := E))).localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom)))
      (twist χE ((P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom)))) := by
    rw [← hE_eq, ← twist_comp _ (P.localComponent w.1).representation]
    exact Representation.Equiv.mk eE₀.toLinearEquiv
      (fun g => eE₀.toIntertwiningMap.isIntertwining' ((Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom)) g))
  have eF : ∀ i, (((D i).localComponent v).representation).Equiv
      (twist χF (((D i).heckeDeterminantTwist χ⁻¹).localComponent v).representation) := by
    intro i
    have e1 : ((((D i).heckeDeterminantTwist χ⁻¹).localComponent v).representation).Equiv
        (twist χF⁻¹ ((D i).localComponent v).representation) := by
      rw [← hFinv_eq]
      exact presentationLocalTwistEquiv (D i) χ⁻¹ v
    have e2 := twistEquiv χF e1
    rw [twist_twist_inv] at e2
    exact e2.symm
  have hcyc' := cyclicAlgebraBaseChange F E (v.adicCompletion F) σ l hcyc
  unfold CyclicStableLocalComparison at h ⊢
  dsimp only
  refine h.elim fun hπ' h => ?_
  refine h.elim fun hP' h => ?_
  refine h.elim fun A' h => ?_
  refine h.elim fun a hrest => ?_
  have hπ : ∀ i, Langlands.IsAdmissible
      (((D i).heckeDeterminantTwist χ⁻¹).localComponent v).representation :=
    fun i => ((D i).heckeDeterminantTwist_localComponent_isAdmissible_iff χ⁻¹ v).mpr (hπ' i)
  have hτχ : Langlands.IsAdmissible (twist χE ((P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom)))) := (Langlands.isAdmissible_iff_of_equiv eE).mp hP'
  have hP : Langlands.IsAdmissible ((P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom))) := (isAdmissible_twist_iff χE ((P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom))) hE).mp hτχ
  have hπχ : ∀ i, Langlands.IsAdmissible
      (twist χF (((D i).heckeDeterminantTwist χ⁻¹).localComponent v).representation) :=
    fun i => (Langlands.isAdmissible_iff_of_equiv (eF i)).mp (hπ' i)
  letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
  haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
  letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
  haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
  refine hrest.elim fun μF h => ?_
  refine h.elim fun hμF h => ?_
  refine h.elim fun μE h => ?_
  refine h.elim fun hμE hid => ?_
  refine (regularTraceSumDeterminantUntwist.{u, u, u, u, 0} (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1) l (Algebra.TensorProduct.congr AlgEquiv.refl σ : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E)) hcyc' (Fin k)
    (fun i => (((D i).heckeDeterminantTwist χ⁻¹).localComponent v).Space)
    (P.localComponent w.1).Space
    (fun i => (((D i).heckeDeterminantTwist χ⁻¹).localComponent v).representation) ((P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp (finiteTensorMap v).toRingHom))) hπ hP ω
    hF hE hπχ hτχ (A'.transport eE) a μF μE (fun x => by
      rw [SigmaIntertwiner.transport_toLinearMap,
        twistedDistribution_eq_of_equivalent μE hP' hτχ eE A'.toLinearMap,
        hid x.val.1 x.val.2 x.property.1 x.property.2.1 x.property.2.2.1 x.property.2.2.2]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrArg (fun T => a j * T x.val.2)
        (Character.distribution_eq_of_equiv μF (hπ' j) (hπχ j) (eF j)))).elim fun A hA => ?_
  exact ⟨hπ, hP, A, a, μF, hμF, μE, hμE, fun φ f hc hφ hf hdet => hA ⟨⟨φ, f⟩, hc, hφ, hf, hdet⟩⟩

end Untwist

/-! ## The reduction -/

/-- Twisting by `ν` and then by `ν⁻¹` returns the original cuspidal realization. -/
theorem heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal {K : Type u} [Field K]
    [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
    (T : CuspidalOperatorRealization K r) (ν : HeckeCharacter K) :
    (T.heckeDeterminantTwist ν).heckeDeterminantTwist ν⁻¹ = T := by
  obtain ⟨R, hi, hc⟩ := T
  show CuspidalOperatorRealization.mk ((R.heckeDeterminantTwist ν).heckeDeterminantTwist ν⁻¹) _ _ =
    CuspidalOperatorRealization.mk R hi hc
  congr 1
  exact OperatorRealization.heckeDeterminantTwist_heckeDeterminantTwist_inv R ν

/-- A unitary character times an inverse power of a unitary character is unitary. -/
theorem norm_inv_pow_mul_apply {G : Type*} [Group G] [TopologicalSpace G]
    (χ ω : G →ₜ* ℂˣ) (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) (hω : ∀ x, ‖(ω x : ℂ)‖ = 1) (n : ℕ)
    (x : G) : ‖((χ⁻¹ ^ n * ω) x : ℂ)‖ = 1 := by
  rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply]
  change ‖((((χ x)⁻¹) ^ n * ω x : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, norm_mul, norm_pow,
    norm_inv, hχ, hω, inv_one, one_pow, one_mul]

/-- The split-centre version implies the full comparison for number fields in a common
universe. -/
def CyclicStableCuspidalSpectralComparisonSplitCentreReductionStatement : Prop :=
  CyclicStableCuspidalSpectralComparisonOnSplitCentre.{u, uV, uW} →
    CyclicStableCuspidalSpectralComparisonStatement.{u, u, uV, uW}

set_option maxHeartbeats 4000000 in
/-- Proof of `CyclicStableCuspidalSpectralComparisonSplitCentreReductionStatement`: normalize
the upper cusp by a unitary norm-power twist, apply the split-centre version, and untwist the
lower family and the local comparison. -/
theorem cyclicStableCuspidalSpectralComparison_of_splitCentre :
    CyclicStableCuspidalSpectralComparisonSplitCentreReductionStatement.{u, uV, uW} := by
  intro H F E _ _ _ _ _ _ _ σ l hσ hinf v w hw v₁ v₂ hne h₁ h₂ r T P hT hst hsc₁ hsc₂ hPi hPa
  refine (Langlands.Automorphic.cuspidalGaloisStableSplitCentreTwist.{u, u} F E σ r T hT
    hst).elim fun t ht => ?_
  let χ := HeckeCharacter.normPower F ((t : ℂ) * Complex.I)
  have hχ : χ.normComp (L := E) = HeckeCharacter.normPower E ((t : ℂ) * Complex.I) :=
    normComp_normPower _
  have hχu : ∀ x, ‖(χ x : ℂ)‖ = 1 := NormPowerTwist.norm_normPower_ofReal_mul_I t
  have hsplit : CuspidalPairPoles.IsTrivialOnSplitCentre
      (T.heckeDeterminantTwist (χ.normComp (L := E))) := by
    rw [hχ]
    exact ht.2.1
  have hst' : (T.heckeDeterminantTwist (χ.normComp (L := E))).isoClass.IsGaloisStable σ := by
    rw [hχ]
    exact ht.2.2
  have hT' := cuspidalSplitCentreUnitaryCentralCharacter E r _ hsplit
  have hsc₁' : ∀ w₁ : FinitePlacesAbove E v₁,
      ((P.heckeDeterminantTwist (χ.normComp (L := E))).localComponent w₁.1).IsSupercuspidal :=
    fun w₁ => heckeDeterminantTwistSupercuspidal E T P _ w₁.1 (hsc₁ w₁)
  have hsc₂' : ∀ w₂ : FinitePlacesAbove E v₂,
      ((P.heckeDeterminantTwist (χ.normComp (L := E))).localComponent w₂.1).IsSupercuspidal :=
    fun w₂ => heckeDeterminantTwistSupercuspidal E T P _ w₂.1 (hsc₂ w₂)
  have hPi' := (P.heckeDeterminantTwist_localComponent_isIrreducible_iff
    (χ.normComp (L := E)) w.1).mpr hPi
  have hPa' := (P.heckeDeterminantTwist_localComponent_isAdmissible_iff
    (χ.normComp (L := E)) w.1).mpr hPa
  have hres := H F E σ l hσ hinf v w hw v₁ v₂ hne h₁ h₂ r
    (T.heckeDeterminantTwist (χ.normComp (L := E))) (P.heckeDeterminantTwist (χ.normComp (L := E)))
    hT' hsplit hst' hsc₁' hsc₂' hPi' hPa'
  refine hres.elim fun k h => ?_
  refine h.elim fun S' h => ?_
  refine h.elim fun D' h => ?_
  refine h.elim fun hglob hloc => ?_
  have hTT : ((T.heckeDeterminantTwist (χ.normComp (L := E))).heckeDeterminantTwist
      (χ⁻¹.normComp (L := E))).isoClass = T.isoClass := by
    rw [normComp_inv, heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal]
  refine ⟨k, fun i => (S' i).heckeDeterminantTwist χ⁻¹, fun i => (D' i).heckeDeterminantTwist χ⁻¹,
    fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨ω, hωu, hω⟩ := (hglob i).1
    refine ⟨χ⁻¹ ^ (r + 1) * ω, norm_inv_pow_mul_apply χ ω hχu hωu (r + 1), ?_⟩
    change ((S' i).realization.heckeDeterminantTwist _).toFiniteRealization.HasCentralCharacter _
    rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
    exact (S' i).realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter _ ω hω
  · have hw' := CuspidalOperatorRealization.heckeDeterminantTwist_isWeakBaseChangeOf
      (T := T.heckeDeterminantTwist (χ.normComp (L := E))) (S := S' i) χ⁻¹ (hglob i).2.1
    rw [hTT] at hw'
    exact hw'
  · exact ((D' i).heckeDeterminantTwist_localComponent_isIrreducible_iff χ⁻¹ v).mpr (hglob i).2.2.1
  · exact ((D' i).heckeDeterminantTwist_localComponent_isAdmissible_iff χ⁻¹ v).mpr (hglob i).2.2.2
  · exact CyclicStableLocalComparison.of_heckeDeterminantTwist hσ w hw P D' χ hloc

end Langlands.TraceFormula
