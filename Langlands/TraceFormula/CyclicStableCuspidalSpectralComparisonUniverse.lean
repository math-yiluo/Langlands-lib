import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.BaseChange.RegularNormTraceTransport

/-! # Independent field universes in the stable cuspidal spectral comparison -/

noncomputable section

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory Langlands.Automorphic Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport
open Langlands.HarmonicAnalysis Langlands.Unramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

universe uF uE uE' uV uW

local instance stableUniverseRationalGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance stableUniverseContinuousGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance stableUniverseSmoothGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance stableUniverseFormsGroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance stableUniverseSpaceGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : Langlands.Global.FinitePlace F} (D : LocalRealization F n v) :
    AddCommGroup D.Space := Submodule.addCommGroup _

section Splitting

variable {F : Type uF} {E : Type uE} {E' : Type uE'} [Field F] [Field E] [Field E']
  [Algebra F E] [Algebra F E']
  (e : E ≃ₐ[F] E') (σ : E ≃ₐ[F] E) (A : Type*) [CommRing A] [Algebra F A]

private theorem tensorCongr_autCongr_apply (x : A ⊗[F] E) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ x) =
      Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (e.autCongr σ)
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.autCongr_apply]
    congr 1
    change e (σ y) = e (σ (e.symm (e y)))
    rw [AlgEquiv.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem isCyclicShiftSplit_of_algEquiv {l : ℕ}
    (h : IsCyclicShiftSplit F E A σ l) : IsCyclicShiftSplit F E' A (e.autCongr σ) l := by
  obtain ⟨c, hc⟩ := h
  let ε := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e
  refine ⟨ε.symm.trans c, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := ε.surjective y
  change c (ε.symm (Algebra.TensorProduct.congr AlgEquiv.refl (e.autCongr σ) (ε x))) =
    fun i => c (ε.symm (ε x)) (finRotate l i)
  rw [← tensorCongr_autCongr_apply e σ A x, ε.symm_apply_apply, ε.symm_apply_apply, hc]

end Splitting

section LocalConclusion

variable {F : Type uF} {E : Type uE} {E' : Type uE'} [Field F] [NumberField F]
  [Field E] [NumberField E] [Field E'] [NumberField E'] [Algebra F E] [Algebra F E']
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  [CompactSpace (AdeleQuotient E')]

private abbrev stableLocalTrace (σ : E ≃ₐ[F] E) (l : ℕ)
    (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v)
    {r k : ℕ} {T : CuspidalOperatorRealization E r} {S : Fin k → CuspidalOperatorRealization F r}
    (P : CuspidalSpectralPresentation.{uE, uW} T)
    (D : ∀ i, CuspidalSpectralPresentation.{uF, uV} (S i)) : Prop :=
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
    (P.localComponent w.1).representation.comp (tensorComponentMap (r + 1) v w)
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

set_option maxHeartbeats 800000 in
private theorem stableLocalTrace_of_arithmeticComap (e : E ≃ₐ[F] E')
    (σ : E ≃ₐ[F] E) (l : ℕ) (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v)
    (q : FinitePlacesAbove E' v) (hq : finitePlaceEquiv e.toRingEquiv q.1 = w.1)
    {r k : ℕ} {T : CuspidalOperatorRealization E r} {S : Fin k → CuspidalOperatorRealization F r}
    (P : CuspidalSpectralPresentation.{uE, uW} T)
    (D : ∀ i, CuspidalSpectralPresentation.{uF, uV} (S i))
    (h : stableLocalTrace (e.autCongr σ) l v q (P.arithmeticComap e.toRingEquiv.symm) D) :
    stableLocalTrace σ l v w P D := by
  obtain ⟨p, hp⟩ := w
  change finitePlaceEquiv e.toRingEquiv q.1 = p at hq
  subst p
  let P' := P.arithmeticComap e.toRingEquiv.symm
  let σ' := e.autCongr σ
  let w₀ : FinitePlacesAbove E v := ⟨finitePlaceEquiv e.toRingEquiv q.1, hp⟩
  let c := localEquiv (r + 1) e.toRingEquiv q.1
  let B₀ := P.arithmeticComapLocalComponentEquiv e.toRingEquiv.symm e.toRingEquiv
    (RingEquiv.symm_symm _).symm q.1
  obtain ⟨hπ, hP', A', a, μF, hμF, μE', hμE', hid⟩ := h
  let K := v.adicCompletion F
  let : ValuativeRel K := (CompletionPadic.topologicalData v).valuativeRel
  let : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace (K ⊗[F] E) := moduleTopology K (K ⊗[F] E)
  let : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  let : IsTopologicalRing (K ⊗[F] E) := IsModuleTopology.isTopologicalRing K _
  let : TopologicalSpace (K ⊗[F] E') := moduleTopology K (K ⊗[F] E')
  let : IsModuleTopology K (K ⊗[F] E') := ⟨rfl⟩
  let : IsTopologicalRing (K ⊗[F] E') := IsModuleTopology.isTopologicalRing K _
  let := LocalFieldTopology.generalLinear_t2Space K (r + 1)
  let := LocalFieldTopology.generalLinear_locallyCompactSpace K (r + 1)
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace K (r + 1)
  let := generalLinear_t2Space_of_finite K (K ⊗[F] E) (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite K (K ⊗[F] E) (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite K (K ⊗[F] E) (r + 1)
  let := generalLinear_t2Space_of_finite K (K ⊗[F] E') (r + 1)
  let := generalLinear_locallyCompactSpace_of_finite K (K ⊗[F] E') (r + 1)
  let := generalLinear_totallyDisconnectedSpace_of_finite K (K ⊗[F] E') (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) K) := borel _
  let : BorelSpace (GeneralLinear (r + 1) K) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) (K ⊗[F] E)) := borel _
  let : BorelSpace (GeneralLinear (r + 1) (K ⊗[F] E)) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) (K ⊗[F] E')) := borel _
  let : BorelSpace (GeneralLinear (r + 1) (K ⊗[F] E')) := ⟨rfl⟩
  let : μF.IsHaarMeasure := hμF
  let : μE'.IsHaarMeasure := hμE'
  let σv : (K ⊗[F] E) ≃ₐ[K] (K ⊗[F] E) := Algebra.TensorProduct.congr AlgEquiv.refl σ
  let σv' : (K ⊗[F] E') ≃ₐ[K] (K ⊗[F] E') := Algebra.TensorProduct.congr AlgEquiv.refl σ'
  let ε : (K ⊗[F] E) ≃ₐ[K] (K ⊗[F] E') := Algebra.TensorProduct.congr AlgEquiv.refl e
  have hε : Continuous ε := IsModuleTopology.continuous_of_linearMap ε.toLinearEquiv.toLinearMap
  have hε' : Continuous ε.symm :=
    IsModuleTopology.continuous_of_linearMap ε.symm.toLinearEquiv.toLinearMap
  let κ := generalLinearRingEquiv (n := r + 1) ε.toRingEquiv hε hε'
  let μE := μE'.map κ.symm
  let : μE.IsHaarMeasure := κ.symm.isHaarMeasure_map μE'
  let ψ := tensorComponentMap (r + 1) v w₀
  let ψ' := tensorComponentMap (r + 1) v q
  let ρ := (P.localComponent w₀.1).representation
  let ρ' := (P'.localComponent q.1).representation
  let τ := ρ.comp ψ
  let τ' := ρ'.comp ψ'
  have hident (g : GeneralLinear (r + 1) (K ⊗[F] E)) :
      c.toMonoidHom (ψ g) = ψ' (κ g) := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact finiteTensorMap_congr_apply e v q w₀.2 (g i j)
  let R (f : SchwartzBruhat (GeneralLinear (r + 1) K)) :=
    ∑ i, a i * Character.distribution μF ((D i).localComponent v).representation (hπ i) f
  have hSource : HasRegularNormTraceIdentity σv' l τ' μF μE' R := by
    unfold HasRegularNormTraceIdentity
    with_reducible_and_instances exact ⟨hP', A', hid⟩
  have hTarget : HasRegularNormTraceIdentity σv l τ μF μE R := by
    with_reducible_and_instances exact (hSource.of_comp_algEquiv
      (σ := σv) (σ' := σv') ε hε hε' (tensorCongr_autCongr_apply e σ K)
      (continuous_algebraMap _ _) (continuous_algebraMap _ _) ρ ρ' B₀ ψ ψ' hident μF μE' R)
  obtain ⟨hP, A, htrace⟩ := hTarget
  with_reducible_and_instances exact ⟨hπ, hP, A, a, μF, hμF, μE, inferInstance, htrace⟩

end LocalConclusion

private theorem irreducibleAdmissible_of_equiv_comp
    {G H V W : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ H W}
    (c : G ≃ₜ* H) (B : ρ.Equiv (ρ'.comp c.toMonoidHom))
    (hi : ρ.IsIrreducible) (ha : Langlands.IsAdmissible ρ) :
    ρ'.IsIrreducible ∧ Langlands.IsAdmissible ρ' :=
  ⟨(isIrreducible_comp_continuousMulEquiv_iff ρ' c).mp
      ((Langlands.isIrreducible_iff_of_equiv B).mp hi),
    (isAdmissible_comp_continuousMulEquiv_iff ρ' c).mp
      ((Langlands.isAdmissible_iff_of_equiv B).mp ha)⟩

/-- The stable cuspidal spectral comparison over fields in one universe implies it
for independently chosen field universes. -/
def CyclicStableCuspidalSpectralComparisonUniverseReductionStatement : Prop :=
  CyclicStableCuspidalSpectralComparisonStatement.{uF, uF, uV, uW} →
    CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}

set_option maxHeartbeats 900000 in
/-- Replace the extension by an isomorphic field in the base universe, preserving the
split places, the cuspidal data, and the regular trace identity. -/
theorem cyclicStableCuspidalSpectralComparison_of_sameUniverse :
    CyclicStableCuspidalSpectralComparisonUniverseReductionStatement.{uF, uE, uV, uW} := by
  classical
  intro H
  unfold CyclicStableCuspidalSpectralComparisonStatement at H ⊢
  intro F E _ _ _ _ _ _ _ σ l hcyc hinf v w hw v₁ v₂ hne hs₁ hs₂ r T P hunit hstab
    hsc₁ hsc₂ hirr hadm
  have : Module.Finite F E := hcyc.1
  obtain ⟨E', _, _, ⟨e⟩⟩ := HeckeCharacter.exists_algEquiv_baseUniverse F E
  have : NumberField E' := NumberField.of_ringEquiv (K := E) (L := E') e.toRingEquiv
  have : CompactSpace (AdeleQuotient E') := adeleQuotientCompact E'
  let σ' := e.autCongr σ
  have hcyc' : IsCyclicAlgebra σ' l := by
    refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
      e.symm.toLinearEquiv.finrank_eq.trans hcyc.2.1, inferInstance,
      (e.autCongr.orderOf_eq σ).trans hcyc.2.2.2.1, ?_⟩
    intro x hx
    have hfixed : σ (e.symm x) = e.symm x := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hx
    obtain ⟨a, ha⟩ := hcyc.2.2.2.2 _ hfixed
    exact ⟨a, by rw [← e.commutes, ha, e.apply_symm_apply]⟩
  let q : FinitePlacesAbove E' v := ⟨finitePlaceEquiv e.toRingEquiv.symm w.1, by
    have := w.2
    exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e.symm v w.1⟩
  have hq : finitePlaceEquiv e.toRingEquiv q.1 = w.1 := by
    change finitePlaceEquiv e.toRingEquiv (finitePlaceEquiv e.toRingEquiv.symm w.1) = w.1
    rw [finitePlaceEquiv_symm, Equiv.apply_symm_apply]
  let place {p : Langlands.Global.FinitePlace F} (z : FinitePlacesAbove E' p) :
      FinitePlacesAbove E p :=
    ⟨finitePlaceEquiv e.toRingEquiv z.1, by
      have := z.2
      exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e p z.1⟩
  have hq_unique (q' : FinitePlacesAbove E' v) : q' = q := by
    apply Subtype.ext
    apply (finitePlaceEquiv e.toRingEquiv).injective
    exact (congrArg Subtype.val (hw (place q'))).trans hq.symm
  let T' := T.arithmeticComap e.toRingEquiv.symm
  let P' := P.arithmeticComap e.toRingEquiv.symm
  have hunit' := arithmeticComapUnitaryCentralCharacter E' E e.toRingEquiv.symm r T hunit
  have hstab' : T'.isoClass.IsGaloisStable σ' := by
    have hT : CuspidalOperatorRealization.IsoClass.IsArithmeticTransport e.toRingEquiv
        T.isoClass T'.isoClass :=
      CuspidalOperatorRealization.IsoClass.isArithmeticTransport_arithmeticComap_symm _ _
    have hcomp : (e.toRingEquiv.symm.trans σ.toRingEquiv).trans e.toRingEquiv =
        σ'.toRingEquiv := by ext x; rfl
    change CuspidalOperatorRealization.IsoClass.IsArithmeticTransport σ'.toRingEquiv _ _
    rw [← hcomp]
    exact (hT.symm.trans hstab).trans hT
  have hsuper {p : Langlands.Global.FinitePlace F}
      (hs : ∀ z : FinitePlacesAbove E p, (P.localComponent z.1).IsSupercuspidal)
      (z : FinitePlacesAbove E' p) : (P'.localComponent z.1).IsSupercuspidal :=
    (P.arithmeticComap_localComponent_isSupercuspidal_iff e.toRingEquiv.symm z.1).mpr (hs (place z))
  let c := localEquiv (r + 1) e.toRingEquiv q.1
  let w₀ := place q
  let B₀ := P.arithmeticComapLocalComponentEquiv e.toRingEquiv.symm e.toRingEquiv
    (RingEquiv.symm_symm _).symm q.1
  have hi : (P.localComponent w₀.1).IsIrreducible := (hw w₀).symm ▸ hirr
  have ha : (P.localComponent w₀.1).IsAdmissible := (hw w₀).symm ▸ hadm
  have hLocal' : (P'.localComponent q.1).IsIrreducible ∧ (P'.localComponent q.1).IsAdmissible := by
    with_reducible_and_instances exact irreducibleAdmissible_of_equiv_comp c B₀ hi ha
  have hInfinity (u : NumberField.InfinitePlace F) : IsCyclicShiftSplit F E' u.Completion σ' l :=
    isCyclicShiftSplit_of_algEquiv e σ u.Completion (hinf u)
  have hSplit₁ := isCyclicShiftSplit_of_algEquiv e σ _ hs₁
  have hSplit₂ := isCyclicShiftSplit_of_algEquiv e σ _ hs₂
  have hSC₁ := hsuper hsc₁
  have hSC₂ := hsuper hsc₂
  have hPlaces := H F E' σ' l hcyc' hInfinity v q hq_unique v₁ v₂ hne hSplit₁ hSplit₂
  have hPresentation := hPlaces r T' P' hunit' hstab'
  have hAuxiliary := hPresentation hSC₁ hSC₂
  have hi' : (P'.localComponent q.1).IsIrreducible := hLocal'.1
  have ha' : (P'.localComponent q.1).IsAdmissible := hLocal'.2
  have hComparison := (show _ from by with_reducible_and_instances exact (hAuxiliary hi' ha'))
  obtain ⟨k, S, D, hS, hLocal⟩ := hComparison
  refine ⟨k, S, D, ?_, ?_⟩
  · intro i
    obtain ⟨hu, ⟨s, t, hs, ht, hst⟩, hi, ha⟩ := hS i
    have hst' := SpectralSystem.IsArithmeticWeakBaseChangeOf.reindex_of_comm
      (RingEquiv.refl F) e.symm.toRingEquiv (fun x => e.symm.commutes x) hst
    rw [← finitePlaceEquiv_symm, ← finitePlaceEquiv_symm, AlgEquiv.symm_toRingEquiv, RingEquiv.symm_symm,
      RingEquiv.symm_refl] at hst'
    have hs' := Langlands.Automorphic.Unramified.cuspidalSpectralArithmeticComap.{uF, uF, uV}
      F F (RingEquiv.refl F) r (S i).isoClass s hs
    rw [CuspidalOperatorRealization.IsoClass.arithmeticComap_refl] at hs'
    have ht' := Langlands.Automorphic.Unramified.cuspidalSpectralArithmeticComap.{uE, uF, uW}
      E E' e.toRingEquiv r T'.isoClass t ht
    change CuspidalOperatorRealization.IsoClass.HasSpectralSystem
      (T.isoClass.arithmeticComap e.toRingEquiv.symm |>.arithmeticComap e.toRingEquiv)
      (t.reindex (finitePlaceEquiv e.toRingEquiv)) at ht'
    rw [CuspidalOperatorRealization.IsoClass.arithmeticComap_arithmeticComap_symm] at ht'
    refine ⟨hu, ?_, hi, ha⟩
    unfold CuspidalOperatorRealization.IsoClass.IsWeakBaseChangeOf
    with_reducible_and_instances exact ⟨_, _, hs', ht', hst'⟩
  · have hLocal' : stableLocalTrace σ' l v q P' D := by
      unfold stableLocalTrace tensorComponentMap
      with_reducible_and_instances exact hLocal
    have key := (show stableLocalTrace σ l v w P D from by
      with_reducible_and_instances exact (stableLocalTrace_of_arithmeticComap e σ l v w q hq P D hLocal'))
    unfold stableLocalTrace tensorComponentMap at key
    with_reducible_and_instances exact key

end Langlands.TraceFormula
