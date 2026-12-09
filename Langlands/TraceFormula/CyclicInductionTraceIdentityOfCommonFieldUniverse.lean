import Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.Representation.Clifford.Classes
import Langlands.TraceFormula.CyclicInductionTraceIdentityArithmeticComap

/-! # Cyclic induction trace identity over independent field universes -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

universe uF uE uL uV uW

open Langlands.Automorphic Langlands.BaseChange
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

private theorem isUnramifiedAtInfinitePlaces_transport
    {F E L : Type*} [Field F] [Field E] [Field L] [Algebra F E] [Algebra F L]
    [IsUnramifiedAtInfinitePlaces F E] (e : E ≃ₐ[F] L) :
    IsUnramifiedAtInfinitePlaces F L :=
  ⟨fun w => by
    have h := (NumberField.InfinitePlace.isUnramified F (w.comap (e : E →+* L))).comap_algHom
      (e.symm : L →ₐ[F] E)
    have hcomp : (e : E →+* L).comp ((e.symm : L →ₐ[F] E) : L →+* E) = RingHom.id L :=
      RingHom.ext fun x => e.apply_symm_apply x
    rw [← NumberField.InfinitePlace.comap_comp, hcomp] at h
    exact h⟩

private theorem irreducibleAdmissible_transport
    {G H V W : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ H W}
    (c : G ≃ₜ* H) (B : ρ.Equiv (ρ'.comp c.toMonoidHom))
    (hi : ρ.IsIrreducible) (ha : IsAdmissible ρ) : ρ'.IsIrreducible ∧ IsAdmissible ρ' :=
  ⟨(isIrreducible_comp_continuousMulEquiv_iff ρ' c).mp ((isIrreducible_iff_of_equiv B).mp hi),
    (isAdmissible_comp_continuousMulEquiv_iff ρ' c).mp ((isAdmissible_iff_of_equiv B).mp ha)⟩

private theorem localClass_ne_arithmeticComap
    {E : Type uE} {L : Type uL} [Field E] [NumberField E] [Field L] [NumberField L]
    [CompactSpace (AdeleQuotient E)] [CompactSpace (AdeleQuotient L)]
    {m : ℕ} {S T : CuspidalOperatorRealization E m}
    (Q : CuspidalSpectralPresentation.{uE, uW} S) (P : CuspidalSpectralPresentation.{uE, uW} T)
    (e : E ≃+* L) (q : FinitePlace L)
    (hne : (Q.localComponent (finitePlaceEquiv e q)).isoClass ≠
      (P.localComponent (finitePlaceEquiv e q)).isoClass) :
    ((Q.arithmeticComap e.symm).localComponent q).isoClass ≠
      ((P.arithmeticComap e.symm).localComponent q).isoClass := by
  intro h
  obtain ⟨B⟩ := (LocalRealization.isoClass_eq_iff _ _).mp h
  let c := localEquiv (m + 1) e q
  let BQ := Q.arithmeticComapLocalComponentEquiv e.symm e (RingEquiv.symm_symm e).symm q
  let BP := P.arithmeticComapLocalComponentEquiv e.symm e (RingEquiv.symm_symm e).symm q
  apply hne
  apply (LocalRealization.isoClass_eq_iff _ _).mpr
  with_reducible_and_instances
    exact ⟨(BQ.trans (Langlands.Clifford.equivComp B c.toMonoidHom)).trans BP.symm⟩

private theorem traceIdentity_changePlace
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    [Module.Finite F E] [IsGalois F E] (σ : E ≃ₐ[F] E) (l : ℕ) (v : FinitePlace F)
    {w w' : FinitePlacesAbove E v} (hw : ∀ z, z = w) (hw' : ∀ z, z = w')
    {m r : ℕ} (hr : r + 1 = (m + 1) * l) {T : CuspidalOperatorRealization E m}
    (P : CuspidalSpectralPresentation.{uE, uW} T)
    (h : HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v w hw hr P) :
    HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v w' hw' hr P := by
  cases hw w'
  exact h

/-- The trace identity over a common field universe and its local premises imply the
identity over independent field universes. -/
abbrev CyclicInductionTraceIdentityOfCommonFieldUniverseStatement : Prop :=
  CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uF, uV, uW} →
  CyclicInductionFundamentalLemmaStatement.{uF, uF} →
  CyclicInductionSupercuspidalCuspFormMatchingStatement.{uF, uF, uF} →
  CyclicInductionGenericUnitaryNonvanishingLiftStatement.{uF, uF, uF, uF} →
  CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW}

set_option maxHeartbeats 2000000 in
/-- Use a copy of the upper field in the universe of the lower field. -/
theorem cyclicInductionTraceIdentity_of_commonFieldUniverse :
    CyclicInductionTraceIdentityOfCommonFieldUniverseStatement.{uF, uE, uV, uW} := by
  classical
  intro hCommon hFL hCM hNV _ _ _ F E _ _ _ _ _ _ _ _ σ l hl hcyc v₀ w₀ hw₀ v₁ w₁ hne hw₁
    m T P hunit hsc hconj r hr P₁ hirr hadm
  have : Module.Finite F E := hcyc.1
  have : IsGalois F E := (IsCyclicAlgebra.isGalois_and_zpowers hcyc).1
  obtain ⟨L, _, _, ⟨e⟩⟩ := HeckeCharacter.exists_algEquiv_baseUniverse F E
  have : NumberField L := NumberField.of_ringEquiv (K := E) (L := L) e.toRingEquiv
  have : CompactSpace (AdeleQuotient L) := adeleQuotientCompact L
  have : IsUnramifiedAtInfinitePlaces F L := isUnramifiedAtInfinitePlaces_transport e
  let σ' := e.autCongr σ
  have hc : IsCyclicAlgebra σ' l := by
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
  have : Module.Finite F L := hc.1
  have : IsGalois F L := (IsCyclicAlgebra.isGalois_and_zpowers hc).1
  let q₀ := finitePlacesAboveCongr e v₀ w₀
  let q₁ := finitePlacesAboveCongr e v₁ w₁
  have hq₀ (z : FinitePlacesAbove L v₀) : z = q₀ :=
    ((finitePlacesAboveCongr e v₀).apply_symm_apply z).symm.trans
      (congrArg (finitePlacesAboveCongr e v₀) (hw₀ ((finitePlacesAboveCongr e v₀).symm z)))
  have hq₁ (z : FinitePlacesAbove L v₁) : z = q₁ :=
    ((finitePlacesAboveCongr e v₁).apply_symm_apply z).symm.trans
      (congrArg (finitePlacesAboveCongr e v₁) (hw₁ ((finitePlacesAboveCongr e v₁).symm z)))
  have hp₀ : finitePlaceEquiv e.toRingEquiv q₀.1 = w₀.1 :=
    congrArg Subtype.val ((finitePlacesAboveCongr e v₀).symm_apply_apply w₀)
  have hp₁ : finitePlaceEquiv e.toRingEquiv q₁.1 = w₁.1 :=
    congrArg Subtype.val ((finitePlacesAboveCongr e v₁).symm_apply_apply w₁)
  let T' := T.arithmeticComap e.toRingEquiv.symm
  let P' : CuspidalSpectralPresentation.{uF, uW} T' := P.arithmeticComap e.toRingEquiv.symm
  let P₁' : CuspidalSpectralPresentation.{uF, uW} T' := P₁.arithmeticComap e.toRingEquiv.symm
  have hunit' : HasUnitaryCentralCharacter T' :=
    arithmeticComapUnitaryCentralCharacter L E e.toRingEquiv.symm m T hunit
  have hsc' : (P'.localComponent q₀.1).IsSupercuspidal := by
    apply (P.arithmeticComap_localComponent_isSupercuspidal_iff e.toRingEquiv.symm q₀.1).mpr
    rw [RingEquiv.symm_symm]
    exact hp₀.symm ▸ hsc
  have hconj' (i : ℕ) (hi₀ : 0 < i) (hi : i < l) :
      ∃ (U : CuspidalOperatorRealization L m) (Q : CuspidalSpectralPresentation.{uF, uW} U),
        T'.isoClass.IsGaloisConjugate (σ' ^ i) U.isoClass ∧
          (Q.localComponent q₀.1).IsSupercuspidal ∧
          (Q.localComponent q₀.1).isoClass ≠ (P'.localComponent q₀.1).isoClass := by
    obtain ⟨U, Q, hTU, hQ, hQP⟩ := hconj i hi₀ hi
    let U' := U.arithmeticComap e.toRingEquiv.symm
    let Q' := Q.arithmeticComap e.toRingEquiv.symm
    have hQ' : (Q'.localComponent q₀.1).IsSupercuspidal := by
      apply (Q.arithmeticComap_localComponent_isSupercuspidal_iff e.toRingEquiv.symm q₀.1).mpr
      rw [RingEquiv.symm_symm]
      exact hp₀.symm ▸ hQ
    have hneQP : (Q.localComponent (finitePlaceEquiv e.toRingEquiv q₀.1)).isoClass ≠
        (P.localComponent (finitePlaceEquiv e.toRingEquiv q₀.1)).isoClass := hp₀.symm ▸ hQP
    have hQP' : (Q'.localComponent q₀.1).isoClass ≠ (P'.localComponent q₀.1).isoClass :=
      localClass_ne_arithmeticComap Q P e.toRingEquiv q₀.1 hneQP
    have hT := CuspidalOperatorRealization.IsoClass.isArithmeticTransport_arithmeticComap_symm
      e.toRingEquiv T.isoClass
    have hU := CuspidalOperatorRealization.IsoClass.isArithmeticTransport_arithmeticComap_symm
      e.toRingEquiv U.isoClass
    rw [CuspidalOperatorRealization.IsoClass.arithmeticComap_isoClass] at hT hU
    have hAut : (e.toRingEquiv.symm.trans (σ ^ i).toRingEquiv).trans e.toRingEquiv =
        (σ' ^ i).toRingEquiv := by
      change _ = (e.autCongr σ ^ i).toRingEquiv
      rw [← map_pow]
      ext x
      rfl
    have hTU' : T'.isoClass.IsGaloisConjugate (σ' ^ i) U'.isoClass := by
      change T'.isoClass.IsArithmeticTransport (σ' ^ i).toRingEquiv U'.isoClass
      rw [← hAut]
      with_reducible_and_instances exact (hT.symm.trans hTU).trans hU
    exact ⟨U', Q', hTU', hQ', hQP'⟩
  let c := localEquiv (m + 1) e.toRingEquiv q₁.1
  let B := P₁.arithmeticComapLocalComponentEquiv e.toRingEquiv.symm e.toRingEquiv
    (RingEquiv.symm_symm e.toRingEquiv).symm q₁.1
  have hi : (P₁.localComponent (finitePlaceEquiv e.toRingEquiv q₁.1)).IsIrreducible :=
    hp₁.symm ▸ hirr
  have ha : (P₁.localComponent (finitePlaceEquiv e.toRingEquiv q₁.1)).IsAdmissible :=
    hp₁.symm ▸ hadm
  have hLocal : (P₁'.localComponent q₁.1).IsIrreducible ∧ (P₁'.localComponent q₁.1).IsAdmissible := by
    with_reducible_and_instances exact irreducibleAdmissible_transport c B hi ha
  have hTrace : HasCyclicInductionTraceIdentityAt.{uF, uF, uV, uW}
      σ' l v₁ q₁ hq₁ hr P₁' := by
    have result := hCommon hFL hCM hNV F L σ' l hl hc v₀ q₀ hq₀ v₁ q₁ hne hq₁ m T' P'
      hunit' hsc' hconj' r hr P₁' hLocal.1 hLocal.2
    unfold HasCyclicInductionTraceIdentityAt
    with_reducible_and_instances exact result
  have hw (z : FinitePlacesAbove E v₁) : z = (finitePlacesAboveCongr e v₁).symm q₁ :=
    (hw₁ z).trans ((finitePlacesAboveCongr e v₁).symm_apply_apply w₁).symm
  have hPull := HasCyclicInductionTraceIdentityAt.of_upperArithmeticComap e σ l v₁ q₁ hq₁ hw hr P₁ hTrace
  change HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v₁ w₁ hw₁ hr P₁
  exact traceIdentity_changePlace σ l v₁ hw hw₁ hr P₁ hPull

end Langlands.TraceFormula
