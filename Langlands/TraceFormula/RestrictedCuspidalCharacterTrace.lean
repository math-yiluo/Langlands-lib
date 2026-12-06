import Langlands.TraceFormula.RestrictedCuspidalCharacterIntertwiners
import Langlands.TraceFormula.RestrictedTensor.UnitCharacterTrace
import Langlands.TraceFormula.RestrictedTensor.AlmostUnramified
import Langlands.Analysis.OperatorTraceIsometry

/-! # The factored character-weighted trace on a fixed cuspidal summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions Langlands.HarmonicAnalysis
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.BaseChange

namespace Langlands.TraceFormula

open Langlands.TraceFormula.RestrictedTensor

universe u

set_option maxRecDepth 5000

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]

set_option hygiene false in
local notation "Places" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "Gv" p => PlaceGroupPoints F G (Sum.inr p)
set_option hygiene false in
local notation "S" => fullAEL2CuspidalSubmodule F G hPD hG T i hi I e hc
set_option hygiene false in
local notation "πc" => fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc

variable [∀ p : Places, MeasurableSpace (Gv p)] [∀ p : Places, BorelSpace (Gv p)]
  [∀ p : Places, LocallyCompactSpace (Gv p)] [∀ p : Places, TotallyDisconnectedSpace (Gv p)]
  (U : ∀ p : Places, OpenSubgroup (Gv p))
  (m : ∀ p : Places, Measure (Gv p)) [∀ p, (m p).IsHaarMeasure]
  (mInf : Measure (InfiniteAdelicGroupPoints F G))
  (ν : Measure (AdelicGroupPoints F G)) [ν.IsHaarMeasure]
  (P : Submodule ℂ S) [CompleteSpace P]
  (C : RestrictedCuspidalTraceFactors F G hPD hG T i hi I e hc U m mInf ν P)
  (ω : AdelicGroupPoints F G →* Circle) (J : S ≃ₗᵢ[ℂ] S)

set_option hygiene false in
local notation "χ" => Circle.toUnits.comp ω
set_option hygiene false in
local notation "ωp" p => ω.comp (ofPlace F G (Sum.inr p))

open scoped Classical in
/-- The factorization uses the same local and archimedean factors as the ordinary trace.
The exceptional set, local intertwining maps and nonzero coefficient are uniform in the test. -/
def RestrictedCuspidalCharacterTraceFactorization : Prop :=
  ∃ (bad : Finset Places) (A : ∀ p, C.V p ≃ₗ[ℂ] C.V p) (c : ℂ),
    C.exceptional ⊆ bad ∧ c ≠ 0 ∧
    (∀ p g x, C.ρ p g (A p x) = ((ωp p) g : ℂ) • A p (C.ρ p g x)) ∧
    (∀ p ∉ bad, ∀ x ∈ fixedVectors (C.ρ p) (U p).toSubgroup, A p x = x) ∧
    ∀ (s : Finset Places), bad ⊆ s →
      ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
        let B := integratedIsometricAction mInf C.σ C.archNorm C.archMeas b hb
        IsTraceClass B →
        ∀ (f : ∀ p : s, SchwartzBruhat (Gv p.1)) (hf : Integrable (restrictedSpectralTest F s U b f) ν),
          let R := fullAEL2CuspidalIntegratedAction F G hPD hG T i hi I e hc ν _ hf
          let RP := P.orthogonalProjectionOnto ∘L
            (R ∘L J.toContinuousLinearEquiv.toContinuousLinearMap) ∘L P.subtypeL
          IsTraceClass (E := P) RP ∧ operatorTrace (E := P) RP = c * operatorTrace (E := C.H) B *
            ∏ p : s, twistedDistribution (m p.1) (C.ρ p.1) (C.admissible p.1) (A p.1).toLinearMap (f p)

open scoped Classical in
set_option maxHeartbeats 3000000 in
omit [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant] in
private theorem factorCharacterTrace [mInf.IsHaarMeasure]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (π : AdelicGroupPoints F G →* (E →L[ℂ] E))
    (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
    (hπirr : IsTopologicallyIrreducible π)
    {V : Places → Type*} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (ρ : ∀ p, Representation ℂ (Gv p) (V p))
    (hadm : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
    (hocc : ∀ p, ∃ j : V p →ₗ[ℂ] E, j ≠ 0 ∧ IsOccurrence π (ofPlace F G (.inr p)) (ρ p) j)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (σ : InfiniteAdelicGroupPoints F G →* (K →L[ℂ] K))
    (hσn : ∀ a x, ‖σ a x‖ = ‖x‖) (hσm : ∀ x, AEStronglyMeasurable (fun a => σ a x) mInf)
    (hσirr : IsTopologicallyIrreducible σ)
    (j : K →L[ℂ] E) (hj : j ≠ 0) (hjcov : ∀ g x, j (σ g x) = π (ofInfinite F G g) (j x))
    (χ₀ : AdelicGroupPoints F G →* ℂˣ) (JP : E ≃ₗᵢ[ℂ] E)
    (hJcov : ∀ a x, π a (JP x) = (χ₀ a : ℂ) • JP (π a x))
    (A : ∀ p, V p ≃ₗ[ℂ] V p)
    (hA : ∀ p g x, ρ p g (A p x) = (χ₀ (ofPlace F G (.inr p) g) : ℂ) • A p (ρ p g x))
    (hopen : ∀ p, IsOpen ((χ₀.comp (ofPlace F G (.inr p))).ker : Set (Gv p)))
    (initial : Finset Places)
    (hTail : ∀ a ∈ compactTail U initial, χ₀ a = 1)
    (hInf : ∀ a, χ₀ (ofInfinite F G a) = 1)
    (hline : ∀ p ∉ initial, m p (U p) = 1 ∧
      Module.finrank ℂ (fixedVectors (ρ p) (U p).toSubgroup) = 1)
    (hAfix : ∀ p ∉ initial, ∀ x ∈ fixedVectors (ρ p) (U p).toSubgroup, A p x = x)
    (hUc : ∀ p, IsCompact (U p : Set (Gv p)))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : AdelicGroupPoints F G, ∀ᶠ p in Filter.cofinite, atPlace F G (.inr p) a ∈ U p) :
    ∃ (bad : Finset Places) (c : ℂ), initial ⊆ bad ∧ c ≠ 0 ∧
      ∀ (s : Finset Places), bad ⊆ s →
        ∀ (b : InfiniteAdelicGroupPoints F G → ℂ) (hb : Integrable b mInf),
          let B := integratedIsometricAction mInf σ hσn hσm b hb
          IsTraceClass B →
          ∀ (f : ∀ p : s, SchwartzBruhat (Gv p.1)) (hf : Integrable (restrictedSpectralTest F s U b f) ν),
            let L := integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable)
              _ hf ∘L JP.toContinuousLinearEquiv.toContinuousLinearMap
            IsTraceClass L ∧ operatorTrace L = c * operatorTrace B *
              ∏ p : s, twistedDistribution (m p.1) (ρ p.1) (hadm p.1) (A p.1).toLinearMap (f p) := by
  have hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p) := by
    intro p
    obtain ⟨j₀, hj₀, hj₀cov⟩ := hocc p
    exact occurrencesSeparate π (ofPlace F G (.inr p)) (ρ p)
      (fun a => inner_map_map_of_norm (π a) (hπn a))
      (IsotypicTrace.exists_split F G p) hπirr.2 (hirr p) j₀ hj₀cov hj₀
  let : Nontrivial E := hπirr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨s₀, hs₀⟩ := exists_tailProjection_ne_zero U π hUc hint hπn hπc hx
  let bad := initial ∪ s₀
  have hsub : initial ⊆ bad := Finset.subset_union_left
  have h₀ : tailProjection U π bad ≠ 0 := by
    intro h
    apply hs₀
    rw [← tailProjection_comp_of_subset U (π := π) (show s₀ ⊆ bad from Finset.subset_union_right),
      h, ContinuousLinearMap.zero_comp]
  have hμU (p : Places) (hp : p ∉ bad) : m p (U p) = 1 :=
    (hline p (fun h => hp (hsub h))).1
  obtain ⟨ψ, w, hψw, he, hunit⟩ := exists_rankOneData U hUc m hadm hirr bad
    (fun p hp => (hline p (fun h => hp (hsub h))).2)
  have hAw (p : Places) (hp : p ∉ bad) : A p (w p) = w p :=
    hAfix p (fun h => hp (hsub h)) _ (isRankOneAt_of_eq_heckeAction (m p) (hadm p).1 (U p) (hUc p)
      (hψw p) (hunit p hp)).1
  let σ₀ := unitAction U m π hπn hπc hadm bad ψ w hirr hsep he
  have hσ₀ := unitAction_isTopologicallyIrreducible U hUc m π hπn hπc hadm bad ψ w
    hirr hsep hψw he hunit hev hπirr.2 h₀
  obtain ⟨c, hc0, htr⟩ := unitCharacterTraceFactorization U π hUc m hπn hπc hadm bad ψ w
    hirr hsep hψw he hunit χ₀ JP hJcov A hA hopen (Finset.Subset.rfl (s := bad))
    (fun a ha => hTail a (compactTail_anti U hsub ha)) hInf hAw hσ₀ hint hev mInf ν hμU
  obtain ⟨e₀, he₀⟩ := unitAction_isotypy U hUc m π hπn hπc hadm bad ψ w hirr hsep hψw he
    hunit hev hπirr.2 h₀ σ hσn hσirr j hj hjcov
  refine ⟨bad, c, hsub, hc0, ?_⟩
  intro s hs b hb B hB f hf L
  let B₀ := unitIntegrated U m π hπn hπc hadm bad ψ w hirr hsep he mInf b hb
  have hB₀ : B₀ = isometryConj e₀ B := by
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e₀.surjective y
    rw [isometryConj_apply]
    change integratedIsometricAction mInf σ₀ _ _ b hb (e₀ x) = e₀ (B x)
    rw [integratedIsometricAction_apply]
    change (∫ g, b g • σ₀ g (e₀ x) ∂mInf) =
      e₀.toLinearIsometry.toContinuousLinearMap (integratedIsometricAction mInf σ hσn hσm b hb x)
    rw [integratedIsometricAction_apply, ← ContinuousLinearMap.integral_comp_comm _
      (isometricActionIntegrand_integrable mInf σ hσn hσm b hb x)]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => by
      change b g • σ₀ g (e₀ x) = e₀ (b g • σ g x)
      rw [map_smul]
      exact congrArg (b g • ·) (he₀ g x).symm
  have hTC₀ : IsTraceClass B₀ := hB₀.symm ▸ isTraceClass_isometryConj e₀ B hB
  let fs (p : Places) : SchwartzBruhat (Gv p) := if hp : p ∈ s then f ⟨p, hp⟩ else 0
  have hfs (p : s) : fs p.1 = f p := dite_eq_left_of_eq_true (eq_true p.2)
  let f' (a : AdelicGroupPoints F G) := b (infinite F G a) *
    (∏ p : s, fs p.1 (atPlace F G (.inr p.1) a)) *
    Set.indicator {a' : AdelicGroupPoints F G | ∀ v, v ∉ s → atPlace F G (.inr v) a' ∈ U v}
      (fun _ => (1 : ℂ)) a
  have hff : restrictedSpectralTest F s U b f = f' := by
    funext a
    simp only [restrictedSpectralTest, f', hfs]
  have hf' : Integrable f' ν := hff ▸ hf
  have hL (k l : AdelicGroupPoints F G → ℂ) (hk : Integrable k ν) (hl : Integrable l ν)
      (hkl : k = l) :
      integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) k hk =
        integratedIsometricAction ν π hπn (fun x => (hπc x).aestronglyMeasurable) l hl := by
    subst l
    rfl
  obtain ⟨hTC, hTrace⟩ := htr s hs b hb hTC₀ fs hf'
  dsimp only [L]
  rw [hL _ _ hf hf' hff]
  refine ⟨hTC, ?_⟩
  dsimp only [B₀] at hB₀
  rw [hTrace, hB₀, operatorTrace_isometryConj e₀ B hB, ← Finset.prod_coe_sort s]
  exact congrArg ((c * operatorTrace B) * ·) (Finset.prod_congr rfl fun p _ => by rw [hfs])

set_option maxHeartbeats 3000000 in
/-- The compressed character trace on a fixed summand factors on its chosen local
representations and its chosen archimedean action. -/
theorem restrictedCuspidalCharacterTraceFactorization [mInf.IsHaarMeasure]
    (hP : IsIrreducibleClosedSummand πc P) (hJP : P.map J.toLinearEquiv.toLinearMap = P)
    (hJ : ∀ a x, πc a (J x) = (ω a : ℂ) • J (πc a x))
    (hχ : IsOpen ((χ).ker : Set (AdelicGroupPoints F G)))
    (hInf : ∀ a : InfiniteAdelicGroupPoints F G, ω (ofInfinite F G a) = 1)
    (hUc : ∀ p, IsCompact (U p : Set (Gv p)))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ a : AdelicGroupPoints F G, ∀ᶠ p in Filter.cofinite, atPlace F G (.inr p) a ∈ U p) :
    RestrictedCuspidalCharacterTraceFactorization F G hPD hG T i hi I e hc U m mInf ν P C ω J := by
  classical
  rcases hP with ⟨hP0, _, hPinv, hPirr⟩
  have hJP' (x : S) (hx : x ∈ P) : J x ∈ P := by
    rw [← hJP]
    exact ⟨x, hx, rfl⟩
  let jP : P →ₗᵢ[ℂ] P :=
    ⟨(J.toLinearEquiv.toLinearMap.comp P.subtype).codRestrict P (fun x => hJP' x x.2),
      fun x => J.norm_map (x : S)⟩
  have hjP (x : P) : (jP x : S) = J x := rfl
  have hjsurj : Function.Surjective jP := by
    intro x
    have hx : (x : S) ∈ P.map J.toLinearEquiv.toLinearMap := hJP.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have hjinj : Function.Injective jP := by
    intro x y hxy
    apply Subtype.ext
    exact J.injective (congrArg Subtype.val hxy)
  let JP : P ≃ₗᵢ[ℂ] P :=
    { LinearEquiv.ofBijective jP.toLinearMap ⟨hjinj, hjsurj⟩ with
      norm_map' := jP.norm_map }
  let π := IsotypicTrace.restrictAction πc P hPinv
  have hπcn := norm_fullAEL2CuspidalBoundedRightAction F G hPD hG T i hi I e hc
  have hπn (a : AdelicGroupPoints F G) (x : P) : ‖π a x‖ = ‖x‖ := hπcn a x
  have hπc (x : P) : Continuous fun a => π a x :=
    (fullAEL2CuspidalOrbitMap F G hPD hG T i hi I e hc (x : S)).continuous.subtype_mk _
  have hirrP := IsotypicTrace.restrictAction_irreducible πc P hPinv hPirr
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  have hπirr : IsTopologicallyIrreducible (E := P) π :=
    ⟨⟨⟨x, hxP⟩, 0, fun h => hx0 (congrArg Subtype.val h)⟩, hirrP⟩
  have hJcov (a : AdelicGroupPoints F G) (x : P) : π a (JP x) = (χ a : ℂ) • JP (π a x) := by
    apply Subtype.ext
    exact hJ a x
  have hocc (p : Places) :
      ∃ j : C.V p →ₗ[ℂ] P, j ≠ 0 ∧ IsOccurrence (E := P) π (ofPlace F G (.inr p)) (C.ρ p) j := by
    obtain ⟨j, hj0, hjP', hj⟩ := C.localOccurrence p
    let j' : C.V p →ₗ[ℂ] P := j.codRestrict P (fun x => hjP' ⟨x, rfl⟩)
    refine ⟨j', ?_, fun g x => Subtype.ext (hj g x)⟩
    intro h
    apply hj0
    exact LinearMap.ext fun x => congrArg (fun f : C.V p →ₗ[ℂ] P => (f x : S)) h
  obtain ⟨sχ, hsχ⟩ := exists_compactTail_subset U hUc hint (hχ.mem_nhds (χ).ker.one_mem)
  let initial := C.exceptional ∪ sχ
  have hsub : C.exceptional ⊆ initial := Finset.subset_union_left
  have hTail (a : AdelicGroupPoints F G) (ha : a ∈ compactTail U initial) : χ a = 1 :=
    hsχ (compactTail_anti U (show sχ ⊆ initial from Finset.subset_union_right) ha)
  have hopen (p : Places) : IsOpen ((Circle.toUnits.comp (ωp p)).ker : Set (Gv p)) :=
    hχ.preimage (continuous_ofPlace F G (.inr p))
  have hTailp (p : Places) (hp : p ∉ initial) (g : Gv p) (hg : g ∈ U p) : (ωp p) g = 1 :=
    Circle.coe_injective (congrArg Units.val (hTail _ (ofPlace_mem_compactTail U hp hg)))
  obtain ⟨A, hA, hAfix⟩ := restrictedCuspidalCharacterIntertwiners F G hPD hG T i hi I e hc U m mInf ν P C
    (fun p => ωp p) J hJP' (fun p g x => hJ (ofPlace F G (.inr p) g) x) hopen initial hsub hTailp
  have hInf₀ (a : InfiniteAdelicGroupPoints F G) : χ (ofInfinite F G a) = 1 := by
    change Circle.toUnits (ω (ofInfinite F G a)) = 1
    rw [hInf, map_one]
  obtain ⟨j, hjP', hj⟩ := C.archOccurrence
  let j₀ : C.H →L[ℂ] P := j.toContinuousLinearMap.codRestrict P hjP'
  have hj₀ : j₀ ≠ 0 := by
    let : Nontrivial C.H := C.archIrreducible.1
    obtain ⟨y, hy⟩ := exists_ne (0 : C.H)
    intro h
    apply hy
    apply j.injective
    change (j₀ y : S) = j 0
    rw [map_zero]
    simpa only [zero_apply, Submodule.coe_zero] using
      congrArg (fun f : C.H →L[ℂ] P => (f y : S)) h
  obtain ⟨bad, c, hbad, hc0, htr⟩ := factorCharacterTrace (E := P) (V := C.V) (K := C.H)
    F G U m mInf ν π hπn hπc hπirr C.ρ C.admissible C.irreducible hocc
    C.σ C.archNorm C.archMeas C.archIrreducible j₀ hj₀ (fun g x => Subtype.ext (hj g x))
    χ JP hJcov A hA hopen initial hTail hInf₀
    (fun p hp => C.unitFixedLine p (fun he => hp (hsub he))) hAfix hUc hint hev
  refine ⟨bad, A, c, hsub.trans hbad, hc0, hA, fun p hp => hAfix p (fun h => hp (hbad h)), ?_⟩
  intro s hs b hb B hB f hf R RP
  let : SecondCountableTopologyEither (AdelicGroupPoints F G) P := secondCountableTopologyEither_of_left _ _
  let L := integratedIsometricAction (E := P) ν π hπn
    (fun x => (hπc x).aestronglyMeasurable) (restrictedSpectralTest F s U b f) hf
  have hR : P.orthogonalProjectionOnto ∘L R ∘L P.subtypeL = L := by
    apply IsotypicTrace.compression_integratedIsometricAction (E := S) πc P hPinv ν hπcn
      (fullAEL2CuspidalOrbit_aestronglyMeasurable F G hPD hG T i hi I e hc ν)
      hπn (fun x => (hπc x).aestronglyMeasurable) _ _
  have hJPcomp : J.toContinuousLinearEquiv.toContinuousLinearMap ∘L P.subtypeL =
      P.subtypeL ∘L JP.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x => (hjP x).symm
  have hRP : RP = L ∘L JP.toContinuousLinearEquiv.toContinuousLinearMap := by
    dsimp only [RP]
    calc
      _ = P.orthogonalProjectionOnto ∘L (R ∘L
          (J.toContinuousLinearEquiv.toContinuousLinearMap ∘L P.subtypeL)) := by
        simp only [ContinuousLinearMap.comp_assoc]
      _ = (P.orthogonalProjectionOnto ∘L R ∘L P.subtypeL) ∘L
          JP.toContinuousLinearEquiv.toContinuousLinearMap := by
        rw [hJPcomp]
        simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [hR]
  exact hRP.symm ▸ htr s hs b hb hB f hf

end Langlands.TraceFormula
