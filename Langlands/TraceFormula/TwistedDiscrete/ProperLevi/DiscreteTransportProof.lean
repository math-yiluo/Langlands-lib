import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.DiscreteTransportStatement
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedTransportNormProof
import Langlands.TraceFormula.TwistedDiscrete.InducingFormPullbackProof
import Langlands.Global.AdelicRelativeSpectralChartExistenceProof
import Langlands.Global.AdelicSquareIntegrableInducedSubmodule
import Langlands.Global.AdelicWavePacketCompactCutoffs
import Langlands.Global.BoundedWavePacketGeometricInputsProof
import Langlands.Global.InfiniteAdelicMaximalCompactConjugacy

/-! # Rational transport on the full discrete inducing spaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions RestrictionSplitCentre InducingParabolic

open Langlands.Global.WavePacketCompactChange

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} {X Y : InducingParabolic D M}

local notation "GA" => AdelicGroupPoints F G

/-- Conjugate the infinite factors and decompose the translate into the finitely
many cutoffs for the difference of Iwasawa heights. -/
private theorem change_compact (Y : InducingParabolic D M) {L : Subgroup GA}
    (hL : IsIwasawaCompact Y.p L) (hm : IsMaximalCompactSubgroup F G L)
    (ν : Measure (AdelicGroupPoints F M)) [ν.IsHaarMeasure]
    (hν : IsIwasawaCompatibleMeasure L hL.isCompact Y.p Y.iU Y.l ν)
    {w : GA → ℂ} (hw : IsSquareIntegrableInducedForm L hL.isCompact D.rho D.hsmooth
      D.hcalc Y.p Y.iU Y.l w) : ∃ a : GA, Y.IsForm (fun g => w (g * a)) := by
  classical
  let := Y.hMul
  obtain ⟨b, hb⟩ := InfiniteAdelicGroupPoints.infiniteAdelicMaximalCompactConjugacy F G _ _ D.hG
    hm.isMaximalCompact_comap_ofInfinite D.hmax.isMaximalCompact_comap_ofInfinite
  obtain ⟨q, u, hu, hcover, hcut⟩ := exists_cutoff_family (iU := Y.iU) (l := Y.l)
    hL Y.hK b hm D.hmax hb D.rho D.hsmooth D.hcalc
  let s := ofInfinite F G b
  let f (i : Fin q) := cutoff hL Y.hK s (u i) w
  have hsum : (fun g => w (g * s)) = ∑ i, f i := by
    funext g
    obtain ⟨i, hi⟩ := hcover g
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp only [f, cutoff, s, hi, ite_true]
    · intro j _ hji
      exact ite_eq_right (fun h => hji (hu (h.symm.trans hi)))
    · simp
  have hβ : ∃ y, Y.β y ≠ 0 := by
    by_contra! hz
    have hone := Y.hβ.2.2.2
    simp [hz] at hone
  refine ⟨s, ?_⟩
  rw [hsum]
  apply (squareIntegrableInducedForms Y.p Y.l Y.hK.isCompact D.rho D.hsmooth D.hcalc Y.iU).sum_mem
  intro i _
  exact squareIntegrable_cutoff hL Y.hK D.hG Y.r.isCompatible.levi Y.hUR
    Y.r.isCompatible.splitComponent Y.hA Y.hπ ν Y.μM hν Y.hμM Y.e Y.hβ.1 Y.hβ.2.1 hβ hw (hcut hw.1 i)

variable {σA : AdelicGroupPoints F G ≃* AdelicGroupPoints F G}

private theorem inv_adelic (T : X.Transport Y σA) (g : GA) :
    AdelicGroupPoints.map F G G T.ambient.inv g = σA.symm g := by
  apply MulEquiv.injective σA
  rw [← T.adelic, ← map_comp_apply_of_hom, Iso.inv_hom_id, σA.apply_symm_apply]
  change g ≫ 𝟙 G.X = g
  exact Category.comp_id _

private theorem continuous_symm (T : X.Transport Y σA) : Continuous (fun x : GA => σA.symm x) := by
  rw [← funext (inv_adelic T)]
  exact (AdelicGroupPoints.map F G G T.ambient.inv).continuous

private theorem reverse_chart (h : Y.Compatible X) : X.Compatible Y := by
  let f := fun x => X.e.symm (realWeylParameter Y.l (𝟙 M) X.π (Y.e x))
  let g := fun x => Y.e.symm (realWeylParameter X.l (𝟙 M) Y.π (X.e x))
  have hf : MeasurePreserving f volume volume := h.charts
  have hg : Measurable g :=
    (Y.e.symm.toLinearMap.comp ((realWeylParameter X.l (𝟙 M) Y.π).comp
      X.e.toLinearMap)).continuous_of_finiteDimensional.measurable
  have hgf : g ∘ f = id := by
    funext x
    simp only [Function.comp_apply, g, f, LinearEquiv.apply_symm_apply]
    rw [← LinearMap.comp_apply, realWeylParameter_comp_of_retraction _ _ _ _ _ _ X.hπ,
      Category.id_comp, realWeylParameter_id Y.r Y.hπ, LinearMap.id_apply,
      LinearEquiv.symm_apply_apply, id_eq]
  refine ⟨h.levi.symm, hg, ?_⟩
  change Measure.map g volume = volume
  rw [← hf.map_eq, Measure.map_map hg hf.measurable, hgf, Measure.map_id]

omit [NumberField F] in
private theorem inverse_square {A B C E : GroupScheme (Spec (CommRingCat.of F))}
    (a : A ⟶ B) (b : C ⟶ E) (i : A ≅ C) (j : B ≅ E)
    (h : a ≫ j.hom = i.hom ≫ b) : b ≫ j.inv = i.inv ≫ a := by
  rw [← cancel_epi i.hom, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

private def reverseTransport (T : X.Transport Y σA) : Y.Transport X σA.symm where
  compatible := reverse_chart T.compatible
  ambient := T.ambient.symm
  parabolic := T.parabolic.symm
  levi := T.levi.symm
  radical := T.radical.symm
  adelic := inv_adelic T
  mapP := inverse_square _ _ _ _ T.mapP
  mapM := inverse_square _ _ _ _ T.mapM
  mapU := inverse_square _ _ _ _ T.mapU

/-- Transport the compact together with the parabolic, so the comparison on forms applies. -/
private theorem transported_form (hpull : InducingFormPullbackStatement)
    (T : X.Transport Y σA) (χ : GA →* Circle) (hc : Continuous χ)
    (hr : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    {v : GA → ℂ} (hv : X.IsForm v) :
    ∃ a : GA, Y.IsForm (fun g => transportSection σA χ v (g * a)) := by
  let L := D.K.map σA.toMonoidHom
  let e : GA ≃ₜ* GA :=
    { σA with
      continuous_toFun := by
        change Continuous (fun x => σA x)
        rw [← funext T.adelic]
        exact (AdelicGroupPoints.map F G G T.ambient.hom).continuous
      continuous_invFun := continuous_symm T }
  have hm : IsMaximalCompactSubgroup F G L := CompactIwasawa.IsMaximalCompact.map D.hmax e
  have hL : IsIwasawaCompact Y.p L := by
    refine ⟨hm.1, Set.eq_univ_of_forall fun g => ?_⟩
    obtain ⟨p, k, hk, hpk⟩ := X.hK.exists_eq (σA.symm g)
    refine ⟨_, ⟨AdelicGroupPoints.map F X.P Y.P T.parabolic.hom p, rfl⟩,
      σA k, ⟨k, hk, rfl⟩, ?_⟩
    dsimp only
    rw [← map_comp_apply_of_hom, ← T.mapP, map_comp_apply_of_hom, T.adelic,
      ← map_mul σA, hpk, σA.apply_symm_apply]
  obtain ⟨mu, hμ, hcomp⟩ := wavePacketIwasawaCompatibleMeasureExistence F G Y.P M Y.U Y.A
    Y.p Y.iU Y.l Y.a Y.r Y.hA Y.hT D.hG Y.hUR L hL hm
  let D' : InductionData F G := { D with K := L, hmax := hm }
  let Z : InducingParabolic D' M := { Y with hK := hL, μM := mu, haar := hμ, hμM := hcomp }
  have he : ∀ g, AdelicGroupPoints.map F G G T.ambient.inv g ∈ D.K ↔ g ∈ D'.K := by
    intro g
    rw [inv_adelic T]
    exact Subgroup.mem_map_equiv.symm
  have hZ := (hpull X Z T.ambient T.parabolic.symm T.levi.symm T.radical.symm
    (reverseTransport T).mapP.symm (reverseTransport T).mapM (reverseTransport T).mapU
    he χ hc hr v).mp hv
  have heq : packetPullback T.ambient χ v = transportSection σA χ v := by
    funext g
    change (χ (AdelicGroupPoints.map F G G T.ambient.inv g) : ℂ) *
      v (AdelicGroupPoints.map F G G T.ambient.inv g) = _
    rw [inv_adelic T]
    rfl
  rw [heq] at hZ
  exact change_compact Y hL hm mu hcomp hZ

private theorem generator_image (hpull : InducingFormPullbackStatement)
    (hreal : InducedRealizationStatement) (T : X.Transport Y σA)
    (χ : GA →* Circle) (hc : Continuous χ)
    (hr : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    {v : GA → ℂ} (hv : X.IsForm v) : ∃ k : Y.Space, Y.Represents k (transportSection σA χ v) := by
  obtain ⟨a, ha⟩ := transported_form hpull T χ hc hr hv
  obtain ⟨k, hk⟩ := (hreal F G Y).1 _ ha
  obtain ⟨ρ, hρ⟩ := (hreal F G Y).2.1
  exact ⟨ρ a⁻¹ k, by simpa only [inv_mul_cancel_right] using hρ.translate ha hk.2.2.2 a⁻¹⟩

/-- The pointwise part of the section conditions, before taking the weighted class. -/
private def Normalized (X : InducingParabolic D M) (v : GA → ℂ) : Prop :=
  Continuous v ∧ IsLeftInvariantUnder F G (parabolicQuotientSubgroup F X.p X.iU X.l) v ∧
  IsSplitComponentEquivariant X.p X.l v

private theorem restriction_measurable {v : GA → ℂ} (hv : Normalized X v) :
    AEStronglyMeasurable (inducedRestriction D.K X.p X.l v) X.measure := by
  suffices Continuous (inducedRestriction D.K X.p X.l v) from this.aestronglyMeasurable
  unfold inducedRestriction
  apply LeftCosetSpace.continuous_out_of_invariant _ (fun (k : D.K) m =>
    v (AdelicGroupPoints.map F X.P G X.p (AdelicGroupPoints.map F M X.P X.l m) * k.val))
  · exact hv.1.comp (((AdelicGroupPoints.map F X.P G X.p).continuous.comp
      ((AdelicGroupPoints.map F M X.P X.l).continuous.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst))
  · exact fun k _ hx m => InducedInnerProductIntegrable.form_rational_mul hv.2.1 hx m k

private theorem transport_norm (hnorm : InducedTransportNormStatement)
    (T : X.Transport Y σA) (χ : GA →* Circle) (hc : Continuous χ)
    (hi : ∀ g ∈ parabolicQuotientSubgroup F X.p X.iU X.l, χ g = 1)
    (hs : ∀ b ∈ canonicalSubgroup F M,
      χ (AdelicGroupPoints.map F M G (X.l ≫ X.p) b) = 1)
    {v : GA → ℂ} (hv : Normalized X v) :
    Normalized Y (transportSection σA χ v) ∧
    eLpNorm (inducedRestriction D.K Y.p Y.l (transportSection σA χ v)) 2 Y.measure =
      eLpNorm (inducedRestriction D.K X.p X.l v) 2 X.measure := by
  let w := fun g => (χ g : ℂ) * v g
  have hw : Normalized X w := by
    refine ⟨(continuous_subtype_val.comp hc).mul hv.1, ?_, ?_⟩
    · intro x hx g
      simp only [w, map_mul, hi x hx, one_mul, hv.2.1 x hx]
    · intro b hb g
      have h := hs b hb
      rw [map_comp_apply_of_hom] at h
      simp only [w, map_mul, h, one_mul, hv.2.2 b hb]
      exact mul_left_comm _ _ _
  obtain ⟨_, hΓ, he⟩ := hnorm F G X Y σA T
  obtain ⟨hsplit, hn⟩ := he w hw.1 hw.2.1 hw.2.2
  change Normalized Y (w ∘ σA.symm) ∧
    eLpNorm (inducedRestriction D.K Y.p Y.l (w ∘ σA.symm)) 2 Y.measure = _
  refine ⟨⟨hw.1.comp (continuous_symm T), ?_, hsplit⟩, hn.trans ?_⟩
  · intro x hx g
    rw [hΓ, Subgroup.mem_map_equiv] at hx
    simp only [Function.comp_apply, map_mul, hw.2.1 _ hx]
  · apply eLpNorm_congr_norm_ae (restriction_measurable hw) (restriction_measurable hv)
    exact Eventually.of_forall fun z => by simp [inducedRestriction, w]

/-- A finite linear combination of generating classes is represented by a single form. -/
private theorem approx_form (X : InducingParabolic D M) (h : X.Space) (ε : ℝ) (hε : 0 < ε) :
    ∃ (u : Lp ℂ 2 X.measure) (w : GA → ℂ), X.IsForm w ∧
      (⇑u =ᵐ[X.measure] inducedRestriction D.K X.p X.l w) ∧ dist h.val u < ε := by
  let A := squareIntegrableInducedForms X.p X.l X.hK.isCompact D.rho D.hsmooth D.hcalc X.iU
  let W : Submodule ℂ (Lp ℂ 2 X.measure) :=
    { carrier := {u | ∃ w, X.IsForm w ∧ ⇑u =ᵐ[X.measure] inducedRestriction D.K X.p X.l w}
      zero_mem' := ⟨0, A.zero_mem, Lp.coeFn_zero ℂ 2 X.measure⟩
      add_mem' := by
        rintro u v ⟨w, hw, hu⟩ ⟨z, hz, hv⟩
        exact ⟨w + z, A.add_mem hw hz, (Lp.coeFn_add u v).trans (hu.add hv)⟩
      smul_mem' := by
        rintro c u ⟨w, hw, hu⟩
        exact ⟨c • w, A.smul_mem c hw, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩ }
  have hh : h.val ∈ closure (Submodule.span ℂ (W : Set (Lp ℂ 2 X.measure)) : Set _) := h.property
  obtain ⟨u, hu, he⟩ := Metric.mem_closure_iff.mp hh ε hε
  obtain ⟨w, hw, heq⟩ := (Submodule.span_le.mpr (fun _ hx => hx)
    : Submodule.span ℂ (W : Set _) ≤ W) hu
  exact ⟨u, w, hw, heq, he⟩

private theorem dist_restriction (X : InducingParabolic D M) {v w : GA → ℂ}
    {u z : Lp ℂ 2 X.measure} (hu : ⇑u =ᵐ[X.measure] inducedRestriction D.K X.p X.l v)
    (hz : ⇑z =ᵐ[X.measure] inducedRestriction D.K X.p X.l w) :
    dist u z = (eLpNorm (inducedRestriction D.K X.p X.l (v - w)) 2 X.measure).toReal := by
  rw [dist_eq_norm, Lp.norm_def]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((Lp.coeFn_sub u z).trans (hu.sub hz)))

/-- Transfer an arbitrary continuous representative by approximation in the weighted norm. -/
private theorem section_image (hpull : InducingFormPullbackStatement)
    (hreal : InducedRealizationStatement) (hnorm : InducedTransportNormStatement)
    (T : X.Transport Y σA) (χ : GA →* Circle) (hc : Continuous χ)
    (hr : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
    (hi : ∀ g ∈ parabolicQuotientSubgroup F X.p X.iU X.l, χ g = 1)
    (hs : ∀ b ∈ canonicalSubgroup F M,
      χ (AdelicGroupPoints.map F M G (X.l ≫ X.p) b) = 1)
    {v : GA → ℂ} {h : X.Space} (hv : X.IsSection h v) :
    ∃ k : Y.Space, Y.IsSection k (transportSection σA χ v) ∧ ‖k‖ = ‖h‖ := by
  obtain ⟨hY, hN⟩ := transport_norm hnorm T χ hc hi hs
    (v := v) ⟨hv.1, hv.2.1, hv.2.2.1⟩
  let f := inducedRestriction D.K Y.p Y.l (transportSection σA χ v)
  have hRep : ⇑h.val =ᵐ[X.measure] inducedRestriction D.K X.p X.l v := hv.2.2.2
  have hn : eLpNorm f 2 Y.measure = eLpNorm h.val 2 X.measure :=
    hN.trans (eLpNorm_congr_ae hRep.symm)
  have hf : MemLp f 2 Y.measure :=
    hn.trans_lt (Lp.memLp h.val)
  let k := hf.toLp f
  have hk : ⇑k =ᵐ[Y.measure] inducedRestriction D.K Y.p Y.l (transportSection σA χ v) :=
    hf.coeFn_toLp
  let S := inducedHilbertSpace D.K Y.hK.isCompact D.rho D.hsmooth D.hcalc Y.p Y.iU Y.l Y.μM Y.e Y.β
  have hclosed : IsClosed (S : Set (Lp ℂ 2 Y.measure)) := Submodule.isClosed_topologicalClosure _
  have hmem : k ∈ S := by
    change k ∈ (S : Set (Lp ℂ 2 Y.measure))
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, w, hw, hu, hdist⟩ := approx_form X h ε hε
    obtain ⟨z, hz⟩ := generator_image hpull hreal T χ hc hr hw
    refine ⟨z.val, z.property, ?_⟩
    have hsub : Normalized X (v - w) := by
      refine ⟨hv.1.sub hw.1.2.1.1, ?_, ?_⟩
      · intro x hx g
        simp only [Pi.sub_apply, hv.2.1 x hx, hw.1.1 x hx]
      · intro b hb g
        simp only [Pi.sub_apply, hv.2.2.1 b hb, hw.2.1 b hb, mul_sub]
    have eqsub : transportSection σA χ v - transportSection σA χ w =
        transportSection σA χ (v - w) := by
      funext g
      simp only [Pi.sub_apply, transportSection, mul_sub]
    rw [dist_restriction Y hk (v := transportSection σA χ v) (w := transportSection σA χ w)
      (z := z.val) hz, eqsub, (transport_norm hnorm T χ hc hi hs hsub).2,
      ← dist_restriction X hRep hu]
    exact hdist
  refine ⟨⟨k, hmem⟩, ⟨hY.1, hY.2.1, hY.2.2, hk⟩, ?_⟩
  change ‖k‖ = ‖h.val‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hk]
  exact congrArg ENNReal.toReal hn

/-- The form-level and weighted comparisons, together with the realization of right
translation, give the equivalence for every continuous discrete section. -/
theorem discreteTransport_of (hpull : InducingFormPullbackStatement)
    (hreal : InducedRealizationStatement) (hnorm : InducedTransportNormStatement) :
    DiscreteTransportStatement := by
  intro F _ _ G _ _ _ D M _ _ X Y σA T χ hc hr hi hs v t
  constructor
  · rintro ⟨h, hv, ht⟩
    obtain ⟨k, hk, he⟩ := section_image hpull hreal hnorm T χ hc hr hi hs hv
    exact ⟨k, hk, he.trans ht⟩
  rintro ⟨k, hk, ht⟩
  let ψ := (χ.comp σA.symm.toMonoidHom)⁻¹
  have hψc : Continuous ψ := (hc.comp (continuous_symm T)).inv
  have hψr : ∀ g ∈ canonicalRationalSubgroup F G, ψ g = 1 := by
    intro g hg
    change (χ (σA.symm g))⁻¹ = 1
    rw [← inv_adelic T, inv_eq_one]
    exact hr _ (map_mem_canonicalRationalSubgroup T.ambient.symm hg)
  have hψi : ∀ g ∈ parabolicQuotientSubgroup F Y.p Y.iU Y.l, ψ g = 1 := by
    intro g hg
    rw [(hnorm F G X Y σA T).2.1, Subgroup.mem_map_equiv] at hg
    change (χ (σA.symm g))⁻¹ = 1
    rw [hi _ hg, inv_one]
  have hψs : ∀ b ∈ canonicalSubgroup F M,
      ψ (AdelicGroupPoints.map F M G (Y.l ≫ Y.p) b) = 1 := by
    intro b hb
    change (χ (σA.symm (AdelicGroupPoints.map F M G (Y.l ≫ Y.p) b)))⁻¹ = 1
    let R := reverseTransport T
    have he : (Y.l ≫ Y.p) ≫ R.ambient.hom = R.levi.hom ≫ X.l ≫ X.p := by
      rw [Category.assoc, R.mapP, ← Category.assoc, R.mapM, Category.assoc]
    rw [← R.adelic, ← map_comp_apply_of_hom, he, map_comp_apply_of_hom,
      hs _ (map_mem_canonicalSubgroup R.levi hb), inv_one]
  obtain ⟨h, hv, he⟩ := section_image hpull hreal hnorm (reverseTransport T) ψ hψc hψr hψi hψs hk
  have hinv : transportSection σA.symm ψ (transportSection σA χ v) = v := by
    funext g
    simp [transportSection, ψ]
  rw [hinv] at hv
  exact ⟨h, hv, he.trans ht⟩

/-- Rational transport with a unitary character preserves the continuous representatives
of the full discrete inducing spaces and their norms in both directions. -/
theorem discreteTransport : DiscreteTransportStatement :=
  discreteTransport_of inducingFormPullback inducedRealization inducedTransportNorm

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
