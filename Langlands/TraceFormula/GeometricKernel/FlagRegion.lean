import Langlands.TraceFormula.GeometricKernel.FlagAnnihilator
import Langlands.Analysis.Local.QuotientTopology

/-! # Compactness modulo rational points for bounded flag heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "λ₀" => flagHeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
  D.restriction hb hθ s

open ArthurParabolicSpaces TwistedParabolic.OrbitCones CutoffBoundsProof
open scoped Classical

local notation "R₀" => simpleRelativeRoots D.i D.ν
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "j₀" => regularCentralizerInclusion s
local notation "N" => D.flagHeightKernel b hθ hb s
local notation "ω₀" => orbitWeight D.reductive D.maximal D.reflections b.perm

omit [IsAffine G.X.left] in
set_option maxHeartbeats 1000000 in
/-- The orbit weights of all rational translates of a compact set lie
below any prescribed negative margin after deep truncation. -/
theorem exists_orbitWeight_height_le {S : Set (A)} (hS : IsCompact S) (B : ℝ) :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p → ∀ r ∈ Γ, ∀ x ∈ S,
      ∀ o : Orbit b.perm, ω₀ o (ht (r * x) - p) ≤ -B := by
  let : Finite (R₀) := D.chamber.finite
  let w := ArthurRelative.weight D.reductive D.maximal D.ν D.reflections (R₀)
  choose U hU using exists_fullWeight_height_rational_mul_le D.reductive D.maximal D.generic
    D.reflections D.iwasawa D.restriction S hS
  let v := D.chamber.direction
  have hv (β : R₀) : 0 < w β.val v := fullWeight_pos_of_simple_pos D.reductive
    D.maximal D.generic D.reflections (fun a ha => D.chamber.positive ⟨a,ha⟩) β.property
  obtain ⟨t,ht'⟩ := (Set.finite_range fun β : R₀ => (U β + B) / w β.val v).bddAbove
  obtain ⟨c,hc⟩ := (Set.finite_range fun β : R₀ => eval D.torus β.val (t • v) + 1).bddAbove
  refine ⟨c,?_⟩
  intro p hp r hr x hx o
  have hd (a) (ha : a ∈ R₀) : 0 < eval D.torus a (p - t • v) := by
    rw [map_sub]
    have h : eval D.torus a (t • v) + 1 ≤ eval D.torus a p :=
      (hc (Set.mem_range_self (⟨a,ha⟩ : R₀))).trans (hp ⟨a,ha⟩)
    linarith
  have hw (a) (ha : a ∈ R₀) : w a (ht (r * x) - p) ≤ -B := by
    let β : R₀ := ⟨a,ha⟩
    have h₁ : U β + B ≤ t * w a v := (div_le_iff₀ (hv β)).mp (ht' (Set.mem_range_self β))
    have h₂ : w a (ht (r * x)) ≤ U β := hU β r hr x hx
    have h₃ : 0 < w a (p - t • v) := fullWeight_pos_of_simple_pos D.reductive D.maximal
      D.generic D.reflections hd ha
    rw [map_sub,map_smul,smul_eq_mul] at h₃
    rw [map_sub]
    linarith
  let J := members D.reductive D.maximal b.perm o
  have hJ : J.Nonempty := by
    obtain ⟨a,ha⟩ := Quotient.exists_rep o
    exact ⟨a.val,(mem_members_iff _ _ _ _ _).mpr ⟨a.property,ha⟩⟩
  have hj : (0 : ℝ) < J.card := by exact_mod_cast Finset.card_pos.mpr hJ
  rw [orbitWeight_apply, inv_mul_le_iff₀ hj]
  refine le_trans (Finset.sum_le_sum (g := fun _ => -B) ?_) (by simp [J])
  intro a ha
  obtain ⟨ha',-⟩ := (mem_members_iff _ _ _ _ _).mp ha
  exact hw a ha'

/-- A one-sided bound on all shifts in the affine flag formula. -/
def flagHeightRegion (B : ℝ) : Set (C) :=
  {a | ∀ I (q : incidentFlags b I s) o, λ₀ I q (j₀ a) o ≤ B}

local notation "U₀" => D.flagHeightRegion b hθ hb s

set_option maxHeartbeats 1300000 in
/-- On a bounded family of shifts only the full flag contributes once
the parameter is sufficiently deep. -/
theorem flagWeight_eq_one_of_mem_region {S : Set (A)} (hS : IsCompact S) (B : ℝ) :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p → ∀ x ∈ S, ∀ a ∈ U₀ B,
      W p (regularPoint s).val (a.val.val * x) = 1 := by
  obtain ⟨c,hc⟩ := D.exists_orbitWeight_height_le b hS B
  refine ⟨c,?_⟩
  intro p hp x hx a ha
  let := indices D.reductive D.maximal b.perm
  rw [flagWeight_eq_levi_sum D.reductive D.maximal D.generic b hb hθ s D.reflections
    D.iwasawa D.restriction,Finset.sum_eq_single Set.univ]
  · have hdim : exponent b.perm Set.univ = 0 := by simp [exponent]
    have hp' : parabolic D.i D.ν (roots b.perm Set.univ) = Γ := by
      rw [roots_top,parabolic_full D.reductive D.maximal D.generic]
    have he (q r : Cosets b.perm Set.univ) : q = r := by
      induction q using Quotient.inductionOn with
      | h q =>
        induction r using Quotient.inductionOn with
        | h r =>
          apply Quotient.sound
          change QuotientGroup.rightRel ((parabolic D.i D.ν (roots b.perm Set.univ)).subgroupOf Γ) q r
          rw [hp',QuotientGroup.rightRel_apply]
          exact (r * q⁻¹ : Γ).property
    let q : Cosets b.perm Set.univ := LeftCosetSpace.mk _ 1
    have hq : q ∈ incidentFlags b Set.univ s := by
      change _ ∈ parabolic D.i D.ν (roots b.perm Set.univ)
      rw [hp']
      exact mul_mem (mul_mem q.out.property (regularPoint s).property)
        (inv_mem (twist_rational θ q.out.property))
    simp only [hdim,pow_zero,one_mul,RankOne.tauHat_univ,Int.cast_one]
    exact tsum_eq_single (⟨q,hq⟩ : incidentFlags b Set.univ s)
      (fun r hr => (hr (Subtype.ext (he _ _))).elim)
  · intro I _ hI
    obtain ⟨o,ho⟩ := Set.nonempty_compl.mpr hI
    rw [show (∑' q : incidentFlags b I s, (tauHat D.reductive D.maximal D.reflections b.perm I
        (ht ((flagLift D.reductive D.maximal D.generic b hb I hθ s q).val * (a.val.val * x)) - p) : ℂ)) = 0
        from ?_,mul_zero]
    refine (tsum_congr fun q => ?_).trans tsum_zero
    let t := flagLift D.reductive D.maximal D.generic b hb I hθ s q
    have hn := hc p hp t.val t.property x hx o
    have hs := ha I q ⟨o,ho⟩
    rw [Int.cast_eq_zero]
    by_contra hz
    have hpos := (tauHat_ne_zero_iff _ _ _ _ _ _).mp hz ⟨o,ho⟩
    let L := project D.reductive D.maximal D.reflections b.perm I
    change 0 < L (ht (t.val * ((j₀ a).val * x)) - p) ⟨o,ho⟩ at hpos
    rw [flagHeight_translate D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction hb hθ s I q,Pi.add_apply] at hpos
    exact (not_lt_of_ge ((add_le_add hs hn).trans (le_of_eq (add_neg_cancel B)))) hpos
  · simp

theorem isClosed_flagHeightRegion (B : ℝ) : IsClosed (U₀ B) := by
  unfold flagHeightRegion
  simp only [Set.ofPred_forall]
  have hj : Continuous (j₀) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  refine isClosed_iInter fun I => isClosed_iInter fun q => isClosed_iInter fun o =>
    isClosed_le ?_ continuous_const
  exact (continuous_apply o).comp ((continuous_flagHeight D.reductive D.maximal D.generic
    D.reflections b D.iwasawa D.restriction hb hθ s I q).comp hj)

set_option maxHeartbeats 1400000 in
/-- Each upper bound on the shifts gives compact representatives modulo
the rational centralizer, even without any lower bound. -/
theorem exists_compact_flagHeightRegion_representatives (B : ℝ) :
    ∃ L : Set (C), IsCompact L ∧ L ⊆ U₀ B ∧ ∀ a ∈ U₀ B, ∃ d ∈ Δ, d * a ∈ L := by
  obtain ⟨c₁,h₁⟩ := D.centralizerFlagWeight_bound b hθ hb
  obtain ⟨c₂,h₂⟩ := D.flagWeight_eq_one_of_mem_region b hθ hb s
    (isCompact_singleton (x := (1 : A))) B
  obtain ⟨v,hv⟩ := D.chamber.exists_step (max c₁ c₂) 0
  let p := (0 : V D.torus) + (0 + 1 : ℕ) • v
  have hp : D.chamber.Deep (max c₁ c₂) p := hv 0
  obtain ⟨M⟩ := regularOrbitalMeasures s D.reductive
  obtain ⟨_,hbound⟩ := h₁ p (hp.mono (le_max_left _ _)) (regularPoint s) M {1}
    isCompact_singleton
  have hΓ : ∀ r ∈ Γ, (1 : (A) →* Circle) r = 1 := fun _ _ => rfl
  let g := centralizerFlagDensity D.reductive D.maximal D.reflections b D.iwasawa D.restriction
    p (regularPoint s) 1 1
  have hg : IsCompact (tsupport g) := (hbound 1 continuous_const hΓ 1 rfl).1
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _
  let : LocallyCompactSpace (C) := hC.locallyCompactSpace
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  obtain ⟨K,hK,he⟩ := leftQuotient_exists_isCompact_image (Δ) ((Δ).isClosed_of_isDiscrete hΔ) hg
  refine ⟨K ∩ U₀ B,hK.inter_right (D.isClosed_flagHeightRegion b hθ hb s B),
    Set.inter_subset_right,?_⟩
  intro a ha
  have hw := h₂ p (hp.mono (le_max_right _ _)) 1 rfl a ha
  have hga : g (leftQuotientMap (Δ) a) = 1 := by
    unfold g
    rw [centralizerFlagDensity_mk D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction p (regularPoint s) 1 hb hΓ,Subgroup.coe_mul,Subgroup.coe_one,hw]
    simp
  have hm : leftQuotientMap (Δ) a ∈ leftQuotientMap (Δ) '' K := by
    rw [he]
    exact subset_tsupport g (show g (leftQuotientMap (Δ) a) ≠ 0 by rw [hga]; exact one_ne_zero)
  obtain ⟨y,hy,hy'⟩ := hm
  have hd : y * a⁻¹ ∈ Δ := (QuotientGroup.rightRel_apply.mp (Quotient.exact hy'.symm))
  have hn := D.rational_le_flagHeightKernel b hθ hb s hd
  refine ⟨y * a⁻¹,hd,?_,?_⟩
  · rwa [inv_mul_cancel_right]
  · intro I q o
    rw [map_mul,flagHeight_mul,hn I q,zero_add]
    exact ha I q o

/-- Compactness of the whole region on the rational quotient. -/
theorem isCompact_flagHeightRegion (B : ℝ) :
    IsCompact (leftQuotientMap (Δ) '' U₀ B) := by
  obtain ⟨L,hL,hsub,hcov⟩ := D.exists_compact_flagHeightRegion_representatives b hθ hb s B
  have he : leftQuotientMap (Δ) '' U₀ B = leftQuotientMap (Δ) '' L := by
    refine Set.Subset.antisymm ?_ (Set.image_mono hsub)
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨d,hd,hda⟩ := hcov a ha
    refine ⟨d * a,hda,Eq.symm (Quotient.sound ?_)⟩
    apply QuotientGroup.rightRel_apply.mpr
    rw [mul_inv_cancel_right]
    exact hd
  rw [he]
  exact hL.image (leftQuotient_isOpenQuotientMap (Δ)).continuous

/-- The common kernel has compact quotient by the rational points. -/
theorem compactSpace_flagHeightKernel :
    CompactSpace (LeftQuotient ((Δ).subgroupOf (N))) := by
  obtain ⟨L,hL,-,hcov⟩ := D.exists_compact_flagHeightRegion_representatives b hθ hb s 0
  have hc : IsCompact ((Subtype.val : (N) → (C)) ⁻¹' L) :=
    (D.isClosed_flagHeightKernel b hθ hb s).isClosedEmbedding_subtypeVal.isCompact_preimage hL
  rw [← isCompact_univ_iff]
  refine (hc.image (leftQuotient_isOpenQuotientMap ((Δ).subgroupOf (N))).continuous).of_isClosed_subset
    isClosed_univ ?_
  intro q _
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  have ha : a.val ∈ U₀ 0 := by
    intro I r o
    rw [a.property I r]
    exact le_rfl
  obtain ⟨d,hd,hda⟩ := hcov a.val ha
  let u : N := ⟨d,D.rational_le_flagHeightKernel b hθ hb s hd⟩
  refine ⟨u * a,hda,Eq.symm (Quotient.sound ?_)⟩
  apply QuotientGroup.rightRel_apply.mpr
  rw [mul_inv_cancel_right]
  exact hd

end Langlands.TraceFormula.Ordinary.Truncation.Data
