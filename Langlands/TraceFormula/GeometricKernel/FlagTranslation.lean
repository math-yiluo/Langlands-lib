import Langlands.TraceFormula.GeometricKernel.TranslatedSum
import Langlands.TraceFormula.GeometricKernel.NormOneRegular

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic TwistedParabolic.OrbitCones GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "E" => centralizerParameter s m
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)

open Langlands.TraceFormula.Truncation

local notation "Λ" => flagLinear D b hθ hb s m S
local notation "ρ" => parameterDensity D b s m S
local notation "Ξ" => Σ I : Index b.perm, incidentFlags b I s

/-- Total number of incident rational flags, including the full parabolic. -/
def regularFlagCount : ℕ := Nat.card (Ξ)

include hθ hb in
set_option maxHeartbeats 1300000 in
theorem translated_parameterDensity (p u : V D.torus) (x : H) :
    ∃ J : Finset (Ξ), J.card = D.regularFlagCount b s ∧
      TranslatedSum J (fun n => ρ 1 (p + n • u) x) := by
  let := indices D.reductive D.maximal b.perm
  let : ∀ I : Index b.perm, Fintype (incidentFlags b I s) := fun I =>
    (finite_incidentFlags D.reductive D.maximal D.generic b hb I hθ s).fintype
  let f (i : Ξ) (n : ℕ) (v : E) : ℂ := (-1 : ℂ) ^ exponent b.perm i.1 *
    (strict b.perm i.1 (Λ i.1 i.2 v + L₀ i.1 (ht (t₀ i.1 i.2 * x.val) - (p + n • u))) : ℂ)
  refine ⟨Finset.univ,by rw [regularFlagCount,Nat.card_eq_fintype_card,Finset.card_univ],f,?_,?_⟩
  · intro n v
    simp only [D.parameterDensity_affine b hθ hb s m S,MonoidHom.one_apply,Circle.coe_one,
      one_mul,Fintype.sum_sigma,f,
      tsum_fintype,Finset.mul_sum]
  · rintro ⟨I,q⟩ _
    obtain ⟨z,hz⟩ := D.flagLinear_surjective b hθ hb s m S I q (L₀ I u)
    refine ⟨z,fun n v => ?_⟩
    have he : Λ I q (v + z) + L₀ I (ht (t₀ I q * x.val) - (p + (n + 1) • u)) =
        Λ I q v + L₀ I (ht (t₀ I q * x.val) - (p + n • u)) := by
      rw [map_add,hz,add_smul,one_smul,← add_assoc,← sub_sub,map_sub]
      abel
    simp only [f,he]

include hθ hb in
set_option maxHeartbeats 1300000 in
theorem parameterDensity_support (p : V D.torus) (x : H) :
    ∃ K : Set (E), IsCompact K ∧ ∃ B : ℝ, ∀ ω : A →* Circle,
      Function.support (ρ ω p x) ⊆ K ∧ ∀ v, ‖ρ ω p x v‖ ≤ B := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  obtain ⟨J,_,hJ⟩ := D.translated_parameterDensity b hθ hb s m S p u x
  let P (f : (E) → ℂ) := ∃ K : Set (E), IsCompact K ∧ ∃ B : ℝ,
    Function.support f ⊆ K ∧ ∀ v, ‖f v‖ ≤ B
  have h : P (ρ 1 p x) := by
    have h₀ : P (ρ 1 (p + (0 : ℕ) • u) x) := by
      apply hJ.recover P
      · exact ⟨∅,isCompact_empty,0,by simp⟩
      · rintro f g ⟨K,hK,B,hs,hb'⟩ ⟨L,hL,C,ht',hc'⟩
        refine ⟨K ∪ L,hK.union hL,B + C,?_,fun v =>
          (norm_sub_le _ _).trans (add_le_add (hb' v) (hc' v))⟩
        intro v hv
        by_cases hf : f v = 0
        · exact Or.inr (ht' (show g v ≠ 0 from fun hg => hv (by simp [hf,hg])))
        · exact Or.inl (hs hf)
      · rintro f ⟨K,hK,B,hs,hb'⟩ z
        exact ⟨(fun v => v - z) '' K,hK.image (continuous_id.sub continuous_const),B,
          fun v hv => ⟨v + z,hs hv,add_sub_cancel_right v z⟩,fun v => hb' (v + z)⟩
      · intro n
        obtain ⟨K,hK,B,h⟩ := hc _ (hu n) s m {x} isCompact_singleton
        exact ⟨K,hK,B,h S 1 x rfl⟩
    simpa only [zero_smul,add_zero] using h₀
  obtain ⟨K,hK,B,hs,hb'⟩ := h
  refine ⟨K,hK,B,fun ω => ?_⟩
  have he (v : E) : ‖ρ ω p x v‖ = ‖ρ 1 p x v‖ := by
    rw [D.norm_parameterDensity_eq b hb,D.norm_parameterDensity_eq b hb]
  refine ⟨fun v hv => hs ?_,fun v => (he v).trans_le (hb' v)⟩
  exact norm_ne_zero_iff.mp ((he v) ▸ norm_ne_zero_iff.mpr hv)

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

include hθ hb in
set_option maxHeartbeats 800000 in
theorem integrable_parameterDensity (μE : Measure (E)) [IsFiniteMeasureOnCompacts μE]
    {ω : A →* Circle} (hω : Continuous ω) (p : V D.torus) (x : H) :
    Integrable (ρ ω p x) μE := by
  obtain ⟨K,hK,B,h⟩ := D.parameterDensity_support b hθ hb s m S p x
  have hm := D.measurable_parameterDensity b s m S hω p x
  let : IsFiniteMeasure (μE.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (integrableOn_iff_integrable_of_support_subset (h ω).1).mp
    (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall (h ω).2))

variable {D b hθ hb s} {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)

omit [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)] in
include m S in
set_option maxHeartbeats 1400000 in
theorem FlagMeasures.heightWeight_extrapolate (p u : V D.torus) (x : H)
    {d : ℕ} (hd : D.regularFlagCount b s ≤ d) :
    extrapolate d (fun n => L.heightWeight 1 (p + (n + 1) • u) x) = L.heightWeight 1 p x := by
  let : MeasurableSpace (E) := borel _
  let : BorelSpace (E) := ⟨rfl⟩
  have := L.parameterMeasure_haar m S
  obtain ⟨J,hc,hJ⟩ := D.translated_parameterDensity b hθ hb s m S p u x
  have h := hJ.extrapolate_integral (fun n => D.integrable_parameterDensity b hθ hb s m S
    (L.parameterMeasure m S) (ω := 1) continuous_const (p + (n + 1) • u) x) (hc.trans_le hd)
  simp only [L.heightWeight_eq_integral m S (ω := 1) (fun _ _ => rfl),zero_smul,add_zero] at h ⊢
  exact h

end Langlands.TraceFormula.Ordinary.Truncation.Data
