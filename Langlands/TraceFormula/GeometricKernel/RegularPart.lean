import Langlands.TraceFormula.GeometricKernel.ClassSubsum
import Langlands.TraceFormula.GeometricKernel.RegularFlagMass

/-! # The strongly regular part of the geometric expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Coarse classes containing a strongly regular rational representative. -/
def regularClasses (θ : G ≅ G) : Set (Classes θ) :=
  Set.range (fun s : Regular θ => regularClass s)

variable [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Z" => canonicalSubgroup F G

include hθ hb

set_option maxHeartbeats 1200000 in
/-- One list of distinct classes and one representative of each work for
all admissible characters and all parameters. The second identity takes
absolute values before summing over classes. -/
theorem regularPart_expansion {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ (S : Finset (Classes θ)) (s : S → Regular θ), (∀ o, regularClass (s o) = o.val) ∧
      ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ Z, ω a = 1) →
      ∀ f : tests F G, Function.support f.val ⊆ Ω → ∀ p : V D.torus,
      D.classSubsum b ω (regularClasses θ) f.val p =
        ∑ o : S, D.regularFlag b ω (s o) f.val p ∧
      D.classVariation b ω (regularClasses θ) f.val p =
        ∑ o : S, ‖D.regularFlag b ω (s o) f.val p‖ := by
  obtain ⟨T,hT⟩ := D.uniform_class_support b hθ hb hΩ
  let S := T.filter (fun o => o ∈ regularClasses θ)
  have hrep : ∀ o : S, ∃ s : Regular θ, regularClass s = o.val :=
    fun o => (Finset.mem_filter.mp o.property).2
  choose s hs using hrep
  refine ⟨S,s,hs,fun ω hω hΓ hZ f hf p => ?_⟩
  have he (o : S) : D.integrated b ω o.val.val f.val p = D.regularFlag b ω (s o) f.val p := by
    rw [← hs o]
    exact (D.integrated_regularFlag_all b hθ hb (s o) hω hΓ hZ f p).2.2.2
  have ht := hT ω hω hΓ hZ f hf
  rw [D.classSubsum_eq_sum b _ _ p ht,D.classVariation_eq_sum b _ _ p ht]
  constructor
  · rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun o _ => he o
  · rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun o _ => congrArg norm (he o)

set_option maxHeartbeats 1000000 in
/-- On each compact support the variation of every strongly regular
subseries is bounded by the same multiple of the uniform norm. -/
theorem classVariation_regular_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) →
      (∀ a ∈ Z, ω a = 1) → ∀ f : tests F G, Function.support f.val ⊆ Ω →
      ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f.val a‖ ≤ r) →
      ∀ U ⊆ regularClasses θ, D.classVariation b ω U f.val p ≤ R * r := by
  obtain ⟨S,s,_,hS⟩ := D.regularPart_expansion b hθ hb hΩ
  choose C hC h using fun o : S => D.integrated_regularFlag_bound b hθ hb (s o) p hΩ
  refine ⟨∑ o : S, C o,Finset.sum_nonneg fun o _ => hC o,fun ω hω hΓ hZ f hf r hr hsup U hU => ?_⟩
  have hmono : D.classVariation b ω U f.val p ≤
      D.classVariation b ω (regularClasses θ) f.val p := by
    obtain ⟨T,hT⟩ := D.uniform_class_support b hθ hb hΩ
    have ht := hT ω hω hΓ hZ f hf
    rw [D.classVariation_eq_sum b _ _ p ht,D.classVariation_eq_sum b _ _ p ht]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun _ _ ha => hU ha)
      fun _ _ _ => norm_nonneg _
  refine hmono.trans ?_
  rw [(hS ω hω hΓ hZ f hf p).2,Finset.sum_mul]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [← (D.integrated_regularFlag_all b hθ hb (s o) hω hΓ hZ f p).2.2.2]
  exact h o ω hω hΓ hZ f hf r hr hsup

end Langlands.TraceFormula.Ordinary.Truncation.Data
