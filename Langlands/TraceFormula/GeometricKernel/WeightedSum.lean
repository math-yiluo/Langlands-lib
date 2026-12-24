import Langlands.TraceFormula.GeometricKernel.WeightedCorrection
import Langlands.TraceFormula.GeometricKernel.DiagonalProof

/-! # The integrated conjugation identity before polynomial continuation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
open ArthurParabolicSpaces TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones
open scoped NNReal

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "dr" => fiberMeasure D b
local notation "d₀" => fiberDiagonal D b
local notation "v₀" => reducedDiagonal D b

variable (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)

local notation "H" => canonicalRationalSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "dm₁" => normOneRationalQuotientHaarMeasure F G
local notation "k₀" => GeometricKernel.Adelic.diagonal D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "kQ" => quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
local notation "u₀" => intermediateDiagonal D.reductive D.maximal D.generic D.reflections b
  D.iwasawa D.restriction
local notation "ht₀" => height D.maximal D.iwasawa D.restriction

/-- The individual weighted integral, including the comparison of measures. -/
def weightedTerm (ω : A →* Circle) (s : Set A) (f : A → ℂ) (z : A) (J : Index b.perm)
    (t : V D.torus) : ℂ :=
  (D.relativeFactor b hb J : ℂ) * ∫ r, v₀ J t ω f s z r ∂(dr J)

local notation "w₀" => weightedTerm D b hb

variable {ω : AdelicGroupPoints F G →* Circle} {s : Set (AdelicGroupPoints F G)}
  (hω : Continuous ω) (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
  (hs : s = Set.univ ∨ ∃ O : Classes θ, s = O.val)

include hθ hb hω hωΓ hωZ hs in
set_option maxHeartbeats 1200000 in
/-- The diagonal descends to the canonical quotient at every parameter. -/
theorem quotientDiagonal_mk (f : tests F G) (t : V D.torus) (x : A) :
    kQ t ω f.val s (LeftCosetSpace.mk H x) = k₀ t ω f.val s x := by
  let := indices D.reductive D.maximal b.perm
  let P := fun I => parabolic D.i D.ν (R I)
  let cut := fun I y => (tauHat D.reductive D.maximal D.reflections b.perm I (ht₀ y - t) : ℂ)
  let ker := fun I => kernel D.i D.ν D.reductive (R I) θ ω f.val s
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
  have hS := kernelStructure F G D.reductive D.torus D.i D.maximal D.ν D.generic θ b hb
  have hP (I) : P I ≤ Γ := (hS I).2.2.2.1
  have hc (I) := cutoffBounds F G D.reductive D.torus D.i D.maximal D.ν D.generic D.reflections
    b.perm I D.K D.iwasawa D.restriction t
  have hk := parabolic_kernel_invariance D.reductive D.maximal D.generic b hb hω hωΓ hωZ
    f.property.1.1 f.property.2.1 hr htw
  have hm := continuous_kernel D.reductive D.maximal D.generic b hb hω hωΓ hωZ
    f.property.1.1 f.property.2.1 hr
  refine (diagonalDescent D.reductive P (exponent b.perm) cut ker hP ?_ hm hk ?_
    (fun I => (hc I).2.2.2)).2.2.2 x
  · intro I
    refine ⟨(hc I).1, fun _ _ => ⟨1, fun y _ => (hc I).2.1 y⟩, fun a ha y => ?_⟩
    have he := dual_mul D.reductive D.maximal D.generic D.reflections b D.iwasawa D.restriction
      I Set.univ (a := ⟨a,hP I ha⟩) ha y t
    rw [dual_top, dual_top] at he
    exact congrArg (Int.cast : ℤ → ℂ) (mul_left_cancel₀ (pow_ne_zero _ (by decide)) he)
  · intro I z hz y
    refine ⟨(hc I).2.2.1 z hz y, ?_⟩
    obtain ⟨hsm,hconn,hu,hP',hΛ,hn,hl,hθ',hZ,_⟩ := hS I
    have htest : Endoscopy.Truncation.KernelTest 1 (average D.reductive f.val) :=
      ((centralAverageStatement D.reductive (tsupport f.val) f.property.2.1).2.2 f.val
        f.property.1.1 (subset_tsupport f.val)).2.1
    have hd := parabolicDescent (Standard.unipotentHom D.i D.ν (R I)) D.reductive hsm hconn hu
      (P I) (adelicPointsIso F θ) ω (average D.reductive f.val) s hP' hΛ hn hl
      (fun p => (hθ' p).mpr) (fun p => (hZ p).mpr) hω hωΓ hωZ htest (hr I)
    exact hd.2.2.2.2.1 ⟨z,hz⟩ ⟨z,hz⟩ y y

private theorem normOne_repr (q : Q₁) :
    canonicalNormOneQuotientHomeomorph F G D.reductive q = LeftCosetSpace.mk H q.out.val := by
  rw [coe_canonicalNormOneQuotientHomeomorph]
  exact (congrArg (normOneToQuotient F G (canonicalRestrictionTorus F G)
    (canonicalRestrictionComponent F G)) (Quotient.out_eq q)).symm

include hθ hb hω hωΓ hωZ hs in
set_option maxHeartbeats 1000000 in
private theorem sum_weightedTerm (f : tests F G) (z : A) (t : V D.torus)
    (hu : ∀ J : Index b.perm, Integrable (fun q : Q₁ => u₀ J t ω f.val s z q.out.val) dm₁ ∧
      (∫ q : Q₁, u₀ J t ω f.val s z q.out.val ∂dm₁) = w₀ ω s f.val z J t) :
    let := indices D.reductive D.maximal b.perm
    D.integrated b ω s (conjugation D.reductive θ z f).val t =
      (ω z : ℂ) * ∑ J, w₀ ω s f.val z J t := by
  let := indices D.reductive D.maximal b.perm
  let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  let r := (LeftCosetSpace.rightTranslateHomeomorph H z).toMeasurableEquiv
  have he : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  have hr : MeasurePreserving r dm dm :=
    canonicalMeasure_rightInvariant F G centralSplitTorusCharacter D.reductive z
  let g := conjugation D.reductive θ z f
  have heq (q : Q₁) : kQ t ω g.val s (e.trans r q) =
      (ω z : ℂ) * ∑ J, u₀ J t ω f.val s z q.out.val := by
    have hx : e q = LeftCosetSpace.mk H q.out.val := D.normOne_repr q
    rw [MeasurableEquiv.trans_apply, hx]
    exact (D.quotientDiagonal_mk b hθ hb hω hωΓ hωZ hs g t (q.out.val * z)).trans
      (diagonal_conjugate_eq_sum D.reductive D.maximal D.generic D.reflections b D.iwasawa
        D.restriction cutoffBounds t ω f.val s z q.out.val)
  have hpres : MeasurePreserving (e.trans r) dm₁ dm := hr.comp he
  change (∫ q, kQ t ω g.val s q ∂dm) = _
  rw [← hpres.integral_comp' (kQ t ω g.val s)]
  simp only [heq, integral_const_mul]
  rw [integral_finsetSum _ (fun J _ => (hu J).1)]
  exact congrArg ((ω z : ℂ) * ·) (Finset.sum_congr rfl fun J _ => (hu J).2)

include hθ hb in
set_option maxHeartbeats 1200000 in
/-- A common chamber threshold suffices for all tests and translations, with
no assumption of polynomial continuation. The top term is the original integral. -/
theorem weightedSum :
    ∃ c : ℝ, ∀ t, D.chamber.Deep c t → ∀ (ω : A →* Circle) (s : Set A),
      Continuous ω → (∀ a ∈ Γ, ω a = 1) → (∀ a ∈ canonicalSubgroup F G, ω a = 1) →
      (s = Set.univ ∨ ∃ O : Classes θ, s = O.val) → ∀ (f : tests F G) (z : A),
      Integrable (kQ t ω f.val s) dm ∧
      D.integrated b ω s f.val t = w₀ ω s f.val z Set.univ t ∧
      D.integrated b ω s (conjugation D.reductive θ z f).val t = (ω z : ℂ) *
        (D.integrated b ω s f.val t + D.weightedCorrection b hb ω s f.val z t) := by
  obtain ⟨c,hc⟩ := D.weightedRelative b hθ hb
  refine ⟨c, fun t ht ω s hω hωΓ hωZ hs f z => ?_⟩
  obtain ⟨hr,htw⟩ := D.coarse_stability b hθ hb hs
  have hu (J : Index b.perm) : Integrable (fun q : Q₁ => u₀ J t ω f.val s z q.out.val) dm₁ ∧
      (∫ q : Q₁, u₀ J t ω f.val s z q.out.val ∂dm₁) = w₀ ω s f.val z J t := by
    have hw := (hc t ht ω s hω hωΓ hωZ hs f J).2 z
    have hm := integral_intermediateDiagonal D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction cutoffBounds hb hω hωΓ hωZ f.property.1.1 f.property.2.1 hr htw
      J t z hw.1
    exact ⟨hm.1, hm.2.trans hw.2.2⟩
  let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let e := (canonicalNormOneQuotientHomeomorph F G D.reductive).toMeasurableEquiv
  have he : MeasurePreserving e dm₁ dm :=
    measurePreserving_canonicalNormOneQuotientHomeomorph F G D.reductive
  have heq : kQ t ω f.val s ∘ e = fun q : Q₁ => u₀ Set.univ t ω f.val s z q.out.val := by
    funext q
    rw [Function.comp_apply, show e q = LeftCosetSpace.mk H q.out.val from D.normOne_repr q,
      D.quotientDiagonal_mk b hθ hb hω hωΓ hωZ hs, intermediateDiagonal_top]
  have htop : D.integrated b ω s f.val t = w₀ ω s f.val z Set.univ t := by
    rw [integrated, ← he.integral_comp' (kQ t ω f.val s)]
    exact (congrArg (fun v => ∫ q, v q ∂dm₁) heq).trans (hu Set.univ).2
  refine ⟨(he.integrable_comp_emb e.measurableEmbedding).mp (heq.symm ▸ (hu Set.univ).1), htop, ?_⟩
  let := indices D.reductive D.maximal b.perm
  rw [D.sum_weightedTerm b hθ hb hω hωΓ hωZ hs f z t hu, htop,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ Set.univ)]
  rfl

end Langlands.TraceFormula.Ordinary.Truncation.Data
