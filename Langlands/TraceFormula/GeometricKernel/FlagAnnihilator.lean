import Langlands.TraceFormula.GeometricKernel.FlagHeight
import Langlands.TraceFormula.GeometricKernel.RegularFlagOrbital

/-! # The character obstruction for regular geometric terms -/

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

/-- Inclusion of the centralizer in the ambient norm-one group into the
full adelic centralizer. -/
def regularCentralizerInclusion : (C) →* twistedCentralizer (adelicPointsIso F θ) (regularPoint s).val where
  toFun x := ⟨x.val.val,(mem_normOneCentralizer θ (regularPoint s) _).mp x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "j₀" => regularCentralizerInclusion s

/-- Common zero subgroup for the height shifts of all incident flags. -/
def flagHeightKernel : Subgroup (C) where
  carrier := {a | ∀ I (q : incidentFlags b I s), λ₀ I q (j₀ a) = 0}
  one_mem' I q := flagHeight_rational D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb hθ s I q (one_mem (Γ))
  mul_mem' {a c} ha hc I q := by
    rw [map_mul,flagHeight_mul,ha I q,hc I q,zero_add]
  inv_mem' {a} ha I q := by
    have h := flagHeight_mul D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction hb hθ s I q (j₀ a) (j₀ a⁻¹)
    rw [← map_mul,mul_inv_cancel,ha I q,zero_add] at h
    exact h.symm.trans (flagHeight_rational D.reductive D.maximal D.generic D.reflections b
      D.iwasawa D.restriction hb hθ s I q (one_mem (Γ)))

local notation "N" => D.flagHeightKernel b hθ hb s

theorem isClosed_flagHeightKernel : IsClosed (N : Set (C)) := by
  change IsClosed {a : C | ∀ I (q : incidentFlags b I s), λ₀ I q (j₀ a) = 0}
  simp only [Set.ofPred_forall]
  have hj : Continuous (j₀) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  exact isClosed_iInter fun I => isClosed_iInter fun q => isClosed_eq
    ((continuous_flagHeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction hb hθ s I q).comp hj) continuous_const

theorem rational_le_flagHeightKernel : (Δ) ≤ N := by
  intro a ha I q
  exact flagHeight_rational D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction hb hθ s I q ((mem_rationalNormOneSubgroup_iff_val _).mp ha)

theorem flagWeight_mul_kernel {a : C} (ha : a ∈ N) (c : C) (g : A) (p : V D.torus) :
    W p (regularPoint s).val ((c * a).val.val * g) = W p (regularPoint s).val (c.val.val * g) := by
  change W p (regularPoint s).val ((j₀ (c * a)).val * g) = W p (regularPoint s).val ((j₀ c).val * g)
  have h (I) (q : incidentFlags b I s) : λ₀ I q (j₀ (c * a)) = λ₀ I q (j₀ c) := by
    rw [map_mul,flagHeight_mul,ha I q,add_zero]
  simp only [flagWeight_centralizer D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction hb hθ s, h]

variable {ω : AdelicGroupPoints F G →* Circle}
  (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  {a : twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))}
  (ha : a ∈ D.flagHeightKernel b hθ hb s) (hne : ω a.val.val ≠ 1)

local notation "density" => centralizerFlagDensity D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

include hΓ ha hne in
set_option maxHeartbeats 1100000 in
/-- A character nontrivial on the common kernel kills the fiber integral
for every compatible choice of measures. -/
theorem centralizerFlagWeight_eq_zero (M : OrbitalMeasures θ (regularPoint s)) (x : H) (p : V D.torus) :
    weight p (regularPoint s) ω M x = 0 := by
  let w := density p (regularPoint s) ω x
  let z : ℂ := ω a.val.val
  have hz : z ≠ 1 := fun h => hne (Circle.coe_eq_one.mp h)
  have hw (c : C) : w (leftQuotientMap (Δ) (c * a)) = w (leftQuotientMap (Δ) c) * z := by
    dsimp only [w,z]
    rw [centralizerFlagDensity_mk D.reductive D.maximal D.generic D.reflections b D.iwasawa
      D.restriction p (regularPoint s) ω hb hΓ,centralizerFlagDensity_mk D.reductive D.maximal
      D.generic D.reflections b D.iwasawa D.restriction p (regularPoint s) ω hb hΓ]
    rw [Subgroup.coe_mul (H) (c * a).val x, D.flagWeight_mul_kernel b hθ hb s ha c]
    simp only [Subgroup.coe_mul,map_mul,Circle.coe_mul]
    ring
  change (∫ q, w q ∂M.rational) = 0
  have h : (∫ q, w q ∂M.rational) * z = ∫ q, w q ∂M.rational := by
    rw [← integral_mul_const]
    refine Eq.trans ?_ ((M.rational_compatible.right_invariant a).integral_comp
      (rightTranslate (Δ) a).toMeasurableEquiv.measurableEmbedding w)
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    obtain ⟨c,rfl⟩ := Quotient.exists_rep q
    exact (hw c).symm
  exact (mul_eq_zero.mp (show (∫ q, w q ∂M.rational) * (z - 1) = 0 by
    rw [mul_sub,h,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hz)

include hΓ ha hne in
theorem regularFlagOrbital_eq_zero (M : OrbitalMeasures θ (regularPoint s)) (f : A → ℂ)
    (p : V D.torus) : D.regularFlagOrbital b ω s M f p = 0 := by
  unfold regularFlagOrbital flagOrbitalTerm
  apply integral_eq_zero_of_ae
  refine ae_of_all _ fun q => ?_
  unfold flagOrbitalFunction weightedDescent
  exact mul_eq_zero_of_left (D.centralizerFlagWeight_eq_zero b hθ hb s hΓ ha hne M q.out p) _

include hΓ ha hne in
/-- The whole polynomial of the regular class vanishes if the character
is nontrivial on the kernel of the incident flag heights. -/
theorem integrated_regular_eq_zero (hω : Continuous ω) (hZ : ∀ x ∈ canonicalSubgroup F G, ω x = 1)
    (f : tests F G) : D.integrated b ω (regularClass s).val f.val = 0 := by
  obtain ⟨M⟩ := regularOrbitalMeasures s D.reductive
  exact (D.regularFlagOrbital_continues b hθ hb hω hΓ hZ s M f).unique
    ⟨Submodule.zero_mem _,0,fun p _ => D.regularFlagOrbital_eq_zero b hθ hb s hΓ ha hne M f.val p⟩

end Langlands.TraceFormula.Ordinary.Truncation.Data
