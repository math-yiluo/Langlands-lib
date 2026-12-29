import Langlands.TraceFormula.GeometricKernel.CentralizerHaar

/-! # Linear forms on the relative centralizer space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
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
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "N" => D.flagHeightKernel b hθ hb s
local notation "E" => centralizerParameter s m
local notation "σ" => centralizerSection s m S
local notation "ℓ" => centralizerLog s m
local notation "j₀" => regularCentralizerInclusion s
local notation "λ₀" => flagHeight D.reductive D.maximal D.generic D.reflections b D.iwasawa
  D.restriction hb hθ s
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)

variable (I : Index b.perm) (q : incidentFlags b I s)

set_option maxHeartbeats 800000 in
/-- The heights of an incident flag, evaluated on the relative real space. -/
def flagLinear : (E) →L[ℝ] Relative b.perm I := by
  let f : (E) → Relative b.perm I := fun v => λ₀ I q (j₀ ((σ) v))
  have hmul (v w : E) : f (v + w) = f v + f w := by
    unfold f
    rw [centralizerSection_add,map_mul,flagHeight_mul]
  have hz : f 0 = 0 := by
    have h := hmul 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hj : Continuous (j₀) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  have hc : Continuous f := (continuous_flagHeight D.reductive D.maximal D.generic D.reflections
    b D.iwasawa D.restriction hb hθ s I q).comp (hj.comp (continuous_centralizerSection s m S))
  exact AddMonoidHom.toRealLinearMap ⟨⟨f,hz⟩,hmul⟩ hc

local notation "λ₁" => flagLinear D b hθ hb s m S

theorem flagLinear_apply (v : E) : λ₁ I q v = λ₀ I q (j₀ ((σ) v)) := rfl

set_option maxHeartbeats 800000 in
/-- Every flag height factors through the normalized logarithm. -/
theorem flagLinear_log (a : C) : λ₁ I q ((ℓ) a) = λ₀ I q (j₀ a) := by
  have hk : (σ) ((ℓ) a) * a⁻¹ ∈ N :=
    (D.centralizerLog_eq_iff b hθ hb s m _ _).mp (centralizerLog_section s m S ((ℓ) a)).symm
  have h := flagHeight_mul D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction hb hθ s I q (j₀ ((σ) ((ℓ) a) * a⁻¹)) (j₀ a)
  rw [← map_mul,inv_mul_cancel_right,hk I q,zero_add] at h
  exact h

theorem flagLinear_independent (S' : TorusSection (identityComponent m.Z)) :
    λ₁ I q = D.flagLinear b hθ hb s m S' I q := by
  apply ContinuousLinearMap.ext
  intro v
  have h := D.flagLinear_log b hθ hb s m S I q (centralizerSection s m S' v)
  rw [centralizerLog_section] at h
  exact h

/-- The simultaneous one-sided bounds on the linear coordinates. -/
def parameterRegion (B : ℝ) : Set (E) :=
  {v | ∀ I (q : incidentFlags b I s) o, λ₁ I q v o ≤ B}

local notation "U₁" => parameterRegion D b hθ hb s m S

theorem log_mem_parameterRegion_iff (a : C) (B : ℝ) :
    (ℓ) a ∈ U₁ B ↔ a ∈ D.flagHeightRegion b hθ hb s B := by
  simp only [parameterRegion,flagHeightRegion,Set.mem_ofPred_eq,flagLinear_log]

set_option maxHeartbeats 800000 in
theorem isCompact_parameterRegion (B : ℝ) : IsCompact (U₁ B) := by
  obtain ⟨K,hK,hsub,hcov⟩ := D.exists_compact_flagHeightRegion_representatives b hθ hb s B
  have he : U₁ B = (ℓ) '' K := by
    ext v
    constructor
    · intro hv
      have h := (D.log_mem_parameterRegion_iff b hθ hb s m S ((σ) v) B).mp (by
        rw [centralizerLog_section]; exact hv)
      obtain ⟨d,hd,hk⟩ := hcov _ h
      refine ⟨_,hk,?_⟩
      rw [centralizerLog_mul,centralizerLog_rational s m hd,zero_add,centralizerLog_section]
    · rintro ⟨a,ha,rfl⟩
      exact (D.log_mem_parameterRegion_iff b hθ hb s m S a B).mpr (hsub ha)
  rw [he]
  exact hK.image (continuous_centralizerLog s m)

theorem parameterRegion_zero : U₁ 0 = {0} := by
  ext v
  have h := D.log_mem_parameterRegion_iff b hθ hb s m S ((σ) v) 0
  rw [D.flagHeightRegion_zero,SetLike.mem_coe,← centralizerLog_eq_zero_iff s m,
    centralizerLog_section] at h
  exact h

set_option maxHeartbeats 800000 in
/-- The weight density as a character times the signed sum of strict
cones with linear shifts and affine constants. -/
theorem parameterDensity_affine (ω : A →* Circle) (p : V D.torus) (x : H) (v : E) :
    parameterDensity D b s m S ω p x v =
    letI := indices D.reductive D.maximal b.perm
    (ω ((σ) v).val.val : ℂ) * ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑' q : incidentFlags b I s,
        (strict b.perm I (λ₁ I q v + L₀ I (ht (t₀ I q * x.val) - p)) : ℂ) := by
  exact congrArg ((ω ((σ) v).val.val : ℂ) * ·) (flagWeight_centralizer D.reductive D.maximal
    D.generic D.reflections b D.iwasawa D.restriction hb hθ s (j₀ ((σ) v)) x.val p)

end Langlands.TraceFormula.Ordinary.Truncation.Data
