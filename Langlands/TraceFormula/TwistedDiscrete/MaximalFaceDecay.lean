import Langlands.TraceFormula.TwistedDiscrete.MaximalFaceRadial
import Langlands.Stabilization.Spectral.BoundaryRestriction

/-! # From two radial bounds to decaying boundary eigensections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

variable {F : Type} [Field F] [NumberField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] {𝓓 : InductionData F G}
  {Y : InducingParabolic 𝓓 M} {Γ : Subgroup (AdelicGroupPoints F G)}
  (R : Y.RealizedAction 1 Γ) {n : ℕ}
local notation "A" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "Z" => normOneTangent 𝓓.hsmooth 𝓓.hG
local notation "Ω" => normOneSubgroup F M × 𝓓.K
local notation "dm" => Measure.restrict (Measure.haar : Measure (normOneSubgroup F M))
  (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M) (isDiscrete_rationalNormOneSubgroup F M))
set_option quotPrecheck false in
local notation "μ" => Measure.prod dm (compactHaarProbability F G 𝓓.K Y.hK.isCompact)
local notation "B" => Lp ℂ 2 μ

/-- An expansion at finitely many thresholds in boundary eigensections of the
induced action. Coefficients outside the finite support are extended by zero. -/
def HasDecayingEigenSections (X : Fin n → smoothModel F 𝓓.d) (U : OpenSubgroup Hf)
    (d s : ℝ) (p : Ω → ℝ → ℂ) : Prop :=
  ∃ (P : Finset ℝ) (r : ℝ → ℝ) (b : ℝ → B),
    (∀ q, 0 < r q) ∧ (∀ q, q ∉ P → b q = 0) ∧
    (∀ q ∈ P, r q < d ∧ s + r q ^ 2 = q) ∧
    (∀ q : ℝ, IsBoundaryEigenSection R 𝓓.hsmooth (Z ∘ X) U (b q) (q : ℂ)) ∧
    ∀ t : ℝ, ∀ᵐ y ∂μ, p y t = (∑ q ∈ P, Real.exp (-r q * t) • b q : B) y

include R in
private theorem section_vanish {φ : A → ℂ} {x : Y.Space}
    (h : Y.IsSection x φ) (hx : x = 0) : φ = 0 := by
  obtain ⟨w, hw, he⟩ := (R.model.graph _ _).mpr h
  have hw' : w = 0 := Subtype.ext (hw.trans hx)
  simpa only [hw', map_zero, Submodule.coe_zero, MonoidHom.one_apply, Circle.coe_one, one_mul]
    using he.symm

variable {X : Fin n → smoothModel F 𝓓.d} {d s : ℝ}

private theorem chain_boundary {r : ℂ} {x : ℕ → Y.Space} {φ : ℕ → A → ℂ}
    (he : HasRadialEigenchain 𝓓.hsmooth (Z ∘ X) R.ρ s r x)
    (hφ : ∀ k, Y.IsSection (x k) (φ k)) (m : ℕ) (t : ℝ) (y : Ω) :
    Complex.exp (-r * t) * (∑ k ∈ Finset.range (m + 1),
      (t : ℂ) ^ k / k.factorial * Y.boundaryRestriction (φ k) y) =
      Real.exp (-r.re * t) • Y.boundaryRestriction (φ 0) y := by
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    by_cases hx : x 0 = 0
    · simp [section_vanish R (hφ 0) hx, InducingParabolic.boundaryRestriction]
    rw [Complex.real_smul, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      he.real_rate R.right.norm hx]
  · intro k _ hk
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [section_vanish R (hφ _) (he.vanish R.right.norm l), InducingParabolic.boundaryRestriction]
  · simp

private theorem group_sections {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {I : Type} [Fintype I] (v : I → ℝ) (x : I → Y.Space)
    (φ : I → A → ℂ) (L : Y.Space →L[ℂ] B) (hL : Y.IsBoundaryRestriction L)
    (hφ : ∀ j, Y.IsSection (x j) (φ j))
    (hU : ∀ j, ∀ u ∈ U, ∀ g, φ j (g * ofFinite F G u) = φ j g)
    (he : ∀ j, SmoothEigenrow 𝓓.hsmooth (Z ∘ X) R.ρ (x j) ((v j : ℝ) : ℂ)) (q : ℝ) :
    IsBoundaryEigenSection R 𝓓.hsmooth (Z ∘ X) U (∑ j with v j = q, L (x j)) (q : ℂ) := by
  let W := Finset.univ.filter fun j => v j = q
  have hsec : Y.IsSection (∑ j ∈ W, x j) (∑ j ∈ W, φ j) := by
    choose w hw hw' using fun j => (R.model.graph _ _).mpr (hφ j)
    apply (R.model.graph _ _).mp
    refine ⟨∑ j ∈ W, w j, ?_, ?_⟩
    · simp only [Submodule.coe_sum, hw]
    · rw [map_sum]
      simp only [Submodule.coe_sum, hw', MonoidHom.one_apply, Circle.coe_one, one_mul]
  refine ⟨_, _, hsec, ?_, ?_, ?_⟩
  · have h := hL hsec
    rw [map_sum] at h
    exact h
  · intro u hu g
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => hU j u hu g
  · apply (smoothEigenblock 𝓓.hsmooth (Z ∘ X) R.ρ (q : ℂ)).sum_mem
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact he j

/-- Two scalar ray estimates cut the expansion to a strip. Smooth induction and
symmetry then remove all polynomial factors before grouping equal thresholds. -/
theorem HasInducingRadialExpansion.decay {U : OpenSubgroup Hf} {p : Ω → ℝ → ℂ}
    (hs : InducedFormSmoothStatement)
    (hb : BoundaryRestrictionStatement) (h : HasInducingRadialExpansion Y X U s p)
    (hbound : ∀ᵐ y ∂μ, HasRadialL2Bound d (p y)) :
    HasDecayingEigenSections R X U d s p := by
  obtain ⟨r, m, a, hn, hu, hrec, hp⟩ := h
  let z := fun j : r => j.val
  let I := radialStrip z d
  have hch (j : I) : HasRadialFormChain Y (Z ∘ X) s (z j) (fun k => (a j k).val) := by
    refine ⟨(mem_radialStrip.mp j.property).1, ⟨m + 1, fun k hk => ?_⟩,
      fun k => (a j k).property, fun k => ?_⟩
    · exact congrArg (fun u : inducingForms Y => u.val) (hn j k hk)
    · exact hrec j k
  choose x hx hsec using fun j => (hch j).exists_sections Y R.right hs
  obtain ⟨L, hL, -⟩ := (hb Y).1
  let v (j : I) := (z j).re
  let q (j : I) := s + v j ^ 2
  let P := Finset.univ.image q
  let rate (l : ℝ) := if l ∈ P then Real.sqrt (l - s) else 1
  let b (l : ℝ) : B := ∑ j with q j = l, L (x j 0)
  have hvs (j : I) : 0 < v j ∧ v j < d := mem_radialStrip.mp j.property
  have hq (j : I) : q j ∈ P := Finset.mem_image_of_mem q (Finset.mem_univ j)
  have hr (j : I) : rate (q j) = v j := by
    rw [show rate (q j) = Real.sqrt (q j - s) from ite_eq_left (hq j)]
    simp only [q, add_sub_cancel_left, Real.sqrt_sq (hvs j).1.le]
  refine ⟨P, rate, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases hl : l ∈ P
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
      exact (hr j).symm ▸ (hvs j).1
    · simp [rate, hl]
  · intro l hl
    apply Finset.sum_eq_zero
    intro j hj
    exact (hl ((Finset.mem_filter.mp hj).2 ▸ hq j)).elim
  · intro l hl
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    rw [hr]
    exact ⟨(hvs j).2, rfl⟩
  · exact group_sections R q (fun j => x j 0) (fun j => (a j 0).val) L hL
      (fun j => hsec j 0) (fun j => hu j 0) (fun j => (hx j).eigenrow R.right.norm)
  · intro t
    let f (j : I) : B := Real.exp (-v j * t) • L (x j 0)
    have hsum : ∑ l ∈ P, Real.exp (-rate l * t) • b l = ∑ j, f j := by
      refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := P) (g := q)
        (fun j _ => hq j) f)
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← (Finset.mem_filter.mp hj).2, hr]
    rw [hsum]
    have hval : ∀ᵐ y ∂μ, ∀ j : I, f j y =
        Real.exp (-v j * t) • Y.boundaryRestriction (a j 0).val y := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [Lp.coeFn_smul (Real.exp (-v j * t)) (L (x j 0)), hL (hsec j 0)] with y h₁ h₃
      exact h₁.trans (congrArg (Real.exp (-v j * t) • ·) h₃)
    filter_upwards [hbound, hval, Lp.coeFn_finsetSum Finset.univ f] with y hy hy' hy''
    rw [hp y] at hy ⊢
    rw [hy.restrict Subtype.val_injective t, hy'', Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy' j]
    exact chain_boundary R (hx j) (hsec j) m t y

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
