import Langlands.Stabilization.StandardModel.SigmaStatement

/-! # From individual components to unions -/

namespace Langlands.Stabilization.StandardModel.SigmaUnionReduction

open Endoscopy.Parameter Coefficient
open scoped Classical
noncomputable section

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {U V : Set (ComplexGL n)}

/-- Conjugation carrying the first torus to the second. -/
def Carries (T T' : Subgroup (ComplexGL n)) (a : ComplexGL n) : Prop :=
  ∀ y, y ∈ T ↔ a * y * a⁻¹ ∈ T'

/-- Conjugacy under the neutral group, also applied to the translate
of a maximal torus by an element of the full group. -/
def TorusConjugacy : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H →
    ∀ T T' : BasedTorus H, ∀ g ∈ H, ∃ a ∈ neutral H, Carries T.T T'.T (a * g)

theorem inverse_carries {T T' : Subgroup (ComplexGL n)} {a} (ha : Carries T T' a) :
    Carries T' T a⁻¹ := by
  intro y
  simpa [mul_assoc] using (ha (a⁻¹ * y * a)).symm

theorem normalizer_map {T T' : Subgroup (ComplexGL n)} {a b x}
    (ha : Carries T T' a) (hb : Carries T T' b) (hx : x ∈ Subgroup.normalizer (T : Set _)) :
    a * x * b⁻¹ ∈ Subgroup.normalizer (T' : Set _) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro y
  have h := ((inverse_carries hb y).trans (Subgroup.mem_normalizer_iff.mp hx _)).trans (ha _)
  simpa [mul_assoc] using h

private theorem size_le (D : WeylFibre G U) (D' : WeylFibre G V) {a b}
    (ha : Carries D.base.T D'.base.T a) (hb : Carries D.base.T D'.base.T b)
    (hmap : ∀ x ∈ U, a * x * b⁻¹ ∈ V) : weylSize D ≤ weylSize D' := by
  let _ := D.finite
  let _ := D'.finite
  have ht (w : D.W) := D'.complete _ (hmap _ (D.mem w).1) (normalizer_map ha hb (D.mem w).2)
  let f := fun w => Classical.choose (ht w).exists
  have hf (w) : (D'.rep (f w))⁻¹ * (a * D.rep w * b⁻¹) ∈ D'.base.T :=
    Classical.choose_spec (ht w).exists
  apply Fintype.card_le_of_injective f
  intro i j hij
  have hi := hf i
  rw [hij] at hi
  have h := D'.base.T.mul_mem (D'.base.T.inv_mem hi) (hf j)
  have hm : (D.rep i)⁻¹ * D.rep j ∈ D.base.T := by
    apply (hb _).mpr
    simpa [mul_assoc] using h
  exact (D.complete _ (D.mem j).1 (D.mem j).2).unique hm (by simp)

/-- Equality of Weyl cardinalities with independent choices of tori. -/
theorem size_component (h : TorusConjugacy) (hr : Reductive G) {g} (hg : g ∈ G)
    (D : WeylFibre G (Component G g)) (D₀ : WeylFibre G (neutral G)) :
    weylSize D = weylSize D₀ := by
  obtain ⟨a, ha, hat⟩ := h G hr D.base D₀.base 1 G.one_mem
  rw [mul_one] at hat
  obtain ⟨b, hb, hbt⟩ := h G hr D.base D₀.base g hg
  apply le_antisymm
  · apply size_le D D₀ hat hbt
    intro x hx
    simpa [mul_assoc] using (neutral G).mul_mem ha ((neutral G).mul_mem hx ((neutral G).inv_mem hb))
  · apply size_le D₀ D (inverse_carries hat) (inverse_carries hbt)
    intro x hx
    change a⁻¹ * x * (b * g)⁻¹⁻¹ * g⁻¹ ∈ neutral G
    simpa [mul_assoc] using (neutral G).mul_mem ((neutral G).inv_mem ha) ((neutral G).mul_mem hx hb)

theorem same {x y : ComplexGL n} : Component G x = Component G y ↔ x ∈ Component G y := by
  constructor
  · intro h
    rw [← h]
    simp [Component]
  intro h
  ext z
  constructor
  · intro hz
    simpa [Component, mul_assoc] using (neutral G).mul_mem hz h
  · intro hz
    simpa [Component, mul_assoc] using (neutral G).mul_mem hz ((neutral G).inv_mem h)

theorem right_mul {x z} (hx : x ∈ G) (hz : z ∈ neutral G) :
    Component G (x * z) = Component G x := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact same.mpr ⟨_, Subgroup.Normal.conj_mem (inferInstance :
    (Subgroup.connectedComponentOfOne G).Normal) t ht (⟨x,hx⟩ : G), rfl⟩

/-- Restrict both the representatives and their actions to one component. -/
def restrict (hU : ComponentUnion G U) (D : WeylFibre G U) {g} (hg : g ∈ U) :
    WeylFibre G (Component G g) where
  base := D.base
  W := {w : D.W // Component G (D.rep w) = Component G g}
  finite := by letI := D.finite; infer_instance
  rep w := D.rep w.val
  mem w := ⟨same.mp w.property, (D.mem w.val).2⟩
  complete x hx hn := by
    have hux := hU.2 g hg hx
    obtain ⟨w,hw,hu⟩ := D.complete x hux hn
    have he := right_mul (hU.1 (D.mem w).1) (D.base.le hw)
    rw [mul_inv_cancel_left] at he
    refine ⟨⟨w, he.symm.trans (same.mpr hx)⟩, hw, ?_⟩
    exact fun v hv => Subtype.ext (hu v.val hv)
  action w := D.action w.val
  induced w := D.induced w.val

private theorem restrict_ell (hU : ComponentUnion G U) {R} (hR : EllReps G U R) {g} (hg : g ∈ U) :
    EllReps G (Component G g) (R.filter fun s => Component G s = Component G g) := by
  constructor
  · intro r hr
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hr
    exact ⟨same.mp he, (hR.1 r hr).2⟩
  · intro s hs hell
    have hsu := hU.2 g hg hs
    obtain ⟨r, ⟨hr, a, ha, har⟩, hu⟩ := hR.2 s hsu hell
    have he : Component G r = Component G g := by
      rw [← har, mul_assoc]
      have hm : Component G (a * (s * a⁻¹)) = Component G (s * a⁻¹) :=
        same.mpr (by
          change a * (s * a⁻¹) * (s * a⁻¹)⁻¹ ∈ neutral G
          rwa [mul_inv_cancel_right])
      exact hm.trans ((right_mul (hU.1 hsu) ((neutral G).inv_mem ha)).trans (same.mpr hs))
    refine ⟨r, ⟨Finset.mem_filter.mpr ⟨hr,he⟩, a,ha,har⟩, ?_⟩
    intro r' hr'
    exact hu r' ⟨(Finset.mem_filter.mp hr'.1).1, hr'.2⟩

private def summand (D : WeylFibre G U) (w : D.W) : ℝ :=
  if (D.action w - 1).det ≠ 0 then
    (rootSign D.base.positive (D.action w) : ℝ) * ((D.action w - 1).det.natAbs : ℝ)⁻¹
  else 0

private theorem i_eq (D : WeylFibre G U) :
    let _ := D.finite
    iWeight D = (weylSize D : ℝ)⁻¹ * ∑ w, summand D w := by
  let _ := D.finite
  simp [iWeight, weylWeight, weylSize, summand, Finset.sum_filter]
  left
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (D.action i - 1).det = 0 <;> simp [hi]

private theorem union_eq (D : WeylFibre G U) (D₀ : WeylFibre G (neutral G)) :
    let _ := D.finite
    unionWeight D D₀ = (weylSize D₀ : ℝ)⁻¹ * ∑ w, summand D w := by
  let _ := D.finite
  rw [unionWeight, i_eq]
  by_cases hz : weylSize D = 0
  · have : IsEmpty D.W := Fintype.card_eq_zero_iff.mp hz
    simp
  have hn : (weylSize D : ℝ) ≠ 0 := by exact_mod_cast hz
  rw [div_eq_mul_inv, mul_comm _ (weylSize D₀ : ℝ)⁻¹, mul_assoc, ← mul_assoc _ _ (∑ w, summand D w),
    mul_inv_cancel₀ hn, one_mul]

private theorem restrict_sum (hU : ComponentUnion G U) (D : WeylFibre G U) {g} (hg : g ∈ U) :
    let _ := D.finite
    let E := restrict hU D hg
    let _ := E.finite
    (∑ w, summand E w) = ∑ w : D.W with Component G (D.rep w) = Component G g, summand D w := by
  let _ := D.finite
  have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
    (p := fun w => Component G (D.rep w) = Component G g) (summand D)
  rw [Finset.subtype_univ] at h
  exact h

/-- With the identity-component denominator the comparison is additive
over arbitrary unions, including the empty set. -/
theorem union_of_component (ht : TorusConjugacy) {σ : Sigma}
    {H : Subgroup (ComplexGL n)} (hr : Reductive H)
    {S : Set (ComplexGL n)} (hS : ComponentUnion H S)
    (hc : ∀ g ∈ S, ∀ (D : WeylFibre H (Component H g)) R, EllReps H (Component H g) R →
      iWeight D = eWeight σ H R)
    (D : WeylFibre H S) (D₀ : WeylFibre H (neutral H)) (R) (hR : EllReps H S R) :
    unionWeight D D₀ = eWeight σ H R := by
  let _ := D.finite
  let I := (Finset.univ.image D.rep ∪ R).image (Component H)
  have hw (w : D.W) (_ : w ∈ Finset.univ) : Component H (D.rep w) ∈ I :=
    Finset.mem_image.mpr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ w)), rfl⟩
  have he (r) (hr' : r ∈ R) : Component H r ∈ I :=
    Finset.mem_image.mpr ⟨_, Finset.mem_union_right _ hr', rfl⟩
  have hw' := Finset.sum_fiberwise_of_maps_to (g := fun w => Component H (D.rep w))
    hw (summand D)
  have he' := Finset.sum_fiberwise_of_maps_to (g := Component H) he
    (fun s => (componentOrder (cent H s) : ℝ)⁻¹ * σ (neutral (cent H s)))
  rw [union_eq, ← hw', Finset.mul_sum, eWeight, ← he']
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hC
  have hgs : g ∈ S := by
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hg
      exact (D.mem w).1
    · exact (hR.1 g hg).1
  have h := hc g hgs (restrict hS D hgs) _ (restrict_ell hS hR hgs)
  rw [i_eq, size_component ht hr (hS.1 hgs) _ D₀, restrict_sum] at h
  exact h

theorem sigmaUnion_of_component (ht : TorusConjugacy) {σ : Sigma}
    (hc : SigmaComponent σ) : SigmaUnion σ := by
  intro m H hr S hS
  exact union_of_component ht hr hS (fun g hg => hc H hr g (hS.1 hg))

end
end Langlands.Stabilization.StandardModel.SigmaUnionReduction
