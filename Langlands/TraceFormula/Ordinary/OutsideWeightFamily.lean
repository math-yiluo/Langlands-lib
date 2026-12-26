import Langlands.TraceFormula.Ordinary.OutsideRepresentatives

/-! # The half-shift formula on weight coordinates -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P Q S : Finset E} {k : E → ℝ}

namespace Chamber

/-- Retain the weight vectors in the Levi subsystem. -/
def activeWeights (W : Finset a) (L : Submodule ℝ E) :=
  W.filter fun w : a => (w : E) ∈ Lᗮ

/-- Use a single pair of normalizing factors for each distinct weight. -/
def weightFamily (W : Finset a) (k : E → ℝ) (L : Submodule ℝ E) (f : a → PartialL)
    (x : E) : Family a := fun Q Λ =>
  let g := select (Q.image (scaledRoot a k)) f (fun w => (f w).reflect)
  (ratio (activeWeights W L) g (fun w => ⟪(w : E), x⟫))⁻¹ *
    ratio (activeWeights W L) g (fun w => ⟪(w : E), x⟫ + Λ w / 2)

theorem scaledRoot_mem_image (hk : ∀ β, 0 < k β) {y : E} (hy : y ∈ a)
    {w : a} (hw : w ∈ R.image (scaledRoot a k)) :
    w ∈ (posSet R y).image (scaledRoot a k) ↔ 0 < ⟪(w : E), y⟫ := by
  constructor
  · intro h
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp h
    exact (scaledRoot_pos hk hy (mem_posSet.mp hβ).1).mp hβ
  · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hw
    exact fun h => Finset.mem_image_of_mem _ ((scaledRoot_pos hk hy hβ).mpr h)

theorem value_weight (hk : ∀ β, 0 < k β) (hS : S ⊆ R) (hi : Set.InjOn (scaledRoot a k) S)
    (hQ : Q ∈ parabolics R a) (f : a → PartialL) {t : E → ℝ} {u : a → ℝ}
    (hu : ∀ β, u (scaledRoot a k β) = k β * t β) (s : ℂ) :
    value S (select Q (pull hk f) (fun β => (pull hk f β).reflect)) t s =
    value (S.image (scaledRoot a k)) (select (Q.image (scaledRoot a k)) f
      (fun w => (f w).reflect)) u s := by
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hQ
  rw [value_image hk hS hi hy.1 f hu]
  refine Finset.prod_congr rfl fun w hw => ?_
  have hw' := Finset.image_mono hS (f := scaledRoot a k) hw
  simp only [select, Finset.mem_filter, and_iff_right hw, scaledRoot_mem_image hk hy.1 hw']

theorem weightFamily_eq (hk : ∀ β, 0 < k β) (hle : L ≤ a) (hS : S ⊆ R)
    (hi : Set.InjOn (scaledRoot a k) S) (hQ : Q ∈ parabolics (subsystem R L) a)
    (f : a → PartialL) (x : E) (Λ : StrongDual ℝ a) :
    weightFamily (S.image (scaledRoot a k)) k L f x Q Λ =
    halfShift a (S ∩ subsystem R L) (pull hk f) (fun β => (pull hk f β).reflect) x Q Λ := by
  have hj : Set.InjOn (scaledRoot a k) ↑(S ∩ subsystem R L) :=
    hi.mono (fun _ h => (Finset.mem_inter.mp h).1)
  have hx (β : E) : ⟪(scaledRoot a k β : E), x⟫ = k β * coord a x β := real_inner_smul_left _ _ _
  have hx' (β : E) : ⟪(scaledRoot a k β : E), x⟫ + Λ (scaledRoot a k β) / 2 =
      k β * (coord a x β + Λ (restrictedRoot a β) / 2) := by
    rw [hx, scaledRoot, map_smul, smul_eq_mul, mul_add, mul_div_assoc]
  simp only [weightFamily, activeWeights, halfShift, ratio,
    value_weight hk Finset.inter_subset_right hj hQ f (t := coord a x)
      (u := fun w => ⟪(w : E), x⟫) hx,
    value_weight hk Finset.inter_subset_right hj hQ f
      (t := fun β => coord a x β + Λ (restrictedRoot a β) / 2)
      (u := fun w => ⟪(w : E), x⟫ + Λ w / 2) hx', image_active hk hle hS]

end Chamber

namespace Satake
open Chamber

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {D : ↥(P.image (scaledRoot a k)) → Weight U} [MeasurableSpace E] [BorelSpace E]

/-- The Levi limit in terms of the weight coordinates alone. -/
theorem weight_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a)
    {f : a → PartialL} (hf : Products D p f) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ w ∈ activeWeights (P.image (scaledRoot a k)) L, ⟪(w : E), (x : E)⟫ ∈ (f w).domain) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (weightFamily (P.image (scaledRoot a k)) k L f x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (distinct R hk D p hp L x)) := by
  obtain ⟨S, hS, hi, he⟩ := exists_representatives a k P
  have hle := ((mem_leviSpaces_iff hR ha L).mp hL).1
  have hSR : S ⊆ R := fun _ hb => (chamber_root hP (hS hb)).1
  have heq (Λ : StrongDual ℝ a) : cM (subsystem R L) a
      (weightFamily (P.image (scaledRoot a k)) k L f x) Λ = cM (subsystem R L) a
      (halfShift a (S ∩ subsystem R L) (Chamber.pull hk f)
        (fun β => (Chamber.pull hk f β).reflect) x) Λ := by
    rw [← he]
    exact Finset.sum_congr rfl fun Q hQ =>
      congrArg (· * _) (weightFamily_eq hk hle hSR hi hQ f x Λ)
  simp only [heq]
  apply distinct_limit hR ha hP hk hp hL hS hi he hf
  intro β hβ hv
  have hw : scaledRoot a k β ∈ activeWeights (P.image (scaledRoot a k)) L :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hS hβ), Lᗮ.smul_mem (k β) hv⟩
  have hc : ⟪(scaledRoot a k β : E), (x : E)⟫ = k β * coord a x β := real_inner_smul_left _ _ _
  have hh := hx _ hw
  rw [hc] at hh
  simp only [Chamber.pull, PartialL.domain, PartialL.good, Set.mem_inter_iff,
    Set.mem_ofPred_eq, PartialL.rescale_line]
  exact hh

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
