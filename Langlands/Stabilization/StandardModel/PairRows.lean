import Langlands.Stabilization.StandardModel.PairOrbits

/-! Regrouping an elliptic sum by simultaneous conjugacy. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CommutingPair

open Endoscopy.Parameter Coefficient SigmaRecursion ConnectedTransversal

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t u : ComplexGL n}
  {T : Finset (ComplexGL n)}

theorem section_conj (ha : Algebraic G) (hu : u ∈ G) (ht : t ∈ sectionAt G s u)
    (he : Elliptic (full G s) t) (a : cent G s) :
    a.val*t*a.val⁻¹ ∈ sectionAt G s u ∧ Elliptic (full G s) (a.val*t*a.val⁻¹) := by
  have h := le G s a.property
  refine ⟨⟨(full G s).mul_mem ((full G s).mul_mem h ht.1) ((full G s).inv_mem h),
    conj_component hu ht.2 a.property.1⟩,?_⟩
  have h' := transport_ell ha a.property.1 ht.1 he
  rwa [mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_singleton_iff.mp a.property.2)] at h'

theorem fibre_weight (ha : Algebraic G) (hu : u ∈ G)
    (hT : EllReps (full G s) (sectionAt G s u) T) (ht : t ∈ T) :
    (componentOrder (cent G s) : ℝ)⁻¹ *
      ∑ y ∈ T with label G s y = label G s t, OrbitCount.term (cent (full G s) y) =
      value G (label G s t) := by
  let I := T.filter (fun y => label G s y = label G s t)
  choose x hx using fun i : I => fibre.mp (Finset.mem_filter.mp i.property).2
  have hh (a : cent G s) :
      ∃! i, (x i).val*t*(x i).val⁻¹ ∈ orbit (cent G s) (a.val*t*a.val⁻¹) := by
    have h := section_conj ha hu (hT.1 t ht).1 (hT.1 t ht).2 a
    obtain ⟨y,⟨hy,b,hb,hby⟩,huniq⟩ := hT.2 _ h.1 h.2
    rw [CommutingPair.connected] at hb
    have hm : y ∈ I := by
      refine Finset.mem_filter.mpr ⟨hy,fibre.mpr ⟨⟨b,neutral_le_self _ hb⟩*a,?_⟩⟩
      change b*a.val*t*(b*a.val)⁻¹ = y
      rw [← hby]
      group
    refine ⟨⟨y,hm⟩,?_,?_⟩
    · dsimp only
      rw [hx]
      exact ⟨b,hb,hby⟩
    · intro i hi
      rw [hx] at hi
      obtain ⟨c,hc,he⟩ := hi
      exact Subtype.ext (huniq i.val ⟨(Finset.mem_filter.mp i.property).1,c,
        by rwa [CommutingPair.connected],he⟩)
  have h := OrbitCount.weight (ComponentCentralizer.algebraic ha s) x hh
  rw [value_label]
  refine Eq.trans (congrArg ((componentOrder (cent G s) : ℝ)⁻¹ * ·) ?_) h
  change ∑ y ∈ I, OrbitCount.term (cent (full G s) y) = _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro i _
  rw [hx]
  exact congrArg OrbitCount.term (show cent (full G s) i.val = cent (cent G s) i.val by
    rw [cent,CommutingPair.connected]
    rfl)

theorem row (ha : Algebraic G) (hu : u ∈ G)
    (hT : EllReps (full G s) (sectionAt G s u) T) :
    (componentOrder (cent G s) : ℝ)⁻¹ * eWeight constants (full G s) T =
    ∑ p ∈ T.image (label G s), value G p := by
  have h := Finset.sum_fiberwise_of_maps_to (g := label G s)
    (s := T) (t := T.image (label G s)) (fun _ => Finset.mem_image_of_mem _)
    (fun y => OrbitCount.term (cent (full G s) y))
  change _ * (∑ y ∈ T, OrbitCount.term (cent (full G s) y)) = _
  rw [← h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hp
  exact fibre_weight ha hu hT ht

end Langlands.Stabilization.StandardModel.CommutingPair
