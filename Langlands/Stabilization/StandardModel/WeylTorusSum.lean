import Langlands.Stabilization.StandardModel.NormalizerOrbit

/-! Replacing the connected-component transversal by torus points. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.WeylTorusSum

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair WeylRestriction
  NormalizerOrbit ConnectedTransversal CentralQuotientReduction

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s t r : ComplexGL n}
  {R X : Finset (ComplexGL n)}

def weight (G : Subgroup (ComplexGL n)) (r t : ComplexGL n) :=
  (componentOrder (cent G t) : ℝ)⁻¹ * WeylExchange.average (full G t) (sectionAt G t r)

theorem invariant (hr : Reductive G) (hg : r ∈ G) (hs : s ∈ G) (h : Relevant G s)
    (ht : t ∈ orbit G s) : weight G r s = weight G r t := by
  obtain ⟨a,ha,rfl⟩ := ht
  unfold weight
  rw [EllipticIndependence.order (EllipticIndependence.carries_cent ha s),
    ConjugateTorus.section_average hr ha hs (torsion hs h) hg]

theorem meets (h : orbit G t = orbit G s) : t ∈ orbit G s := h ▸ self G t

theorem reindex (hr : Reductive G) (hg : r ∈ G) (hs : s ∈ G) (hR : Reps G s R)
    (hx : ∀ t ∈ X, t ∈ Component G s ∧ Relevant G t)
    (hm : ∀ u ∈ R, ∃ t ∈ X, t ∈ orbit G u)
    (C : ℕ) (hC : C ≠ 0) (c : ComplexGL n → ℕ)
    (hc : ∀ t ∈ X, (X.filter fun u => orbit G u = orbit G t).card * c t = C) :
    WeylExchange.sum G r R = (C : ℝ)⁻¹ * ∑ t ∈ X, (c t : ℝ) * weight G r t := by
  have hmap : ∀ t ∈ X, orbit G t ∈ R.image (orbit G) := by
    intro t ht
    obtain ⟨u,⟨hu,ho⟩,_⟩ := hR.2 t (hx t ht).1 (hx t ht).2
    exact Finset.mem_image.mpr ⟨u,hu,same ho⟩
  have hi : Set.InjOn (orbit G) (R : Set _) := by
    intro t ht u hu he
    exact (hR.2 u (hR.1 u hu).1 (hR.1 u hu).2).unique ⟨ht,meets he⟩ ⟨hu,self G u⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := orbit G) hmap,Finset.sum_image hi,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  let Y := X.filter fun t => orbit G t = orbit G u
  obtain ⟨v,hv,ho⟩ := hm u hu
  have hY : 0 < Y.card := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,same ho⟩⟩
  have eq (t) (ht : t ∈ X) (he : orbit G t = orbit G u) : Y.card * c t = C := by
    simpa only [Y,he] using hc t ht
  have hev := eq v hv (same ho)
  have he : ∑ t ∈ Y, (c t : ℝ) * weight G r t = ∑ _t ∈ Y, (c v : ℝ) * weight G r u := by
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
    rw [Nat.eq_of_mul_eq_mul_left hY ((eq t ht he).trans hev.symm),
      ← invariant hr hg (mem_group hs (hR.1 u hu).1) (hR.1 u hu).2 (meets he)]
  change weight G r u = (C : ℝ)⁻¹ * ∑ t ∈ Y, (c t : ℝ) * weight G r t
  rw [he,Finset.sum_const,nsmul_eq_mul,← mul_assoc (Y.card : ℝ),← Nat.cast_mul,hev,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hC),one_mul]

theorem component : Component G 1 = (neutral G : Set _) := by ext; simp [Component]

def Slice (P : BasedTorus G) (X : Finset (ComplexGL n)) : Prop :=
  ∀ t, t ∈ X ↔ t ∈ P.T ∧ Relevant G t

theorem slice (P : BasedTorus G) : ∃ X, Slice P X := by
  have hc : cent G 1 = neutral G := by ext; simp [cent,Subgroup.mem_centralizer_singleton_iff]
  have hl : P.T ≤ neutral (cent G 1) := by rw [hc,neutral_idem]; exact P.le
  have h := ComponentTransversal.finite_of_center (k := 1) (by decide) (by simp) P.chart hl
    (Relevant G) (full G) (fun t ht => by rw [one_mul]; exact contains P ht)
    (fun _ => inf_le_right) (fun _ h => h)
  exact ⟨h.toFinset,fun t => by simp [TorsionCoset.coset]⟩

theorem intersect (hr : Reductive G) (P : BasedTorus G) (hX : Slice P X)
    (ht : t ∈ neutral G) (h : Relevant G t) : ∃ u ∈ X, u ∈ orbit G t := by
  obtain ⟨k,hk,hp⟩ := (torsion (neutral_le_self _ ht) h).exists_pow_eq_one
  obtain ⟨a,ha,hu⟩ := TorsionContainment.into (TorusCentralizer.neutral_reductive hr)
    (neutral_idem G) (PairDiagonal.changeBase (neutral_idem G).symm P) ht hk hp
  exact ⟨_,(hX _).mpr ⟨hu,relevant_conj (neutral_le_self _ ha) h⟩,a,ha,rfl⟩

theorem multiplicity (hr : Reductive G) (D : WeylFibre G G) (hX : Slice D.base X)
    (ht : t ∈ X) : (X.filter fun u => orbit G u = orbit G t).card * count D (cent G t) =
      count D (neutral G) := by
  obtain ⟨ht,he⟩ := (hX t).mp ht
  have hf := torsion (neutral_le_self _ (D.base.le ht)) he
  let Y := X.filter fun u => orbit G u = orbit G t
  have hy : (Y : Set _) = points (TorusNormalizer.N (neutral G) D.base.T) t := by
    ext u
    change u ∈ X.filter _ ↔ _
    rw [Finset.mem_filter,hX u]
    constructor
    · exact fun h => conjugate hr D.base ht h.1.1 hf (meets h.2)
    · rintro ⟨a,rfl⟩
      exact ⟨⟨(Subgroup.mem_normalizer_iff.mp a.property.2 _).mp ht,
        relevant_conj (neutral_le_self _ a.property.1) he⟩,same ⟨a.val,a.property.1,rfl⟩⟩
  have h := regular_count hr D ht
  rw [← hy,Nat.card_coe_set_eq,Set.ncard_coe_finset] at h
  exact h

theorem nonzero (D : WeylFibre G G) : count D (neutral G) ≠ 0 := by
  let _ := D.finite
  obtain ⟨w,hw,_⟩ := D.complete 1 G.one_mem (Subgroup.one_mem _)
  exact (Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    D.base.le (by simpa using hw)⟩⟩).ne'

theorem torus (hr : Reductive G) (hg : r ∈ G) (D : WeylFibre G G) (hR : Reps G 1 R)
    (hX : Slice D.base X) : WeylExchange.sum G r R = (count D (neutral G) : ℝ)⁻¹ *
      ∑ t ∈ X, (count D (cent G t) : ℝ) * weight G r t := by
  apply reindex hr hg G.one_mem hR _ _ _ (nonzero D) _ (fun _ => multiplicity hr D hX)
  · rw [component]
    exact fun t ht => ⟨D.base.le ((hX t).mp ht).1,((hX t).mp ht).2⟩
  · intro u hu
    have hm := (hR.1 u hu).1
    rw [component] at hm
    exact intersect hr D.base hX hm (hR.1 u hu).2

def roots (P : BasedTorus G) (t : ComplexGL n) :=
  P.positive.filter (IsRoot (neutral (full G t)) P.chart)

theorem expand (hr : Reductive G) (D : WeylFibre G G) (hX : Slice D.base X)
    (ht : t ∈ X) (r : ComplexGL n) :
    let _ := D.finite
    (count D (cent G t) : ℝ) * weight G r t =
      ∑ w ∈ Finset.univ with D.rep w ∈ sectionAt G t r,
        term (roots D.base t) (D.action w) := by
  let _ := D.finite
  obtain ⟨hm,he⟩ := (hX t).mp ht
  have hn : (count D (cent G t) : ℝ) ≠ 0 := by
    exact_mod_cast right_ne_zero_of_mul (show _ ≠ 0 from
      (multiplicity hr D hX ht).symm ▸ nonzero D)
  have hf := torsion (neutral_le_self _ (D.base.le hm)) he
  obtain ⟨z,hz⟩ := D.base.chart.coord.surjective ⟨t,hm⟩
  have heq : (D.base.chart.coord z).val = t := congrArg Subtype.val hz
  subst t
  have hp : roots D.base (D.base.chart.coord z).val =
      D.base.positive.filter (fun α => torusCharacter α z = 1) := positive hr.1 D.base z
  unfold weight
  rw [contribution hr D z hf r,hp,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem double_sum (hr : Reductive G) (hg : r ∈ G) (D : WeylFibre G G) (hR : Reps G 1 R)
    (hX : Slice D.base X) :
    let _ := D.finite
    WeylExchange.sum G r R = (count D (neutral G) : ℝ)⁻¹ *
      ∑ w : D.W, ∑ t ∈ X with D.rep w ∈ sectionAt G t r,
        term (roots D.base t) (D.action w) := by
  let _ := D.finite
  rw [torus hr hg D hR hX]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := Finset.univ) (t := X)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [expand hr D hX ht r,Finset.sum_filter]

def fixed (D : WeylFibre G G) (w : D.W) :=
  D.base.T ⊓ Subgroup.centralizer {D.rep w}

theorem relevant (D : WeylFibre G G) (w : D.W) (hd : (D.action w - 1).det ≠ 0)
    (ht : t ∈ fixed D w) : Relevant G t := by
  let _ := D.finite
  let Z := EllipticLift.Z (full G t)
  have hn (z : Z) : z.val ∈ Subgroup.normalizer (D.base.T : Set _) :=
    Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun x hx =>
      Subgroup.mem_centralizer_iff.mp z.property.2 x (contains D.base ht.1 hx))
  choose f hf using fun z : Z => (D.complete z.val z.property.1.1 (hn z)).exists
  change Finite Z
  by_contra h
  let _ : Infinite Z := ⟨h⟩
  apply (InfiniteCenter.ratios f Subtype.val Subtype.val_injective ?_).not_finite
    (InfiniteCenter.fixed_finite D w hd)
  intro x y he
  have hx := hf x
  rw [he] at hx
  refine ⟨by simpa [mul_assoc] using D.base.T.mul_mem (D.base.T.inv_mem hx) (hf y),?_⟩
  have hm : D.rep w ∈ full G t := ⟨(D.mem w).1,Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_singleton_iff.mp ht.2).symm⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (Subgroup.mem_centralizer_iff.mp (Z.mul_mem (Z.inv_mem x.property) y.property).2 _ hm).symm

def fixedWeight (D : WeylFibre G G) (w : D.W) : ℝ :=
  if hd : (D.action w - 1).det ≠ 0 then
    let _ : Finite (fixed D w) := InfiniteCenter.fixed_finite D w hd
    let _ := Fintype.ofFinite (fixed D w)
    (∑ t : fixed D w, (rootSign (roots D.base t.val) (D.action w) : ℝ)) *
      ((D.action w - 1).det.natAbs : ℝ)⁻¹
  else 0

theorem column (D : WeylFibre G G) (hX : Slice D.base X) (w : D.W) (r : ComplexGL n) :
    (∑ t ∈ X with D.rep w ∈ sectionAt G t r, term (roots D.base t) (D.action w)) =
      if D.rep w ∈ Component G r then fixedWeight D w else 0 := by
  by_cases hm : D.rep w ∈ Component G r
  · rw [ite_eq_left hm,fixedWeight]
    split
    next hd =>
      let _ : Finite (fixed D w) := InfiniteCenter.fixed_finite D w hd
      have he (t) : t ∈ X.filter (fun t => D.rep w ∈ sectionAt G t r) ↔ t ∈ fixed D w := by
        rw [Finset.mem_filter,hX]
        constructor
        · exact fun h => ⟨h.1.1,Subgroup.mem_centralizer_singleton_iff.mpr
            (Subgroup.mem_centralizer_singleton_iff.mp h.2.1.2).symm⟩
        · exact fun h => ⟨⟨h.1,relevant D w hd h⟩,⟨(D.mem w).1,
            Subgroup.mem_centralizer_singleton_iff.mpr
              (Subgroup.mem_centralizer_singleton_iff.mp h.2).symm⟩,hm⟩
      rw [Finset.sum_subtype (F := Fintype.ofFinite (fixed D w)) _ he,Finset.sum_mul]
      simp only [term,ite_eq_left hd]
    next hd => simp [term,hd]
  · simp [sectionAt,hm]

theorem fixed_sum (hr : Reductive G) (hg : r ∈ G) (D : WeylFibre G G) (hR : Reps G 1 R) :
    let _ := D.finite
    WeylExchange.sum G r R = (count D (neutral G) : ℝ)⁻¹ *
      ∑ w ∈ Finset.univ with D.rep w ∈ Component G r, fixedWeight D w := by
  intro _
  obtain ⟨X,hX⟩ := slice D.base
  rw [double_sum hr hg D hR hX,Finset.sum_filter (f := fixedWeight D)]
  congr 1
  exact Finset.sum_congr rfl (fun w _ => column D hX w r)

end Langlands.Stabilization.StandardModel.WeylTorusSum
