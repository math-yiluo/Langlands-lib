import Langlands.Stabilization.StandardModel.RankOneTorus

/-! # The two monomial cosets on a rank-one block -/

noncomputable section
namespace Langlands.Stabilization.StandardModel.RankOneBlock

open Endoscopy.Parameter Coefficient

variable {n : ℕ} {G : Subgroup (ComplexGL n)} (M : RankOneBlock G)

private theorem det_eq (x : SL₂) : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  have h := x.property
  rw [Matrix.det_fin_two] at h
  exact h

private theorem diagonal_of_zero (x : SL₂) (hb : x 0 1 = 0) (hc : x 1 0 = 0) :
    ∃ t : ℂˣ, x = diag t := by
  have h := det_eq x
  rw [hb, zero_mul, sub_zero] at h
  let t : ℂˣ := ⟨x 0 0, x 1 1, h, (mul_comm _ _).trans h⟩
  refine ⟨t, ?_⟩
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact hb
  · exact hc
  · rfl

theorem diag_iff (x : SL₂) : M.cover x ∈ M.torus ↔ x 0 1 = 0 ∧ x 1 0 = 0 := by
  constructor
  · rintro ⟨t, ht⟩
    change M.cover (diag t) = M.cover x at ht
    have h := M.coords_cover x
    rw [← ht, M.coords_diag] at h
    have ha : x 0 0 ≠ 0 := by
      intro hz
      have e : t.val ^ M.e = x 0 0 ^ M.e := congrFun h 0
      have hp : 0 < M.e := by rcases M.degree with he|he <;> omega
      rw [hz, zero_pow hp.ne'] at e
      exact pow_ne_zero _ t.ne_zero e
    exact ⟨(mul_eq_zero.mp (show x 0 0 ^ (M.e-1) * x 0 1 = 0 from congrFun h.symm 2)).resolve_left
      (pow_ne_zero _ ha), (mul_eq_zero.mp (show x 0 0 ^ (M.e-1) * x 1 0 = 0 from
      congrFun h.symm 3)).resolve_left (pow_ne_zero _ ha)⟩
  · rintro ⟨hb, hc⟩
    obtain ⟨t, rfl⟩ := diagonal_of_zero x hb hc
    exact M.diag_mem t

/-- A representative of the reflection. -/
def reflection : SL₂ := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem reflection_notMem : M.cover reflection ∉ M.torus := by
  intro h
  exact one_ne_zero ((M.diag_iff _).1 h).2

private theorem mul_apply (x y : SL₂) (i j : Fin 2) :
    (x * y) i j = x i 0 * y 0 j + x i 1 * y 1 j := by
  change (x.val * y.val) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

theorem reflection_diag (t : ℂˣ) : reflection * diag t = diag t⁻¹ * reflection := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  rw [mul_apply, mul_apply]
  fin_cases i <;> fin_cases j <;> simp [reflection]

private theorem refl_mul (x : SL₂) (ha : x 0 0 = 0) (hd : x 1 1 = 0) :
    (M.cover reflection)⁻¹ * M.cover x ∈ M.torus := by
  rw [← map_inv, ← map_mul, M.diag_iff, mul_apply, mul_apply]
  have h₀ : reflection⁻¹ 0 0 = 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
  have h₁ : reflection⁻¹ 1 1 = 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]; rfl
  simp [h₀, h₁, ha, hd]

private def two : ℂˣ := Units.mk0 2 (by norm_num)

private theorem monomial (x : SL₂) (u : ℂˣ) (h : x * diag two = diag u * x) :
    (x 0 1 = 0 ∧ x 1 0 = 0) ∨ (x 0 0 = 0 ∧ x 1 1 = 0) := by
  have e (i j : Fin 2) := congrArg (fun y : SL₂ => y i j) h
  have a := e 0 0
  have b := e 0 1
  have c := e 1 0
  have d := e 1 1
  simp [mul_apply, two, mul_comm (u : ℂ), mul_comm (u.val⁻¹)] at a b c d
  have ne : (2 : ℂ) ≠ 2⁻¹ := by norm_num
  by_cases ha : x 0 0 = 0
  · have hb : x 0 1 ≠ 0 := by intro hb; simpa [ha, hb] using det_eq x
    have hu := b.resolve_right hb
    refine Or.inr ⟨ha, ?_⟩
    by_contra hd
    exact ne ((d.resolve_right hd).trans hu.symm)
  · have hu := a.resolve_right ha
    refine Or.inl ⟨?_, ?_⟩
    · by_contra hb
      exact ne (hu.trans (b.resolve_right hb).symm)
    · by_contra hc
      exact ne ((c.resolve_right hc).trans (congrArg Inv.inv hu.symm))

theorem normalizer_cases (x : ComplexGL n) (hx : x ∈ neutral G)
    (hn : x ∈ Subgroup.normalizer (M.torus : Set _)) :
    x ∈ M.torus ∨ (M.cover reflection)⁻¹ * x ∈ M.torus := by
  rw [← M.image] at hx
  obtain ⟨y, rfl⟩ := hx
  have hy := (hn _).mp (M.diag_mem two)
  change M.cover y * M.cover (diag two) * (M.cover y)⁻¹ ∈ M.torus at hy
  rw [← map_inv, ← map_mul, ← map_mul] at hy
  obtain ⟨hb, hc⟩ := (M.diag_iff _).mp hy
  obtain ⟨u, hu⟩ := diagonal_of_zero _ hb hc
  rcases monomial y u (mul_inv_eq_iff_eq_mul.mp hu) with h|h
  · exact Or.inl ((M.diag_iff _).mpr h)
  · exact Or.inr (M.refl_mul _ h.1 h.2)

theorem reflect_inv {x : ComplexGL n} (h : x ∈ M.torus) :
    M.cover reflection * x = x⁻¹ * M.cover reflection := by
  refine M.torus_induction (p := fun x => M.cover reflection * x = x⁻¹ * M.cover reflection)
    h fun t => ?_
  rw [← map_mul, reflection_diag, map_mul, map_inv, map_inv]

private theorem normalizes {s : ComplexGL n}
    (hs : ∀ x ∈ M.torus, s * x = x * s) : s ∈ Subgroup.normalizer (M.torus : Set _) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx; rwa [hs x hx, mul_inv_cancel_right]
  · intro hx
    have he := hs _ hx
    rw [inv_mul_cancel_right, mul_left_cancel_iff] at he
    rwa [he] at hx

theorem reflection_normalizes : M.cover reflection ∈ Subgroup.normalizer (M.torus : Set _) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx; rw [M.reflect_inv hx, mul_inv_cancel_right]; exact M.torus.inv_mem hx
  · intro hx
    have he := M.reflect_inv (M.torus.inv_mem hx)
    rw [inv_inv, inv_mul_cancel_right, mul_left_cancel_iff] at he
    exact he ▸ M.torus.inv_mem hx

theorem torus_maximal (U : Subgroup (ComplexGL n)) (hle : M.torus ≤ U)
    (hu : U ≤ neutral G) (hchart : Nonempty (TorusChart U)) : U = M.torus := by
  obtain ⟨c⟩ := hchart
  have comm (x y : ComplexGL n) (hx : x ∈ U) (hy : y ∈ U) : x * y = y * x := by
    have e : (⟨x,hx⟩ : U) * ⟨y,hy⟩ = ⟨y,hy⟩ * ⟨x,hx⟩ := by
      apply c.coord.symm.injective
      rw [map_mul, map_mul, mul_comm]
    exact congrArg Subtype.val e
  refine le_antisymm (fun x hx => ?_) hle
  rcases M.normalizer_cases x (hu hx) (M.normalizes fun y hy => comm x y hx (hle hy)) with h|h
  · exact h
  · have hw : M.cover reflection ∈ U := by
      have h' := U.mul_mem (hle h) (U.inv_mem hx)
      rw [mul_inv_cancel_right] at h'
      exact U.inv_mem_iff.mp h'
    have ht := M.diag_mem two
    have he := comm _ _ hw (hle ht)
    rw [M.reflect_inv ht, mul_right_cancel_iff, ← map_inv, ← map_inv,
      M.diagonal_eq] at he
    rcases M.degree with e|e <;> norm_num [two, e] at he

/-- Translate the two monomial representatives by a commuting component representative. -/
def normalizerRep (s : ComplexGL n) (w : Bool) : ComplexGL n :=
  if w then s * M.cover reflection else s

variable {s g : ComplexGL n}

theorem normalizerRep_mem (hs : s ∈ Component G g) (hc : ∀ x, s * M.cover x = M.cover x * s)
    (w : Bool) : M.normalizerRep s w ∈ Component G g ∧
      M.normalizerRep s w ∈ Subgroup.normalizer (M.torus : Set _) := by
  have hn : s ∈ Subgroup.normalizer (M.torus : Set _) :=
    M.normalizes fun _ hx => M.torus_induction (p := fun x => s * x = x * s) hx fun t => hc (diag t)
  cases w
  · exact ⟨hs, hn⟩
  · refine ⟨?_, (Subgroup.normalizer (M.torus : Set (ComplexGL n))).mul_mem hn M.reflection_normalizes⟩
    change s * M.cover reflection * g⁻¹ ∈ neutral G
    rw [hc, mul_assoc]
    exact (neutral G).mul_mem (by rw [← M.image]; exact ⟨reflection, rfl⟩) hs

theorem normalizerRep_complete (hs : s ∈ Component G g) (hc : ∀ x, s * M.cover x = M.cover x * s)
    (x : ComplexGL n) (hx : x ∈ Component G g) (hn : x ∈ Subgroup.normalizer (M.torus : Set _)) :
    ∃! w, (M.normalizerRep s w)⁻¹ * x ∈ M.torus := by
  have hy : s⁻¹ * x ∈ neutral G := by
    have h := (neutral G).mul_mem hx ((neutral G).inv_mem hs)
    change x * g⁻¹ * (s * g⁻¹)⁻¹ ∈ neutral G at h
    rw [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right] at h
    have h' := h
    rw [← M.image] at h'
    obtain ⟨y, hy⟩ := h'
    have e := hc y
    rw [hy, inv_mul_cancel_right] at e
    rwa [← inv_mul_eq_iff_eq_mul.mpr e.symm] at h
  have hsn : s ∈ Subgroup.normalizer (M.torus : Set _) := (M.normalizerRep_mem hs hc false).2
  have hny := (Subgroup.normalizer (M.torus : Set (ComplexGL n))).mul_mem
    ((Subgroup.normalizer (M.torus : Set (ComplexGL n))).inv_mem hsn) hn
  have excl (h : s⁻¹ * x ∈ M.torus) (h' : (s * M.cover reflection)⁻¹ * x ∈ M.torus) : False := by
    rw [mul_inv_rev, mul_assoc] at h'
    exact M.reflection_notMem (M.torus.inv_mem_iff.mp ((M.torus.mul_mem_cancel_right h).mp h'))
  rcases M.normalizer_cases _ hy hny with h|h
  · refine ⟨false, h, ?_⟩
    rintro (_|_) hw
    · rfl
    · exact (excl h hw).elim
  · rw [← mul_assoc, ← mul_inv_rev] at h
    refine ⟨true, h, ?_⟩
    rintro (_|_) hw
    · exact (excl hw h).elim
    · rfl

end Langlands.Stabilization.StandardModel.RankOneBlock
