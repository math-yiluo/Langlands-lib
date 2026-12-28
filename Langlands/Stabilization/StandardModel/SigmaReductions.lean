import Langlands.Stabilization.StandardModel.SigmaRecursion
import Langlands.Stabilization.StandardModel.SigmaUnionReduction
import Langlands.Stabilization.StandardModel.SigmaUniquenessProof
import Langlands.Stabilization.StandardModel.TorusComparison
import Langlands.Stabilization.StandardModel.FiniteWeights
import Mathlib.Data.Fintype.Pigeonhole

/-! # Reducing the comparison to non-toral components -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SigmaReductions

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {U : Set (ComplexGL n)}

/-- Full Weyl enumerations and individual elliptic enumerations in the non-toral case. -/
def EnumerationInput : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H →
    Nonempty (WeylFibre H H) ∧
    (¬Nonempty (TorusChart (neutral H)) → ∀ g ∈ H, ∃ R, EllReps H (Component H g) R)

private theorem in_group {x : ComplexGL n} (hx : x ∈ neutral G) : x ∈ G := by
  obtain ⟨y,_,rfl⟩ := hx
  exact y.property

theorem hits (ht : TorusConjugacy) (hr : Reductive G) (D : WeylFibre G G)
    {g} (hg : g ∈ G) : ∃ w, Component G (D.rep w) = Component G g := by
  obtain ⟨a,ha,he⟩ := ht G hr D.base D.base g hg
  have hn : a * g ∈ Subgroup.normalizer (D.base.T : Set _) :=
    Subgroup.mem_normalizer_iff.mpr he
  obtain ⟨w,hw,_⟩ := D.complete _ (G.mul_mem (in_group ha) hg) hn
  have hc := right_mul (G := G) (D.mem w).1 (D.base.le hw)
  rw [mul_inv_cancel_left] at hc
  exact ⟨w, hc.symm.trans (same.mpr (by simpa [Component] using ha))⟩

theorem power (ht : TorusConjugacy) (hr : Reductive G) (D : WeylFibre G G)
    {g} (hg : g ∈ G) : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ neutral G := by
  let _ := D.finite
  choose w hw using fun k : ℕ => hits ht hr D (G.pow_mem hg k)
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite w
  have h : Component G (g ^ i) = Component G (g ^ j) := by rw [← hw, ← hw j, he]
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨j-i, Nat.sub_pos_of_lt hij, by rw [pow_sub g hij.le]; exact same.mp h.symm⟩
  · exact ⟨i-j, Nat.sub_pos_of_lt hji, by rw [pow_sub g hji.le]; exact same.mp h⟩

def restrictUnion (hU : ComponentUnion G U) (D : WeylFibre G G) : WeylFibre G U where
  base := D.base
  W := {w : D.W // D.rep w ∈ U}
  finite := by let _ := D.finite; infer_instance
  rep w := D.rep w.val
  mem w := ⟨w.property,(D.mem w.val).2⟩
  complete x hx hn := by
    obtain ⟨w,hw,hu⟩ := D.complete x (hU.1 hx) hn
    have he := right_mul (G := G) (D.mem w).1 (D.base.le hw)
    rw [mul_inv_cancel_left] at he
    exact ⟨⟨w,hU.2 x hx (same.mp he.symm)⟩, hw, fun v hv => Subtype.ext (hu v.val hv)⟩
  action w := D.action w.val
  induced w := D.induced w.val

private theorem conj_component {a s} (hs : s ∈ G) (ha : a ∈ neutral G) :
    Component G (a * s * a⁻¹) = Component G s := by
  rw [mul_assoc]
  refine Eq.trans ?_ (right_mul hs ((neutral G).inv_mem ha))
  apply same.mpr
  change a * (s * a⁻¹) * (s * a⁻¹)⁻¹ ∈ neutral G
  rwa [mul_inv_cancel_right]

theorem union_ell (ht : TorusConjugacy) (hr : Reductive G) (D : WeylFibre G G)
    (hU : ComponentUnion G U) (he : ∀ g ∈ G, ∃ R, EllReps G (Component G g) R) :
    ∃ R, EllReps G U R := by
  let _ := D.finite
  let I := (Finset.univ.image fun w => Component G (D.rep w)).filter (· ⊆ U)
  have hi (C : I) : ∃ R, EllReps G C R := by
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp C.property).1
    rw [← hw]
    exact he _ (D.mem w).1
  choose R hR using hi
  refine ⟨Finset.univ.biUnion R, ?_, ?_⟩
  · intro r hr'
    obtain ⟨C,_,h⟩ := Finset.mem_biUnion.mp hr'
    exact ⟨(Finset.mem_filter.mp C.property).2 ((hR C).1 r h).1, ((hR C).1 r h).2⟩
  · intro s hs hel
    have hm : Component G s ∈ I := by
      obtain ⟨w,hw⟩ := hits ht hr D (hU.1 hs)
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w,Finset.mem_univ w,hw⟩,hU.2 s hs⟩
    let C : I := ⟨Component G s,hm⟩
    obtain ⟨r,⟨hr',ha⟩,hu⟩ := (hR C).2 s (same.mp rfl) hel
    refine ⟨r,⟨Finset.mem_biUnion.mpr ⟨C,Finset.mem_univ C,hr'⟩,ha⟩,?_⟩
    rintro t ⟨ht',a,ha',rfl⟩
    obtain ⟨B,_,hb⟩ := Finset.mem_biUnion.mp ht'
    have hc : B = C := by
      obtain ⟨w,_,hw⟩ := Finset.mem_image.mp (Finset.mem_filter.mp B.property).1
      have hx := ((hR B).1 _ hb).1
      rw [← hw] at hx
      exact Subtype.ext (hw.symm.trans ((same.mpr hx).symm.trans (conj_component (hU.1 hs) ha')))
    exact hu _ ⟨hc ▸ hb,a,ha',rfl⟩

theorem enumerations (ht : TorusConjugacy) (he : EnumerationInput)
    (t : TorusComparisonStatement) : SigmaEnumerations := by
  intro m H hr U hU
  obtain ⟨⟨D⟩,hD⟩ := he H hr
  refine ⟨⟨restrictUnion hU D⟩,union_ell ht hr D hU ?_⟩
  by_cases h : Nonempty (TorusChart (neutral H))
  · intro g hg
    exact (t H h g hg (power ht hr D hg) (restrict (full_union H) D hg)).2.1
  exact hD h

theorem value_bot (t : TorusComparisonStatement) (C : Choices) (n : ℕ) :
    value C (m := n) ⊥ = 1 := by
  let H : Subgroup (ComplexGL n) := ⊥
  have hn : neutral H = ⊥ := neutral_of_finite H
  have hh : Eligible H := ⟨reductive_of_finite H,hn,inferInstance⟩
  have ht : Nonempty (TorusChart (neutral H)) := by
    rw [hn]
    exact ⟨(finiteBasedTorus H).chart⟩
  have hp := t H ht 1 H.one_mem ⟨1,by decide,by simp⟩
  have he : Component H 1 = (H : Set _) := by ext x; simp [Component, hn, H]
  rw [he] at hp
  let D := C.weyl H hh
  let _ := D.finite
  have hc : Fintype.card D.W = 1 := (hp D).1
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.W by rw [hc]; decide)
  have hT : D.base.T = ⊥ := bot_unique (D.base.le.trans hn.le)
  let _ : Subsingleton D.base.T := by rw [hT]; infer_instance
  let _ : IsEmpty (Fin D.base.chart.rank) := ⟨fun i => by
    have hz : (fun _ : Fin D.base.chart.rank => (-1 : ℂˣ)) = 1 :=
      D.base.chart.coord.injective (Subsingleton.elim _ _)
    have : (-1 : ℂ) = 1 := congrArg Units.val (congrFun hz i)
    norm_num at this⟩
  have hi := ((hp D).2.2.1 w).1
  rw [Matrix.det_isEmpty] at hi
  have hR := C.elliptic H hh
  have h1 : C.reps H hh = {1} := by
    ext x
    rw [Finset.mem_singleton]
    exact ⟨fun hx => (hR.1 x hx).1, fun hx => hx.symm ▸ one_mem_reps hh.2.1 hh.2.2 hR⟩
  have h := comparison C hh
  change iWeight D = _ at h
  rw [finite_eWeight, h1, hi] at h
  simpa using h.symm

/-- The single-component identity outside the toral case. -/
def NonToral (σ : Sigma) : Prop :=
  ∀ {k : ℕ} (H : Subgroup (ComplexGL k)), Reductive H → ¬Nonempty (TorusChart (neutral H)) →
    ∀ g ∈ H, ∀ (D : WeylFibre H (Component H g)) R, EllReps H (Component H g) R →
      iWeight D = eWeight σ H R

theorem component (ht : TorusConjugacy) (he : EnumerationInput) (t : TorusComparisonStatement)
    (C : Choices) (hn : NonToral (value C)) : SigmaComponent (value C) := by
  intro m H hr
  by_cases h : Nonempty (TorusChart (neutral H))
  · intro g hg D R hR
    obtain ⟨D'⟩ := (he H hr).1
    rw [(t H h g hg (power ht hr D' hg) D).2.2.2 R hR (value C),value_bot t C,mul_one]
  exact hn H hr h

theorem full_iff (hc : neutral G = G) (x : G) :
    cent G x.val = G ↔ x ∈ Subgroup.center G := by
  rw [cent,hc,inf_eq_left,Subgroup.mem_center_iff]
  exact ⟨fun h y => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (h y.property)),
    fun h y hy => Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (h ⟨y,hy⟩))⟩

private theorem central_mem (h : Eligible G) {R} (hR : EllReps G G R) (z : Subgroup.center G) :
    z.val.val ∈ R := by
  have hf := h.2.2
  have hp : z.val.val ^ Nat.card (Subgroup.center G) = 1 :=
    congrArg (fun t : Subgroup.center G => t.val.val) (pow_card_eq_one' (x := z))
  have hn : (Nat.card (Subgroup.center G) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.center G)).ne'
  have he : Elliptic G z.val.val := by
    constructor
    · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
        (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
      simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Matrix.toLin'_pow,
        ← Units.val_pow_eq_pow_val, hp, Units.val_one, Matrix.toLin'_one]
      exact sub_self _
    · rwa [(full_iff h.2.1 z.val).mpr z.property, h.2.1]
  obtain ⟨r,⟨hr,a,ha,rfl⟩,_⟩ := hR.2 _ z.val.property he
  have hm : a * z.val.val = z.val.val * a :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨a,in_group ha⟩)
  rwa [hm,mul_inv_cancel_right] at hr

theorem diagonal_eq (h : Eligible G) {R} (hR : EllReps G G R) :
    diagonal G R = (Nat.card (Subgroup.center G) : ℝ) := by
  let S := R.filter fun s => cent G s = G
  let f (z : Subgroup.center G) : S :=
    ⟨z.val.val,Finset.mem_filter.mpr ⟨central_mem h hR z, (full_iff h.2.1 _).mpr z.property⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.val) he)), ?_⟩
    rintro ⟨s,hs⟩
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hs
    let x : G := ⟨s,(hR.1 s hr).1⟩
    exact ⟨⟨x,(full_iff h.2.1 x).mp he⟩,rfl⟩
  rw [diagonal,Finset.sum_boole,Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_eq_fintype_card,Fintype.card_coe]

variable {m : ℕ} {H : Subgroup (ComplexGL m)}

/-- A central point downstairs has a central lift for a finite kernel and connected source. -/
theorem lift_central (hc : neutral G = G) (q : G →* H) [Finite q.ker]
    {x : G} (hx : q x ∈ Subgroup.center H) : x ∈ Subgroup.center G := by
  let f (a : G) : q.ker := ⟨a * x * (x * a)⁻¹, by
    rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one]
    exact Subgroup.mem_center_iff.mp hx (q a)⟩
  have hf : Continuous f :=
    ((continuous_id.mul continuous_const).mul (continuous_const.mul continuous_id).inv).subtype_mk _
  have he : f 1 = 1 := Subtype.ext (by simp [f])
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hy : y.val ∈ neutral G := by rw [hc]; exact y.property
  obtain ⟨a,ha,h⟩ := hy
  have h' : a = y := Subtype.ext h
  have hm : f a ∈ connectedComponent (f 1) := hf.mapsTo_connectedComponent 1 ha
  have ho : f y = 1 := by simpa [he,h'] using hm
  exact mul_inv_eq_one.mp (congrArg (fun z : q.ker => z.val) ho)

theorem center_order (hc : neutral G = G) (q : G →* H) (hq : CentralQuotient q)
    [Finite q.ker] :
    Nat.card q.ker * Nat.card (Subgroup.center H) = Nat.card (Subgroup.center G) := by
  let p : Subgroup.center G →* Subgroup.center H :=
    (q.comp (Subgroup.center G).subtype).codRestrict _ (fun z =>
      Subgroup.map_center_le_center hq.1 ⟨z.val,z.property,rfl⟩)
  have hs : Function.Surjective p := by
    intro y
    obtain ⟨x,hx⟩ := hq.1 y.val
    exact ⟨⟨x,lift_central hc q (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  let f (z : q.ker) : p.ker := ⟨⟨z.val,hq.2.1 z.property⟩,
    MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp z.property))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg (fun z : p.ker => z.val.val) h),?_⟩
    exact fun z => ⟨⟨z.val.val,MonoidHom.mem_ker.mpr
      (congrArg (fun u : Subgroup.center H => u.val) (MonoidHom.mem_ker.mp z.property))⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf)]
  exact Subgroup.card_ker_mul_card_of_surjective hs

/-- The two finite-centre comparisons used by the recurrence. -/
def FiniteCenterInput (C : Choices) : Prop :=
  ∀ {k l : ℕ} (A : Subgroup (ComplexGL k)) (B : Subgroup (ComplexGL l))
    (hA : Eligible A) (hB : Eligible B), ∀ q : A →* B, CentralQuotient q →
      iWeight (C.weyl A hA) = iWeight (C.weyl B hB) ∧
      offDiagonal (value C) A (C.reps A hA) = offDiagonal (value C) B (C.reps B hB)

theorem quotient_step (C : Choices) (hA : Eligible G) (hB : Eligible H)
    {q : G →* H} (hq : CentralQuotient q) [Finite q.ker]
    (hi : iWeight (C.weyl G hA) = iWeight (C.weyl H hB))
    (ho : offDiagonal (value C) G (C.reps G hA) = offDiagonal (value C) H (C.reps H hB)) :
    value C G = value C H * (Nat.card q.ker : ℝ)⁻¹ := by
  have hz := center_order hA.2.1 q hq
  rw [comparison C hA,comparison C hB,decompose _ hA.2.1,decompose _ hB.2.1,
    diagonal_eq hA (C.elliptic G hA),diagonal_eq hB (C.elliptic H hB),ho,
    add_left_inj,← hz,Nat.cast_mul,mul_comm (Nat.card q.ker : ℝ),mul_assoc] at hi
  have hf := hB.2.2
  have hb : (Nat.card (Subgroup.center H) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Subgroup.center H)).ne'
  have hd : (Nat.card q.ker : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := q.ker)).ne'
  rw [← mul_left_cancel₀ hb hi, mul_comm (Nat.card q.ker : ℝ), mul_inv_cancel_right₀ hd]

theorem quotient (C : Choices) (h : FiniteCenterInput C) : SigmaQuotient (value C) := by
  intro k l A B hr hc hr' hc' q hq
  change value C A = value C B * (Nat.card q.ker : ℝ)⁻¹
  by_cases hk : Finite q.ker
  · have hz := center_order hc q hq
    by_cases ha : Finite (Subgroup.center A)
    · have hpos := Nat.card_pos (α := Subgroup.center A)
      have hn : Nat.card (Subgroup.center B) ≠ 0 := by
        intro he
        rw [he,mul_zero] at hz
        exact hpos.ne' hz.symm
      have hA : Eligible A := ⟨hr,hc,ha⟩
      have hB : Eligible B := ⟨hr',hc',Nat.finite_of_card_ne_zero hn⟩
      obtain ⟨hi,ho⟩ := h A B hA hB q hq
      exact quotient_step C hA hB hq hi ho
    · have hA : value C A = 0 := by
        by_contra he
        exact ha (supported C A he).2.2
      have hB : value C B = 0 := by
        by_contra he
        have hf := (supported C B he).2.2
        apply ha
        apply Nat.finite_of_card_ne_zero
        rw [← hz]
        exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
      rw [hA,hB,zero_mul]
  · have hA : value C A = 0 := by
      by_contra he
      have hf := (supported C A he).2.2
      exact hk (Finite.of_injective (Subgroup.inclusion hq.2.1)
        (Subgroup.inclusion_injective hq.2.1))
    have hz : Nat.card q.ker = 0 := by
      by_contra he
      exact hk (Nat.finite_of_card_ne_zero he)
    rw [hA,hz,Nat.cast_zero,inv_zero,mul_zero]

theorem reduce (ht : TorusConjugacy) (he : EnumerationInput) (t : TorusComparisonStatement)
    (q : CentralQuotientRealizations) (C : Choices) (hf : FiniteCenterInput C)
    (hn : NonToral (value C)) : SigmaStatement := by
  have hc : SigmaComponent (value C) := component ht he t C hn
  exact sigma_of_laws sigmaUniqueness (enumerations ht he t) q C (quotient C hf) hc
    (sigmaUnion_of_component ht hc)

end Langlands.Stabilization.StandardModel.SigmaReductions
