import Langlands.Stabilization.StandardModel.TorusLattice
import Langlands.Stabilization.StandardModel.MatrixTangent
import Langlands.Stabilization.StandardModel.FiniteWeights
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Convex

/-! # The component comparison for a toral neutral group -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient TorusLattice

namespace TorusComparison

variable {n : ℕ} {G T : Subgroup (ComplexGL n)} {g s : ComplexGL n}

private theorem detects {k : ℤ} (h : ∀ x : ℂˣ, x ^ k = 1) : k = 0 := by
  by_contra hk
  obtain ⟨x,hx⟩ := zpow_surjective hk (-1)
  have he : (-1 : ℂˣ) = 1 := hx.symm.trans (h x)
  have : (-1 : ℂ) = 1 := congrArg Units.val he
  norm_num at this

private theorem separates {d : ℕ} {a : Fin d → ℤ} (h : ∀ z, torusCharacter a z = 1) :
    a = 0 := by
  funext i
  apply detects
  intro x
  let z := Function.update (1 : Fin d → ℂˣ) i x
  have hz := h z
  unfold torusCharacter at hz
  rw [Finset.prod_eq_single i] at hz
  · apply Units.ext
    simpa [z] using hz
  · intro j _ hj
    simp [z, Function.update_of_ne hj]
  · simp

private def point (c : TorusChart T) : (Fin c.rank → ℂˣ) →* ComplexGL n :=
  T.subtype.comp c.coord.toMonoidHom

private theorem point_inj (c : TorusChart T) : Function.Injective (point c) :=
  fun _ _ h => c.coord.injective (Subtype.ext h)

private theorem point_mem (c : TorusChart T) (z) : point c z ∈ T := (c.coord z).property

private theorem covers (c : TorusChart T) {x} (hx : x ∈ T) : ∃ z, point c z = x :=
  ⟨c.coord.symm ⟨x,hx⟩, congrArg Subtype.val (c.coord.apply_symm_apply _)⟩

private theorem commutes (c : TorusChart T) {x y} (hx : x ∈ T) (hy : y ∈ T) :
    x * y = y * x := by
  obtain ⟨z,rfl⟩ := covers c hx
  obtain ⟨w,rfl⟩ := covers c hy
  rw [← map_mul, mul_comm z w, map_mul]

private theorem point_continuous (c : TorusChart T) : Continuous (point c) := by
  have hv : Continuous (fun z => (point c z).val) := by
    apply continuous_matrix
    intro i j
    obtain ⟨p,hp⟩ := c.regular i j
    have hc : Continuous (fun z : Fin c.rank → ℂˣ => fun u : Bool × Fin c.rank =>
        ((if u.1 then z u.2 else (z u.2)⁻¹) : ℂˣ).val) := by
      apply continuous_pi
      rintro ⟨b,k⟩
      cases b
      · exact Units.continuous_coe_inv.comp (continuous_apply k)
      · exact Units.continuous_val.comp (continuous_apply k)
    exact ((MvPolynomial.continuous_eval p).comp hc).congr hp
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simp_rw [← map_inv]
  exact hv.comp continuous_inv

open MvPolynomial in
private theorem no_root (c : TorusChart T) (a : Fin c.rank → ℤ) : ¬ IsRoot T c a := by
  rintro ⟨ha,V,hV,ht,hact⟩
  apply ha
  apply separates
  intro z
  obtain ⟨i,j,hij⟩ : ∃ i j, V i j ≠ 0 := by
    by_contra! he
    exact hV (Matrix.ext he)
  have he := Tangent.slope_conjugate V (point c z) _ (hact z) (X (i,j))
  rw [bind₁_X_right, Tangent.slope_X] at he
  have hf := Tangent.slope_eq V ht (Tangent.conjugate (point c z) (i,j)) (X (i,j))
    (fun x hx => by
      rw [Tangent.conjugate_eval, commutes c (point_mem c z) hx, mul_inv_cancel_right, eval_X])
  rw [Tangent.slope_X] at hf
  apply mul_right_cancel₀ hij
  rw [one_mul]
  exact he.symm.trans hf

private theorem normalizes (hg : g ∈ G) :
    g ∈ Subgroup.normalizer (neutral G : Set (ComplexGL n)) := by
  have hconj {x} (hx : x ∈ G) {y} (hy : y ∈ neutral G) : x * y * x⁻¹ ∈ neutral G := by
    obtain ⟨t,ht,rfl⟩ := hy
    exact ⟨_, Subgroup.Normal.conj_mem (inferInstance :
      (Subgroup.connectedComponentOfOne G).Normal) t ht (⟨x,hx⟩ : G), rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  exact fun _ => ⟨hconj hg, fun h => by simpa [mul_assoc] using hconj (G.inv_mem hg) h⟩

private theorem mem_left {x y : ComplexGL n} (hx : x ∈ Component G g)
    (hy : y ∈ Component G g) : x * y⁻¹ ∈ neutral G := by
  simpa [mul_assoc] using (neutral G).mul_mem hx ((neutral G).inv_mem hy)

private theorem mem_self (G : Subgroup (ComplexGL n)) (g) : g ∈ Component G g := by
  simp [Component]

private theorem in_group (hg : g ∈ G) (hs : s ∈ Component G g) : s ∈ G := by
  obtain ⟨x,_,hx⟩ := hs
  have he : s * g⁻¹ ∈ G := hx ▸ x.property
  simpa using G.mul_mem he hg

private theorem mem_right (hg : g ∈ G) (hs : s ∈ Component G g) : g⁻¹ * s ∈ neutral G := by
  have hn := Subgroup.mem_normalizer_iff.mp (normalizes (G.inv_mem hg)) (s * g⁻¹)
  simpa [mul_assoc] using hn.mp hs

private theorem toral (c : TorusChart (neutral G)) (D : BasedTorus G) :
    D.T = neutral G :=
  (D.maximal (neutral G) D.le le_rfl ⟨c⟩).symm

private theorem singleton (c : TorusChart (neutral G)) (hg : g ∈ G)
    (D : WeylFibre G (Component G g)) : Nonempty (Unique D.W) := by
  have hn : g ∈ Subgroup.normalizer (D.base.T : Set _) := by
    rw [toral c D.base]
    exact normalizes hg
  obtain ⟨w,_,hw⟩ := D.complete g (mem_self G g) hn
  refine ⟨⟨⟨w⟩, fun v => hw v ?_⟩⟩
  rw [toral c D.base]
  simpa using (neutral G).inv_mem (mem_right hg (D.mem v).1)

private theorem empty_positive (hT : T = neutral G) (c : TorusChart T)
    (P : Finset (Fin c.rank → ℤ)) (hP : ∀ a ∈ P, IsRoot (neutral G) c a) : P = ∅ := by
  subst T
  exact Finset.eq_empty_iff_forall_notMem.mpr fun a ha => no_root c a (hP a ha)

private theorem weight (c : TorusChart (neutral G)) (hg : g ∈ G)
    (D : WeylFibre G (Component G g)) (w : D.W) :
    iWeight D = ((D.action w - 1).det.natAbs : ℝ)⁻¹ := by
  obtain ⟨_,_,hp⟩ := D.base.chamber
  have he := empty_positive (toral c D.base) D.base.chart D.base.positive
    (fun a ha => ((hp a).mp ha).1)
  let _ := D.finite
  let _ := Classical.choice (singleton c hg D)
  have hc : Fintype.card D.W = 1 := Fintype.card_unique
  have hu := univ_eq_singleton_of_card_one w hc
  simp only [iWeight, weylWeight, hu, hc, Finset.filter_singleton]
  by_cases h : (D.action w - 1).det = 0
  · simp [h]
  · simp [h, rootSign, he]

private def Realizes (c : TorusChart T) (s : ComplexGL n)
    (M : Matrix (Fin c.rank) (Fin c.rank) ℤ) : Prop :=
  ∀ z y, (∀ a, evaluate z (M.mulVec a) = evaluate y a) ↔
    point c z * s = s * (point c z * point c y)

private theorem realizes (hg : g ∈ G) (hs : s ∈ Component G g)
    {r} (hr : r ∈ Component G g) (hT : T = neutral G) (c : TorusChart T)
    (A : Matrix (Fin c.rank) (Fin c.rank) ℤ)
    (hi : ∀ a z u, r * point c u = point c z * r →
      torusCharacter (A.mulVec a) z = torusCharacter a u) : Realizes c s (A - 1) := by
  subst T
  intro z y
  obtain ⟨u,hu⟩ := covers c ((Subgroup.mem_normalizer_iff.mp
    (normalizes (G.inv_mem (in_group hg hs))) (point c z)).mp (point_mem c z))
  rw [inv_inv] at hu
  have hu' : s * point c u = point c z * s := by rw [hu]; group
  have hr' : r * point c u = point c z * r := by
    calc
      _ = (r * s⁻¹) * (s * point c u) := by group
      _ = point c z * (r * s⁻¹) * s := by
        rw [hu', ← mul_assoc, commutes c (mem_left hr hs) (point_mem c z)]
      _ = _ := by group
  have he (a) : evaluate z (A.mulVec a) = evaluate u a := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [evaluate_val, evaluate_val]
    exact hi a z u hr'
  rw [← hu', mul_right_inj, ← map_mul, (point_inj c).eq_iff, ← evaluate_injective.eq_iff,
    DFunLike.ext_iff]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, he, evaluate_mul,
    sub_eq_iff_eq_add, add_comm]

private theorem fixed (hT : T = neutral G) (c : TorusChart T)
    {M : Matrix (Fin c.rank) (Fin c.rank) ℤ} (h : Realizes c s M) (z) :
    point c z ∈ cent G s ↔ ∀ a, evaluate z (M.mulVec a) = 0 := by
  have hy (a : Fin c.rank → ℤ) : evaluate 1 a = 0 := by simp [evaluate]
  have he := h z 1
  simp only [hy, map_one, mul_one] at he
  rw [he, cent, Subgroup.mem_inf, ← hT, and_iff_right (point_mem c z),
    Subgroup.mem_centralizer_singleton_iff]

private theorem order (hT : T = neutral G) (c : TorusChart T)
    {M : Matrix (Fin c.rank) (Fin c.rank) ℤ} (h : Realizes c s M) (hd : M.det ≠ 0) :
    Nat.card (cent G s) = M.det.natAbs := by
  let f (z : Kernel M) : cent G s := ⟨point c z.val, (fixed hT c h _).mpr z.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ he => Subtype.ext (point_inj c
      (congrArg (fun u : cent G s => u.val) he)), ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := covers c (show x ∈ T by rw [hT]; exact hx.1)
    exact ⟨⟨z,(fixed hT c h z).mp hx⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (kernel_card hd)

private theorem orbit (hg : g ∈ G) (hs : s ∈ Component G g) (hT : T = neutral G)
    (c : TorusChart T) {M : Matrix (Fin c.rank) (Fin c.rank) ℤ}
    (h : Realizes c g M) (hd : M.det ≠ 0) : ∃ t ∈ neutral G, t * g * t⁻¹ = s := by
  subst T
  obtain ⟨y,hy⟩ := covers c (mem_right hg hs)
  obtain ⟨z,hz⟩ := image_full hd y
  refine ⟨point c z, point_mem c z, ?_⟩
  rw [(h z y).mp hz, commutes c (point_mem c z) (point_mem c y), hy]
  group

private theorem not_elliptic (hT : T = neutral G) (c : TorusChart T)
    {M : Matrix (Fin c.rank) (Fin c.rank) ℤ} (h : Realizes c s M) (hd : M.det = 0) :
    ¬ Elliptic G s := by
  subst T
  rintro ⟨_,hf⟩
  obtain ⟨v,hv,hfix⟩ := singular hd
  let f (x : ℂˣ) : cent G s := ⟨point c (fun i => x ^ v i), (fixed rfl c h _).mpr (hfix x)⟩
  have hc : Continuous f :=
    ((point_continuous c).comp (continuous_pi fun i => continuous_id.zpow (v i))).subtype_mk _
  have h1 : f 1 = 1 := by
    apply Subtype.ext
    change point c (fun i => (1 : ℂˣ) ^ v i) = 1
    simp only [one_zpow]
    exact map_one _
  have hm (x) : (f x).val ∈ neutral (cent G s) := by
    have hx := hc.mapsTo_connectedComponent 1
      (show x ∈ connectedComponent (1 : ℂˣ) by
        rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
    rw [h1] at hx
    exact ⟨f x,hx,rfl⟩
  let C := Subgroup.center (neutral (cent G s))
  have hc' (x) : (⟨(f x).val, hm x⟩ : neutral (cent G s)) ∈ C := by
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨y,t,_,rfl⟩
    exact Subtype.ext (commutes c t.property.1 (f x).property.1)
  have hn : (Nat.card C : ℤ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  apply hv
  funext i
  apply (mul_eq_zero.mp (show v i * (Nat.card C : ℤ) = 0 from ?_)).resolve_right hn
  apply detects
  intro x
  have hp : point c (fun i => x ^ v i) ^ Nat.card C = 1 :=
    congrArg (fun t : C => t.val.val) (pow_card_eq_one' (x := (⟨_,hc' x⟩ : C)))
  rw [← map_pow, ← map_one (point c)] at hp
  rw [zpow_mul, zpow_natCast]
  exact congrFun (point_inj c hp) i

private theorem regular (hk : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ neutral G)
    (horb : ∃ t ∈ neutral G, t * g * t⁻¹ = s)
    [Finite (cent G s)] : Elliptic G s ∧
      componentOrder (cent G s) = Nat.card (cent G s) ∧ neutral (cent G s) = ⊥ := by
  obtain ⟨k,hk,hgk⟩ := hk
  have hs : s ^ k ∈ cent G s := by
    refine ⟨?_, Subgroup.mem_centralizer_singleton_iff.mpr (Commute.pow_left (Commute.refl s) k)⟩
    obtain ⟨t,ht,rfl⟩ := horb
    rw [conj_pow]
    exact (neutral G).mul_mem ((neutral G).mul_mem ht hgk) ((neutral G).inv_mem ht)
  have hp : s ^ (k * Nat.card (cent G s)) = 1 := by
    rw [pow_mul]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨s ^ k, hs⟩ : cent G s)))
  have hn : ((k * Nat.card (cent G s) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hk (Nat.card_pos (α := cent G s))).ne'
  have he := neutral_of_finite (cent G s)
  refine ⟨⟨?_, by rw [he]; infer_instance⟩, ?_, he⟩
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.X_pow_sub_one_separable_iff.mpr hn).squarefree
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Matrix.toLin'_pow,
      ← Units.val_pow_eq_pow_val, hp, Units.val_one, Matrix.toLin'_one]
    exact sub_self _
  · have hb : Subgroup.connectedComponentOfOne (cent G s) = ⊥ := by
      ext x
      change x ∈ connectedComponent (1 : cent G s) ↔ x ∈ (⊥ : Subgroup (cent G s))
      simp
    rw [componentOrder, hb, Subgroup.index_bot]

private theorem data (c : TorusChart (neutral G)) (hg : g ∈ G)
    (hk : ∃ k : ℕ, 0 < k ∧ g ^ k ∈ neutral G)
    (D : WeylFibre G (Component G g)) (w : D.W) :
    let d := (D.action w - 1).det
    ∀ s ∈ Component G g, (Elliptic G s ↔ d ≠ 0) ∧
      (d ≠ 0 → componentOrder (cent G s) = d.natAbs ∧ neutral (cent G s) = ⊥ ∧
        ∃ t ∈ neutral G, t * g * t⁻¹ = s) := by
  intro d s hs
  have hT := toral c D.base
  have ha := fun {x} (hx : x ∈ Component G g) =>
    realizes hg hx (D.mem w).1 hT D.base.chart (D.action w) (D.induced w)
  by_cases hd : d = 0
  · have hne := not_elliptic hT D.base.chart (ha hs) hd
    exact ⟨iff_of_false hne (not_not.mpr hd), fun hn => (hn hd).elim⟩
  have ho := order hT D.base.chart (ha hs) hd
  let _ : Finite (cent G s) := Nat.finite_of_card_ne_zero
    (ho.symm ▸ Int.natAbs_ne_zero.mpr hd)
  have horb := orbit hg hs hT D.base.chart (ha (mem_self G g)) hd
  obtain ⟨he,hc,hn⟩ := regular hk horb
  exact ⟨iff_of_true he hd, fun _ => ⟨hc.trans ho,hn,horb⟩⟩

private theorem expansion {d : ℤ}
    (hd : ∀ s ∈ Component G g, (Elliptic G s ↔ d ≠ 0) ∧
      (d ≠ 0 → componentOrder (cent G s) = d.natAbs ∧ neutral (cent G s) = ⊥ ∧
        ∃ t ∈ neutral G, t * g * t⁻¹ = s)) :
    (∃ R, EllReps G (Component G g) R) ∧
      ∀ R, EllReps G (Component G g) R → ∀ σ : Sigma,
        eWeight σ G R = (d.natAbs : ℝ)⁻¹ * σ (n := n) ⊥ := by
  by_cases hz : d = 0
  · have hempty (s) (hs : s ∈ Component G g) : ¬Elliptic G s :=
      fun he => (hd s hs).1.mp he hz
    refine ⟨⟨∅, by simp, fun s hs he => (hempty s hs he).elim⟩, ?_⟩
    intro R hR σ
    have hr : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun s hs => hempty s (hR.1 s hs).1 (hR.1 s hs).2
    simp [eWeight, hr, hz]
  have hg := mem_self G g
  have he := (hd g hg).1.mpr hz
  constructor
  · refine ⟨{g}, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton.mp hs]
      exact ⟨hg,he⟩
    · intro s hs _
      obtain ⟨t,ht,hts⟩ := ((hd s hs).2 hz).2.2
      refine ⟨g, ⟨Finset.mem_singleton_self _, t⁻¹, (neutral G).inv_mem ht, ?_⟩,
        fun r hr => Finset.mem_singleton.mp hr.1⟩
      rw [← hts]
      group
  · intro R hR σ
    obtain ⟨r,⟨hr,_⟩,hu⟩ := hR.2 g hg he
    have hsing : R = {r} := by
      ext s
      rw [Finset.mem_singleton]
      exact ⟨fun hs => hu s ⟨hs, ((hd s (hR.1 s hs).1).2 hz).2.2⟩, fun hs => hs.symm ▸ hr⟩
    obtain ⟨hc,hn,_⟩ := (hd r (hR.1 r hr).1).2 hz
    rw [eWeight, hsing, Finset.sum_singleton, hc, hn]

end TorusComparison

open TorusComparison in
theorem torusComparison : TorusComparisonStatement := by
  rintro n G ⟨c⟩ g hg hk D
  let _ := D.finite
  let _ := Classical.choice (singleton c hg D)
  let w : D.W := default
  obtain ⟨her,hsum⟩ := expansion (data c hg hk D w)
  refine ⟨Fintype.card_unique, her, fun u => ⟨weight c hg D u, data c hg hk D u⟩, ?_⟩
  rw [weight c hg D w]
  exact hsum

end Langlands.Stabilization.StandardModel
