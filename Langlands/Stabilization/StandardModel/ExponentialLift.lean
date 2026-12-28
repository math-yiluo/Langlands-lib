import Langlands.Stabilization.StandardModel.TangentExp
import Langlands.Stabilization.StandardModel.FiniteComponentLift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Ring.Units

/-! # Continuous lifts of exponential curves -/

noncomputable section
open scoped Classical Matrix.Norms.Operator Topology
namespace Langlands.Stabilization.StandardModel.ExponentialLift

open Endoscopy.Parameter Coefficient TangentExp SigmaRecursion

variable {n m : ℕ}

open intervalIntegral in
theorem smooth {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (f : ℝ → R) (hc : Continuous f) (h0 : f 0 = 1)
    (hm : ∀ x y, f (x+y) = f x * f y) : Differentiable ℝ f := by
  let F := fun s => ∫ t in (0 : ℝ)..s, f t
  have hd (s : ℝ) : HasDerivAt F (f s) s := integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h1 := hd 0
  rw [h0] at h1
  have hu : ∀ᶠ s : ℝ in 𝓝[≠] 0, IsUnit (s⁻¹ • (F (0+s) - F 0)) :=
    h1.tendsto_slope_zero.eventually (Units.isOpen.eventually_mem isUnit_one)
  obtain ⟨s,hs⟩ := hu.exists
  have hz : F 0 = 0 := by simp [F]
  rw [zero_add,hz,sub_zero] at hs
  obtain ⟨u,he⟩ := hs
  have hi (x : ℝ) : F (x+s) - F x = f x * F s := by
    have h := (ContinuousLinearMap.mul ℝ R (f x)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    change (∫ t in (0 : ℝ)..s, f x * f t) = f x * F s at h
    simp_rw [← hm] at h
    rw [integral_comp_add_left,add_zero] at h
    exact (integral_interval_sub_left (hc.intervalIntegrable 0 (x+s))
      (hc.intervalIntegrable 0 x)).trans h
  have heq : f = fun x => (s⁻¹ • (F (x+s) - F x)) * u⁻¹.val := by
    funext x
    rw [hi,← mul_smul_comm,← he,mul_assoc,Units.mul_inv,mul_one]
  rw [heq]
  have hF : Differentiable ℝ F := fun x => (hd x).differentiableAt
  exact (((hF.comp (differentiable_id.add_const s)).sub hF).const_smul s⁻¹).mul_const u⁻¹.val

section Lift

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [T2Space G] {q : G →* H}

omit [TopologicalSpace H] in
theorem agree {X : Type} [Zero X] [TopologicalSpace X] [PreconnectedSpace X]
    [Finite q.ker] {f g : X → G} (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) (he : ∀ t, q (f t) = q (g t)) : f = g := by
  let d (t : X) : q.ker :=
    ⟨f t * (g t)⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]⟩
  have hd : Continuous d := (hf.mul hg.inv).subtype_mk _
  have hz : d 0 = 1 := Subtype.ext (by simp [d,h0])
  funext t
  have ht : d t ∈ connectedComponent (d 0) := hd.mapsTo_connectedComponent 0
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have ht' : d t = 1 := by simpa [hz] using ht
  exact mul_inv_eq_one.mp (congrArg (fun z : q.ker => z.val) ht')

theorem lift [Finite q.ker] (hs : Function.Surjective q) (hz : q.ker ≤ Subgroup.center G)
    (ho : IsOpenMap q) (ht : Continuous q) (f : ℝ → H) (hf : Continuous f)
    (h0 : f 0 = 1) (hm : ∀ x y, f (x+y) = f x * f y) :
    ∃ g : ℝ → G, Continuous g ∧ g 0 = 1 ∧
      (∀ x y, g (x+y) = g x * g y) ∧ ∀ t, q (g t) = f t := by
  let k := Nat.card q.ker
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := q.ker)).ne'
  have hqm := ho.isQuotientMap ht hs
  choose r hr using hs
  let p (x : H) := r x ^ k
  have hp (x : G) : p (q x) = x ^ k := by
    let z : q.ker := ⟨x⁻¹ * r (q x),by rw [MonoidHom.mem_ker,map_mul,map_inv,hr,inv_mul_cancel]⟩
    have hpow : z.val ^ k = 1 := congrArg (fun y : q.ker => y.val) (pow_card_eq_one' (x := z))
    have hx : Commute x z.val := Subgroup.mem_center_iff.mp (hz z.property) x
    have he := hx.mul_pow k
    rw [hpow,mul_one] at he
    simpa [z,p] using he
  have hc : Continuous p := by
    rw [hqm.continuous_iff,show p ∘ q = fun x => x ^ k from funext hp]
    exact continuous_id.pow k
  have hn (t : ℝ) (j : ℕ) : f (j * t) = f t ^ j := by
    induction j with
    | zero => simp [h0]
    | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,hm,ih,pow_succ]
  let g (t : ℝ) := p (f (t / k))
  have hg : Continuous g := hc.comp (hf.comp (continuous_id.div_const _))
  have hg0 : g 0 = 1 := by
    rw [show g 0 = p 1 by simp [g,h0],← map_one q,hp,one_pow]
  have he (t : ℝ) : q (g t) = f t := by
    unfold g p
    rw [map_pow,hr,← hn,mul_div_cancel₀ _ hk]
  refine ⟨g,hg,hg0,?_,he⟩
  intro x y
  have ht' : (fun u => g (x+u)) = fun u => g x * g u :=
    agree (q := q) (hg.comp (continuous_const.add continuous_id)) (continuous_const.mul hg)
      (by simp [hg0]) (fun t => by rw [he,map_mul,he,he,hm])
  exact congrFun ht' y

end Lift

variable {A : Subgroup (ComplexGL n)} {B : Subgroup (ComplexGL m)}

theorem lift_deriv (ha : Eligible A) (hb : Eligible B) {q : A →* B} (hq : CentralQuotient q)
    {W : Mat m} (hw : Tangent B W) :
    ∃ (V : Mat n) (g : ℝ → A), Tangent A V ∧ g 0 = 1 ∧
      (∀ t, g (-t) = (g t)⁻¹) ∧ HasDerivAt (fun t => (g t).val.val) V 0 ∧
      ∀ t, (q (g t)).val = curve W t := by
  let _ := CentralClassWeights.ker_finite ha hq
  let f (t : ℝ) : B := ⟨curve W t, curve_mem hb.1.1 hw t⟩
  have hf : Continuous f := ((curve_continuous W).comp Complex.continuous_ofReal).subtype_mk _
  have h0 : f 0 = 1 := Subtype.ext (by simp [f])
  have hm (x y : ℝ) : f (x+y) = f x * f y := Subtype.ext (by simp [f,curve_add])
  obtain ⟨g,hg,hg0,hgm,he⟩ := lift hq.1 hq.2.1 (FiniteComponentLift.open_map ha.1.1 hb.1.1 hq)
    (FiniteComponentLift.continuous hq) f hf h0 hm
  let F := fun t => (g t).val.val
  have hF : Continuous F := Units.continuous_val.comp (continuous_subtype_val.comp hg)
  have hd : Differentiable ℝ F := smooth F hF (by simp [F,hg0]) (fun x y => by simp [F,hgm])
  have hd0 := (hd 0).hasDerivAt
  refine ⟨deriv F 0,g,tangent_of_deriv hg0 hd0,hg0,?_,hd0,fun t => congrArg Subtype.val (he t)⟩
  intro t
  apply eq_inv_of_mul_eq_one_right
  rw [← hgm,add_neg_cancel,hg0]

end Langlands.Stabilization.StandardModel.ExponentialLift
