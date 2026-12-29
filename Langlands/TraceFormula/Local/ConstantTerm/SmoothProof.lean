import Langlands.TraceFormula.Local.ConstantTerm.Smooth
import Langlands.TraceFormula.Local.ConstantTerm.ModulusProof
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Geometry.Manifold.SmoothGroupListDerivative
import Langlands.Geometry.Manifold.ExponentialConjugationSlice
import Langlands.Geometry.Manifold.SmoothConjugationSplitting
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Analysis.BoundarylessManifoldWeightedIntegral
import Langlands.Analysis.Local.AutomorphismHaarModulusContinuity
import Langlands.Analysis.CompactTranslationDerivative
import Langlands.Analysis.Local.WeightedProductChart
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Algebra.Order.Archimedean
import Batteries.Tactic.OpenPrivate

/-! # Smoothness and derivative bounds for the normalized constant term -/

noncomputable section
open Set Filter Function MeasureTheory Langlands.Endoscopy Langlands.Geometry.Manifold
open scoped Manifold ContDiff Topology NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.TraceFormula.Local.ConstantTerm
namespace SmoothProof

section Charts
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private theorem interiorPoint (x : G) : I.IsInteriorPoint x := by
  let c := extChartAt I x
  have hc : c x ∈ closure (interior (range I)) :=
    I.range_subset_closure_interior ⟨chartAt H x x, rfl⟩
  have ht : c.target ∈ 𝓝[range I] (c x) := extChartAt_target_mem_nhdsWithin x
  obtain ⟨U, hu, hx, hU⟩ := mem_nhdsWithin.mp ht
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.mp hc U hu hx
  have hvT := hU (show v ∈ U ∩ range I from ⟨hv, interior_subset hv'⟩)
  let y := c.symm v
  have hy : I.IsInteriorPoint y := by
    apply (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
      (show y ∈ (chartAt H x).source by
        rw [← extChartAt_source I]
        exact c.map_target hvT)).2
    change c (c.symm v) ∈ interior c.target
    rw [c.right_inv hvT]
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      (inter_mem (hu.mem_nhds hv) (mem_interior_iff_mem_nhds.mp hv')) hU)
  let d : G ≃ₘ^∞⟮I,I⟯ G :=
    { toEquiv := Equiv.mulLeft (x * y⁻¹)
      contMDiff_toFun := contMDiff_const.mul contMDiff_id
      contMDiff_invFun := contMDiff_const.mul contMDiff_id }
  have h := ((d.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).mp hy
  change I.IsInteriorPoint (x * y⁻¹ * y) at h
  simpa using h

private def vecChart (x : G) : OpenPartialHomeomorph G E where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have h := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x)
      (show (extChartAt I x).symm v ∈ (chartAt H x).source by
        rw [← extChartAt_source I]
        exact (extChartAt I x).map_target hv)).mp
      (interiorPoint I _)
    change extChartAt I x ((extChartAt I x).symm v) ∈ interior (extChartAt I x).target at h
    rw [(extChartAt I x).right_inv hv] at h
    exact mem_interior_iff_mem_nhds.mp h
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

variable (G) in
@[instance_reducible] private def vecCharts : ChartedSpace E G where
  atlas := range (vecChart I)
  chartAt := vecChart I
  mem_chart_source := mem_extChartAt_source
  chart_mem_atlas := fun x => ⟨x, rfl⟩

variable (G) in
private theorem vecManifold : letI := vecCharts I G; IsManifold 𝓘(ℝ, E) ∞ G := by
  let := vecCharts I G
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
  exact (contDiffOn_ext_coord_change (I := I) (n := ∞) y x).mono fun _ hz => hz.1

private theorem toVec : letI := vecCharts I G; ContMDiff I 𝓘(ℝ, E) ∞ (id : G → G) := by
  let := vecCharts I G
  intro x
  rw [contMDiffAt_iff]
  have h := contMDiffAt_iff.mp (contMDiff_id (I := I) (n := ∞) x)
  exact h

private theorem fromVec : letI := vecCharts I G; ContMDiff 𝓘(ℝ, E) I ∞ (id : G → G) := by
  let := vecCharts I G
  intro x
  rw [contMDiffAt_iff]
  have h := contMDiffAt_iff.mp (contMDiff_id (I := I) (n := ∞) x)
  exact ⟨h.1, (h.2.contDiffAt (range_mem_nhds_isInteriorPoint (interiorPoint I x))).contDiffWithinAt⟩

variable (G) in
private theorem vecLie : letI := vecCharts I G; LieGroup 𝓘(ℝ, E) ∞ G := by
  let := vecCharts I G
  let := vecManifold I G
  have h := fromVec (G := G) I
  exact { contMDiff_mul := (toVec I).comp ((contMDiff_mul I ∞).comp (h.prodMap h))
          contMDiff_inv := (toVec I).comp ((contMDiff_inv I ∞).comp h) }
end Charts

open private localDiffeomorph_of_invertible_mfderiv from Langlands.Geometry.Manifold.ExponentialConjugationSlice
open private boundarylessExponential_smul from Langlands.Geometry.Manifold.BoundarylessExponential

local notation "OP(" G ")" => (Multiplicative ℝ →ₜ* G)
private def curve {G : Type*} [Group G] [TopologicalSpace G] (γ : OP(G)) (t : ℝ) : G :=
  γ (Multiplicative.ofAdd t)

@[simp] private theorem curve_zero {G : Type*} [Group G] [TopologicalSpace G] (γ : OP(G)) :
    curve γ 0 = 1 := γ.map_one

private theorem curve_add {G : Type*} [Group G] [TopologicalSpace G] (γ : OP(G)) (s t : ℝ) :
    curve γ (s + t) = curve γ s * curve γ t := γ.map_mul _ _

private theorem curve_cont {G : Type*} [Group G] [TopologicalSpace G] (γ : OP(G)) :
    Continuous (curve γ) := γ.continuous.comp continuous_ofAdd

section Exponential
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
local notation "J" => 𝓘(ℝ, E)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private def flow (v : E) : OP(G) :=
  { boundarylessOneParameterSubgroup (I := J) (G := G) v with
    continuous_toFun := (isMIntegralCurve_boundarylessOneParameterSubgroup
      (I := J) (G := G) v).continuous.comp continuous_toAdd }

private theorem flow_eq (v : E) (t : ℝ) : curve (flow E (G := G) v) t =
    boundarylessExponential J (t • v) := (boundarylessExponential_smul J t v).symm

/-- A continuous one-parameter subgroup agrees with an exponential on dyadic
subdivisions of a short interval. The equalizer is then dense and closed. -/
private theorem curve_smooth (γ : OP(G)) : ContMDiff 𝓘(ℝ, ℝ) J ∞ (curve γ) := by
  let e := boundarylessExponential (G := G) J
  have he : ContMDiff J J ∞ e := contMDiff_boundarylessExponential J
  have hd : IsLocalDiffeomorphAt J J ∞ e 0 :=
    localDiffeomorph_of_invertible_mfderiv J (A := ContinuousLinearEquiv.refl ℝ E) he
      (hasMFDerivAt_boundarylessExponential_zero J)
  obtain ⟨d, h0, hde⟩ := hd
  let c := d.toOpenPartialHomeomorph
  have hc : c 0 = 1 := (hde h0).symm.trans (boundarylessExponential_zero J)
  have h1 : 1 ∈ c.target := by rw [← hc]; exact c.map_source h0
  let L : ℝ → E := c.symm ∘ curve γ
  have hL : ContinuousAt L 0 := (c.continuousAt_symm (by simpa using h1)).comp
    (curve_cont γ).continuousAt
  have hL0 : L 0 = 0 := by simp only [L, comp_apply, curve_zero, ← hc, c.left_inv h0]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), curve γ s ∈ c.target ∧ (2 : ℝ) • L s ∈ c.source := by
    have h₂ : ContinuousAt (fun s => (2 : ℝ) • L s) 0 := continuousAt_const.smul hL
    exact ((curve_cont γ).continuousAt.eventually (c.open_target.eventually_mem
      (by simpa using h1))).and (h₂.eventually (c.open_source.eventually_mem (by
        simp only [hL0, smul_zero]
        exact h0)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let a := r / 2
  have ha : 0 < a := half_pos hr
  let v := a⁻¹ • L a
  let δ := flow E (G := G) v
  have hsmall (s : ℝ) (hs : s ∈ Ioc 0 a) :
      L s ∈ c.source ∧ e (L s) = curve γ s ∧ (2 : ℝ) • L s ∈ c.source := by
    have hsr : dist s 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_lt (half_lt_self hr)
    have h := hball hsr
    have hm := c.map_target h.1
    exact ⟨hm, (hde hm).trans (c.right_inv h.1), h.2⟩
  have hhalf (s : ℝ) (hs : s ∈ Ioc 0 a) : (2 : ℝ) • L (s/2) = L s := by
    obtain ⟨_, ht, ht'⟩ := hsmall (s/2) ⟨half_pos hs.1, (half_le_self hs.1.le).trans hs.2⟩
    obtain ⟨hu, hu', _⟩ := hsmall s hs
    apply c.injOn ht' hu
    rw [← show e ((2 : ℝ) • L (s / 2)) = c _ from hde ht', ← show e (L s) = c _ from hde hu,
      hu']
    have he₂ : e ((2 : ℝ) • L (s / 2)) = e (L (s/2)) ^ 2 := by
      simpa only [Nat.cast_ofNat] using boundarylessExponential_nat_smul (G := G) J 2 (L (s/2))
    rw [he₂, ht, sq, ← curve_add, add_halves]
  let S : AddSubgroup ℝ :=
    { carrier := {t | curve γ t = curve δ t}
      zero_mem' := by change curve γ 0 = curve δ 0; simp
      add_mem' := by
        intro s t hs ht
        exact (curve_add γ s t).trans ((congrArg₂ (· * ·) hs ht).trans (curve_add δ s t).symm)
      neg_mem' := by
        intro s hs
        change curve γ s = curve δ s at hs
        change γ (Multiplicative.ofAdd (-s)) = δ (Multiplicative.ofAdd (-s))
        simp only [ofAdd_neg, map_inv, show γ (Multiplicative.ofAdd s) = δ _ from hs] }
  have hS : Dense (S : Set ℝ) := by
    apply S.dense_of_not_isolated_zero
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε ha) (show (1/2 : ℝ) < 1 by norm_num)
    have hdy (k : ℕ) : let s := (1/2 : ℝ)^k * a; s ∈ Ioc 0 a ∧ L s = s • v := by
      induction k with
      | zero => simp [v, ha, ha.ne']
      | succ k ih =>
        let s := (1/2 : ℝ)^k * a
        rw [show (1/2 : ℝ)^(k+1) * a = s/2 by dsimp [s]; rw [pow_succ]; ring]
        refine ⟨⟨half_pos ih.1.1, (half_le_self ih.1.1.le).trans ih.1.2⟩, ?_⟩
        calc L (s/2) = (2 : ℝ)⁻¹ • ((2 : ℝ) • L (s/2)) := (inv_smul_smul₀ (by norm_num) _).symm
             _ = (s/2) • v := by rw [hhalf s ih.1, ih.2, smul_smul]; congr 1; ring
    let s := (1/2 : ℝ)^n * a
    have hs := hdy n
    refine ⟨s, ?_, hs.1.1, (lt_div_iff₀ ha).mp hn⟩
    change curve γ s = curve (flow E v) s
    rw [flow_eq, ← show L s = s • v from hs.2]
    exact (hsmall s hs.1).2.1.symm
  have heq := Continuous.ext_on hS (curve_cont γ) (curve_cont δ) (fun _ ht => ht)
  rw [heq, show curve δ = fun t => e (t • v) from funext (flow_eq E v)]
  exact he.comp (contDiff_id.smul contDiff_const).contMDiff

private def speed (γ : OP(G)) : E := mfderiv 𝓘(ℝ, ℝ) J (curve γ) 0 (1 : ℝ)

private theorem speed_flow (v : E) : speed E (flow E (G := G) v) = v := by
  let e := boundarylessExponential (G := G) J
  let l := ContinuousLinearMap.toSpanSingleton ℝ v
  have he : HasMFDerivAt J J e (l 0) (ContinuousLinearMap.id ℝ E) := by
    rw [map_zero]
    exact hasMFDerivAt_boundarylessExponential_zero J
  have h := he.comp 0 (l.hasFDerivAt (x := 0)).hasMFDerivAt
  unfold speed
  rw [show curve (flow E (G := G) v) = e ∘ l from funext (flow_eq E v), h.mfderiv]
  change (1 : ℝ) • v = v
  exact one_smul ℝ v
end Exponential

section Derivatives
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {X : Type*} {B : TwistedSpace G X}
local notation "J" => 𝓘(ℝ, E)

omit [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem path_deriv {u : G → ℂ} (hu : ContMDiff J 𝓘(ℝ, ℂ) ∞ u)
    {p : ℝ → G} (hp : ContMDiff 𝓘(ℝ, ℝ) J ∞ p) (h0 : p 0 = 1) :
    HasDerivAt (u ∘ p) (mvfderiv J u 1 (mfderiv 𝓘(ℝ, ℝ) J p 0 (1 : ℝ))) 0 := by
  have h := (hu.comp hp).contDiff.differentiable (by simp) 0
  have hd := h.hasDerivAt
  rw [← fderiv_apply_one_eq_deriv,
    show fderiv ℝ (u ∘ p) 0 1 = mvfderiv 𝓘(ℝ, ℝ) (u ∘ p) 0 (1 : ℝ) by
      rw [mvfderiv_eq_fderiv]; rfl,
    mvfderiv_comp_apply_of_eq 0 (hu.mdifferentiable (by simp) 1)
      (hp.mdifferentiable (by simp) 0) h0] at hd
  exact hd

variable {E} in
omit [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem right_smooth (hb : SmoothTwist B J) {f : X → ℂ} (hf : SmoothFunction B J f)
    (x : X) : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun g => f (B.right x g)) := by
  simp_rw [B.right_eq_left_ad]
  exact (hf x).comp (hb x)

variable {E} in
private theorem has_right (hb : SmoothTwist B J) {f : X → ℂ} (hf : SmoothFunction B J f)
    (γ : OP(G)) (x : X) : HasDerivAt (fun t => f (B.right x (curve γ t)))
      (rightDeriv B γ f x) 0 :=
  (path_deriv E (right_smooth hb hf x) (curve_smooth E γ) (curve_zero γ)).differentiableAt.hasDerivAt

variable {E} in
private theorem smooth_right (hb : SmoothTwist B J) {f : X → ℂ} (hf : SmoothFunction B J f)
    (γ : OP(G)) : SmoothFunction B J (rightDeriv B γ f) := by
  intro x
  let p : ℝ → G := B.ad x ∘ curve γ
  have hp := (hb x).comp (curve_smooth E γ)
  have h0 : p 0 = 1 := by simp [p]
  let v : E := mfderiv 𝓘(ℝ, ℝ) J p 0 (1 : ℝ)
  have he (g : G) : rightDeriv B γ f (B.left g x) =
      groupDirectionalValue J v (fun h => f (B.left h x)) g := by
    have hu : ContMDiff J 𝓘(ℝ, ℂ) ∞ (fun h => f (B.left (g*h) x)) :=
      (hf x).comp (contMDiff_const.mul contMDiff_id)
    have h := (path_deriv E hu hp h0).deriv
    change deriv (fun t => f (B.right (B.left g x) (curve γ t))) 0 = _
    simp_rw [B.commute, B.right_eq_left_ad, ← B.mul_left]
    exact h
  rw [funext he]
  exact contMDiff_groupDirectionalValue J v (hf x)

variable {E} in
private theorem smooth_list (hb : SmoothTwist B J) {f : X → ℂ} (hf : SmoothFunction B J f)
    (l : List OP(G)) : SmoothFunction B J (iteratedRightDeriv B l f) := by
  induction l with
  | nil => exact hf
  | cons γ l ih => exact smooth_right hb ih γ

omit [FiniteDimensional ℝ E] [T2Space G] [LieGroup 𝓘(ℝ, E) ∞ G] in
private theorem smooth_cont [TopologicalSpace X] (ht : B.IsTopological)
    {f : X → ℂ} (hf : SmoothFunction B J f) : Continuous f := by
  let x := Classical.choice B.nonempty
  let d := B.chartHomeomorph ht x
  have h : Continuous (f ∘ d) := (hf x).continuous
  simpa only [comp_def, Homeomorph.apply_symm_apply] using h.comp d.symm.continuous

omit [T2Space G] in
private theorem support_list [TopologicalSpace X] (ht : B.IsTopological)
    {S : Set X} (hS : IsClosed S) {f : X → ℂ} (hf : ∀ x, f x ≠ 0 → x ∈ S)
    (l : List OP(G)) : ∀ x, iteratedRightDeriv B l f x ≠ 0 → x ∈ S := by
  induction l with
  | nil => exact hf
  | cons γ l ih =>
    intro x hx
    by_contra h
    have hc : Continuous (fun t => B.right x (curve γ t)) :=
      ht.continuous_right.comp (continuous_const.prodMk (curve_cont γ))
    have he : (fun t => iteratedRightDeriv B l f (B.right x (curve γ t))) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => 0 := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hS.isOpen_compl.mem_nhds
        (show B.right x (curve γ 0) ∈ Sᶜ by simpa [B.right_one] using h))] with t ht'
      exact of_not_not fun hn => ht' (ih _ hn)
    exact hx (he.deriv_eq.trans (deriv_const _ _))

private theorem expand {p : ℝ → G} (hp : ContMDiff 𝓘(ℝ, ℝ) J ∞ p) (h0 : p 0 = 1)
    (hb : SmoothTwist B J) {f : X → ℂ} (hf : SmoothFunction B J f) (x : X) (g : G) :
    let b := Module.finBasis ℝ E
    let v : E := mfderiv 𝓘(ℝ, ℝ) J p 0 (1 : ℝ)
    HasDerivAt (fun t => f (B.right x (g * p t * g⁻¹)))
      (∑ i, ((b.coord i (groupTangentConjugation J g v) : ℝ) : ℂ) *
        rightDeriv B (flow E (b i)) f x) 0 := by
  intro b v
  let u := fun h => f (B.right x h)
  let a := fun h => g * h * g⁻¹
  have ha : ContMDiff J J ∞ a := (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have h1 : a 1 = 1 := by simp [a]
  have hu : ContMDiff J 𝓘(ℝ, ℂ) ∞ u := right_smooth hb hf x
  let L : E →L[ℝ] ℂ := mvfderiv J u 1
  have hL (w : E) : rightDeriv B (flow E w) f x = L w := by
    have h := (path_deriv E hu (curve_smooth E (flow E w)) (curve_zero _)).deriv
    change rightDeriv B (flow E w) f x = L (speed E (flow E (G := G) w)) at h
    rwa [speed_flow] at h
  have hd := path_deriv E (hu.comp ha) hp h0
  rw [mvfderiv_comp_apply_of_eq 1 (hu.mdifferentiable (by simp) 1)
    (ha.mdifferentiable (by simp) 1) h1] at hd
  apply hd.congr_deriv
  let w : E := groupTangentConjugation J g v
  change L w = _
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hL, map_smul, Complex.real_smul]
  rfl
end Derivatives

section Geometry
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X : Type*} [TopologicalSpace X] {M : Type*} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] {Y : Type*} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)

private def arg (y : Y) (z : P.U × P.K) : X :=
  B.conj z.2.val (B.right (P.j y) z.1.val)

omit [IsTopologicalGroup M] in
private theorem arg_cont : Continuous (fun q : Y × (P.U × P.K) => arg P q.1 q.2) := by
  have hj := P.product.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd) :
    Continuous (fun q : Y × (P.U × P.K) => (q.1, q.2.1)))
  have hk : Continuous (fun q : Y × (P.U × P.K) => q.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact P.ambient.continuous_right.comp
    ((P.ambient.continuous_left.comp (hk.inv.prodMk hj)).prodMk hk)

omit [IsTopologicalGroup G] [IsTopologicalGroup M] in
private theorem arg_right (y : Y) (z : P.U × P.K) (m : M) :
    arg P (C.right y m) z = B.right (arg P y z)
      ((z.1.val * z.2.val)⁻¹ * P.i m * ((z.1.val * z.2.val)⁻¹)⁻¹) := by
  simp only [arg, TwistedSpace.conj, P.right, B.commute, ← B.right_mul, inv_inv,
    mul_assoc, mul_inv_rev, mul_inv_cancel_left]

omit [IsTopologicalGroup M] in
private theorem compact_control {S : Set X} (hS : IsCompact S) :
    ∃ (T : Set Y) (D : Set (P.U × P.K)), IsCompact T ∧ IsCompact D ∧
      ∀ y z, arg P y z ∈ S → y ∈ T ∧ z ∈ D := by
  let g : X × P.K → X := fun p => B.conj (p.2.val)⁻¹ p.1
  have hg : Continuous g := by
    have hk : Continuous (fun p : X × P.K => p.2.val⁻¹) :=
      (continuous_subtype_val.comp continuous_snd).inv
    exact P.ambient.continuous_right.comp
      ((P.ambient.continuous_left.comp (hk.inv.prodMk continuous_fst)).prodMk hk)
  let W := (fun q : Y × P.U => B.right (P.j q.1) q.2.val) ⁻¹' (g '' (S ×ˢ univ))
  have hw : IsCompact W := P.product.isCompact_preimage ((hS.prod isCompact_univ).image hg)
  refine ⟨Prod.fst '' W, (Prod.snd '' W) ×ˢ univ, hw.image continuous_fst,
    (hw.image continuous_snd).prod isCompact_univ, ?_⟩
  intro y z hz
  have h : (y, z.1) ∈ W := by
    refine ⟨(arg P y z, z.2), ⟨hz, mem_univ _⟩, ?_⟩
    dsimp only [g, arg]
    rw [← B.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one, B.one_left, B.right_one]
  exact ⟨⟨_, h, rfl⟩, ⟨_, h, rfl⟩, mem_univ _⟩

variable [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]

private def factor (y : Y) : ℂ := (NNReal.sqrt (P.modulus y) : ℂ)

private def char (m : M) : ℂ := (NNReal.sqrt (mulEquivHaarChar (P.AdU m)) : ℂ)

omit [IsTopologicalGroup M] [T2Space G]
  [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem factor_left (m : M) (y : Y) : factor P (C.left m y) = factor P y * char P m := by
  have h : P.adU (C.left m y) = (P.adU y).trans (P.AdU m) :=
    ContinuousMulEquiv.ext (P.adU_left m y)
  unfold factor char LeviChart.modulus
  rw [h, mulEquivHaarChar_trans, NNReal.sqrt_mul]
  simp

private theorem factor_smooth (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ChartedSpace F M] [LieGroup 𝓘(ℝ, F) ∞ M] [T2Space M]
    (dm : Measure M) [dm.IsHaarMeasure] : SmoothFunction C 𝓘(ℝ, F) (factor P) := by
  have hc : Continuous (fun m => (mulEquivHaarChar (P.AdU m) : ℝ)) := by
    apply Langlands.Haar.automorphismHaarModulusContinuity (P.AdU) Measure.haar
    · exact (((P.i.continuous.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).mul
        (P.i.continuous.comp continuous_fst).inv).subtype_mk _
    · exact (((P.i.continuous.comp continuous_fst).inv.mul
        (continuous_subtype_val.comp continuous_snd)).mul
        (P.i.continuous.comp continuous_fst)).subtype_mk _
  have hm : Continuous (fun m => mulEquivHaarChar (P.AdU m)) :=
    hc.subtype_mk (fun m => (mulEquivHaarChar (P.AdU m)).property)
  have hc' : Continuous (char P) := by
    unfold char
    fun_prop
  have hn (m : M) : char P m ≠ 0 := by
    have hp := NNReal.sqrt_pos.mpr (mulEquivHaarChar_pos (P.AdU m))
    unfold char
    exact_mod_cast hp.ne'
  let ρ : M →* ℂˣ :=
    { toFun := fun m => Units.mk0 _ (hn m)
      map_one' := by
        have ho : P.AdU 1 = ContinuousMulEquiv.refl P.U := by
          ext x
          change P.i 1 * x.val * (P.i 1)⁻¹ = x.val
          simp
        apply Units.ext
        change char P 1 = 1
        simp [char, ho]
      map_mul' := by
        intro m n
        have hm : P.AdU (m*n) = (P.AdU n).trans (P.AdU m) := by
          ext x
          change P.i (m*n) * x.val * (P.i (m*n))⁻¹ =
            P.i m * (P.i n * x.val * (P.i n)⁻¹) * (P.i m)⁻¹
          rw [map_mul]; group
        apply Units.ext
        change char P (m*n) = char P m * char P n
        simp [char, hm, mulEquivHaarChar_trans, NNReal.sqrt_mul, mul_comm] }
  have hρ : Continuous ρ := by
    apply Units.isOpenEmbedding_val.isEmbedding.isInducing.continuous_iff.mpr
    exact hc'
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (char P) :=
    Units.contMDiff_val.comp (Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth F M ℂ dm ρ hρ)
  intro y
  simp_rw [factor_left]
  exact contMDiff_mul_complex contMDiff_const hs

variable [SecondCountableTopology G]
omit [IsTopologicalGroup G] [IsTopologicalGroup M] [T2Space G]
  [LocallyCompactSpace G] [BorelSpace G]
  [LocallyCompactSpace M] [BorelSpace M] [SecondCountableTopology G] in
private theorem radical_finite (dg : Measure G) (dm : Measure M) :
    IsFiniteMeasureOnCompacts (P.radicalMeasure dg dm) := by
  unfold IwasawaChart.radicalMeasure
  split
  · rename_i h
    obtain ⟨du, hdu, dk, hdk, he⟩ := h.choose_spec.1
    rw [he]
    infer_instance
  · infer_instance

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [BorelSpace M] in
private theorem restrict_formula (dg : Measure G) (dm : Measure M) (χ₀ : G →* ℂˣ)
    {D : Set (P.U × P.K)} (hD : IsCompact D) {f : X → ℂ}
    (h : ∀ y z, f (arg P y z) ≠ 0 → z ∈ D) (y : Y) :
    P.constantTerm dg dm χ₀ f y = factor P y * ∫ z : D,
      f (arg P y z.val) * (χ₀ z.val.2.val : ℂ) ∂(P.radicalMeasure dg dm).comap Subtype.val := by
  rw [integral_subtype_comap (μ := P.radicalMeasure dg dm) hD.measurableSet
    (fun z => f (arg P y z) * (χ₀ z.2.val : ℂ)),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold LeviChart.constantTerm
    congr 1
    apply integral_congr_ae (Eventually.of_forall ?_)
    intro z
    exact mul_comm _ _
  · intro z hz
    rw [not_ne_iff.mp (mt (h y z) hz), zero_mul]
end Geometry

section Kernels
variable {G : Type*} [Group G] [TopologicalSpace G]
  {X : Type*} [TopologicalSpace X] {M : Type*} [Group M] [TopologicalSpace M]
  {Y : Type*} [TopologicalSpace Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} {P : LeviChart B C}
  {D : Set (P.U × P.K)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F M] [LieGroup 𝓘(ℝ, F) ∞ M]

/-- A finite sum of separated coefficients multiplying input derivatives. -/
private inductive Good (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F M] (P : LeviChart B C) (D : Set (P.U × P.K)) :
    ((X → ℂ) → Y → D → ℂ) → Prop where
  | zero : Good F P D (fun _ _ _ => 0)
  | atom (p : Y → ℂ) (hp : SmoothFunction C 𝓘(ℝ, F) p) (q : D → ℂ) (hq : Continuous q)
      (l : List OP(G)) : Good F P D (fun f y z => p y * q z * iteratedRightDeriv B l f (arg P y z.val))
  | add {A H} : Good F P D A → Good F P D H → Good F P D (fun f y z => A f y z + H f y z)

omit [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ M] in
private theorem Good.sum {ι : Type*} (s : Finset ι) (A : ι → (X → ℂ) → Y → D → ℂ)
    (h : ∀ i, Good F P D (A i)) : Good F P D (fun f y z => ∑ i ∈ s, A i f y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact .add (h i) ih

variable [IsTopologicalGroup G] [T2Space G] [T2Space M]
  {A : (X → ℂ) → Y → D → ℂ}

omit [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ M] [T2Space M] in
private theorem Good.cont (h : Good F P D A) (hb : SmoothTwist B 𝓘(ℝ, E))
    {f : X → ℂ} (hf : SmoothFunction B 𝓘(ℝ, E) f) :
    Continuous (fun t : Y × D => A f t.1 t.2) := by
  induction h with
  | zero => exact continuous_const
  | atom p hp q hq l =>
    have ha : Continuous (fun t : Y × D => arg P t.1 t.2.val) :=
      (arg_cont P).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    exact (((smooth_cont F P.leviTopological hp).comp continuous_fst).mul
      (hq.comp continuous_snd)).mul ((smooth_cont E P.ambient (smooth_list hb hf l)).comp ha)
  | add _ _ h₁ h₂ => exact h₁.add h₂

omit [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ F]
  [LieGroup 𝓘(ℝ, F) ∞ M] [T2Space M] in
private theorem Good.bound [CompactSpace D] (h : Good F P D A) {T : Set Y} (hT : IsCompact T) :
    ∃ (L : Finset (List OP(G))) (c : ℝ), 0 ≤ c ∧ ∀ (f : X → ℂ) (a : ℝ), 0 ≤ a →
      (∀ l ∈ L, ∀ x, ‖iteratedRightDeriv B l f x‖ ≤ a) →
        ∀ y ∈ T, ∀ z, ‖A f y z‖ ≤ c * a := by
  classical
  induction h with
  | zero => exact ⟨∅, 0, le_rfl, by simp⟩
  | atom p hp q hq l =>
    have hc : Continuous (fun t : Y × D => p t.1 * q t.2) :=
      ((smooth_cont F P.leviTopological hp).comp continuous_fst).mul (hq.comp continuous_snd)
    obtain ⟨c,hc'⟩ := (hT.prod isCompact_univ).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨{l}, max c 0, le_max_right _ _, ?_⟩
    intro f a ha h y hy z
    rw [norm_mul]
    exact mul_le_mul ((hc' (y,z) ⟨hy, mem_univ _⟩).trans (le_max_left _ _))
      (h l (Finset.mem_singleton_self _) _) (norm_nonneg _) (le_max_right _ _)
  | add _ _ h₁ h₂ =>
    obtain ⟨L,c,hc,h₁⟩ := h₁
    obtain ⟨R,d,hd,h₂⟩ := h₂
    refine ⟨L ∪ R, c + d, add_nonneg hc hd, ?_⟩
    intro f a ha h y hy z
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (h₁ f a ha (fun l hl => h l (Finset.mem_union_left _ hl)) y hy z)
      (h₂ f a ha (fun l hl => h l (Finset.mem_union_right _ hl)) y hy z))

private theorem Good.step (h : Good F P D A) (hb : SmoothTwist B 𝓘(ℝ, E))
    (hc : SmoothTwist C 𝓘(ℝ, F)) (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i) (γ : OP(M)) :
    ∃ H, Good F P D H ∧ ∀ f, SmoothFunction B 𝓘(ℝ, E) f → ∀ y z,
      HasDerivAt (fun t => A f (C.right y (curve γ t)) z) (H f y z) 0 := by
  induction h with
  | zero => exact ⟨_, .zero, fun _ _ _ _ => hasDerivAt_const _ _⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨A₁,hA₁,h₁⟩ := h₁
    obtain ⟨A₂,hA₂,h₂⟩ := h₂
    exact ⟨_, .add hA₁ hA₂, fun f hf y z => (h₁ f hf y z).add (h₂ f hf y z)⟩
  | atom p hp q hq l =>
    let b := Module.finBasis ℝ E
    let r : ℝ → G := P.i ∘ curve γ
    have hr : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ r := hi.comp (curve_smooth F γ)
    have h0 : r 0 = 1 := by simp [r]
    let v : E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) r 0 (1 : ℝ)
    let g : D → G := fun z => (z.val.1.val * z.val.2.val)⁻¹
    have hg : Continuous g := by
      unfold g
      fun_prop
    let a (i : Fin (Module.finrank ℝ E)) (z : D) : ℂ :=
      (b.coord i (groupTangentConjugation 𝓘(ℝ, E) (g z) v) : ℝ)
    have ha (i) : Continuous (a i) := by
      have hAd := (contMDiff_groupTangentConjugation (G := G) 𝓘(ℝ, E)).continuous.comp hg
      exact Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp
        (hAd.clm_apply (continuous_const (y := v))))
    let K (i : Fin (Module.finrank ℝ E)) (f : X → ℂ) (y : Y) (z : D) :=
      p y * (q z * a i z) * iteratedRightDeriv B (flow E (b i) :: l) f (arg P y z.val)
    have hK (i) : Good F P D (K i) := .atom p hp _ (hq.mul (ha i)) (flow E (b i) :: l)
    refine ⟨_, .add (.atom _ (smooth_right hc hp γ) q hq l) (Good.sum Finset.univ K hK), ?_⟩
    intro f hf y z
    have hd := expand E hr h0 hb (smooth_list hb hf l) (arg P y z.val) (g z)
    have harg (t : ℝ) : arg P (C.right y (curve γ t)) z.val =
        B.right (arg P y z.val) (g z * r t * (g z)⁻¹) := arg_right P y z.val _
    simp_rw [← harg] at hd
    apply (((has_right hc hp γ y).mul_const (q z)).mul hd).congr_deriv
    simp only [curve_zero, C.right_one, Finset.mul_sum, K]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change p y * q z * (a i z * rightDeriv B (flow E (b i)) (iteratedRightDeriv B l f)
      (arg P y z.val)) = p y * (q z * a i z) * rightDeriv B (flow E (b i))
        (iteratedRightDeriv B l f) (arg P y z.val)
    simp only [mul_assoc]

variable [CompactSpace D] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure D) [IsFiniteMeasure μ]

private theorem Good.integral_step (h : Good F P D A) (hb : SmoothTwist B 𝓘(ℝ, E))
    (hc : SmoothTwist C 𝓘(ℝ, F)) (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i) (γ : OP(M)) :
    ∃ H, Good F P D H ∧ ∀ f, SmoothFunction B 𝓘(ℝ, E) f →
      rightDeriv C γ (fun y => ∫ z, A f y z ∂μ) = fun y => ∫ z, H f y z ∂μ := by
  obtain ⟨H, hH, hd⟩ := h.step hb hc hi γ
  refine ⟨H, hH, ?_⟩
  intro f hf
  funext y
  let c := fun t => C.right y (curve γ t)
  have hcy : Continuous c := P.leviTopological.continuous_right.comp
    (continuous_const.prodMk (curve_cont γ))
  let V (t : ℝ) : C(D, ℂ) := ⟨A f (c t), (h.cont hb hf).comp (continuous_const.prodMk continuous_id)⟩
  let W (t : ℝ) : C(D, ℂ) := ⟨H f (c t), (hH.cont hb hf).comp (continuous_const.prodMk continuous_id)⟩
  have hw : Continuous W := ContinuousMap.continuous_of_continuous_uncurry W
    ((hH.cont hb hf).comp ((hcy.comp continuous_fst).prodMk continuous_snd))
  have hv (t : ℝ) (z : D) : HasDerivAt (fun s => V s z) (W t z) t := by
    have ht : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h' := (hd f hf (c t) z).scomp_of_eq t ht (sub_self t).symm
    have hts (s : ℝ) : t + (s - t) = s := by abel
    simpa only [comp_def, c, ← C.right_mul, ← curve_add, hts, one_smul,
      V, W, ContinuousMap.coe_mk] using h'
  have hV := Langlands.Analysis.hasDerivAt_of_compactPointwise hw hv 0
  let L := (Langlands.Analysis.compactWeightedIntegral μ (1 : C(D, ℂ))).restrictScalars ℝ
  have he (v : C(D, ℂ)) : L v = ∫ z, v z ∂μ := by
    change (∫ z, v z * (1 : ℂ) ∂μ) = _
    simp
  have h' := (L.hasFDerivAt.comp_hasDerivAt 0 hV).deriv
  change deriv (fun t => L (V t)) 0 = L (W 0) at h'
  simp only [he, V, W, ContinuousMap.coe_mk, c, curve_zero, C.right_one] at h'
  exact h'

private theorem Good.iterate (h : Good F P D A) (hb : SmoothTwist B 𝓘(ℝ, E))
    (hc : SmoothTwist C 𝓘(ℝ, F)) (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i) (l : List OP(M)) :
    ∃ H, Good F P D H ∧ ∀ f, SmoothFunction B 𝓘(ℝ, E) f →
      iteratedRightDeriv C l (fun y => ∫ z, A f y z ∂μ) = fun y => ∫ z, H f y z ∂μ := by
  induction l with
  | nil => exact ⟨A, h, fun _ _ => rfl⟩
  | cons γ l ih =>
    obtain ⟨K,hK,he⟩ := ih
    obtain ⟨H,hH,hd⟩ := hK.integral_step μ hb hc hi γ
    refine ⟨H, hH, ?_⟩
    intro f hf
    change rightDeriv C γ (iteratedRightDeriv C l _) = _
    rw [he f hf, hd f hf]
end Kernels

section VectorModels
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {X : Type*} [TopologicalSpace X] {M : Type*} [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [T2Space M] [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {B : TwistedSpace G X} {C : TwistedSpace M Y} (P : LeviChart B C)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F M] [LieGroup 𝓘(ℝ, F) ∞ M]
  (dg : Measure G) (dm : Measure M) [dm.IsHaarMeasure] (χ₀ : G →* ℂˣ)

omit [T2Space Y] [FiniteDimensional ℝ E] in
private theorem smooth_vec (hω : Continuous χ₀) (hb : SmoothTwist B 𝓘(ℝ, E))
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i) {f : X → ℂ} (hf : SmoothFunction B 𝓘(ℝ, E) f)
    (hfs : HasCompactSupport f) : SmoothFunction C 𝓘(ℝ, F) (P.constantTerm dg dm χ₀ f) := by
  obtain ⟨T,D,_,hD,h⟩ := compact_control P (show IsCompact (tsupport f) from hfs)
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : IsFiniteMeasureOnCompacts (P.radicalMeasure dg dm) := radical_finite P dg dm
  let μ : Measure D := (P.radicalMeasure dg dm).comap Subtype.val
  let : IsFiniteMeasure μ := Langlands.Analysis.isFiniteMeasure_comap_subtype_of_isCompact
    _ hD.measurableSet hD
  let w : C(D, ℂ) := ⟨fun z => (χ₀ z.val.2.val : ℂ), Units.continuous_val.comp
    (hω.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))⟩
  let j : C(D, G × G) := ⟨fun z => (z.val.2.val⁻¹, z.val.1.val * z.val.2.val), by fun_prop⟩
  intro y
  let H : M × (G × G) → ℂ := fun x =>
    f (B.left (x.2.1 * P.i x.1 * B.ad (P.j y) x.2.2) (P.j y))
  have hs : ContMDiff (𝓘(ℝ, F).prod (𝓘(ℝ, E).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℂ) ∞ H :=
    (hf (P.j y)).comp (((contMDiff_fst.comp contMDiff_snd).mul (hi.comp contMDiff_fst)).mul
      ((hb (P.j y)).comp (contMDiff_snd.comp contMDiff_snd)))
  have hI := Langlands.Analysis.contMDiff_boundarylessWeightedIntegral
    (𝓘(ℝ, E).prod 𝓘(ℝ, E)) μ w j 𝓘(ℝ, F) H hs
  have he (m : M) (z : D) : f (arg P (C.left m y) z.val) = H (m,j z) := by
    dsimp only [H, j, ContinuousMap.coe_mk, arg, TwistedSpace.conj]
    rw [P.left, B.commute, ← B.right_mul, B.commute, ← B.mul_left,
      B.right_eq_left_ad, ← B.mul_left]
  have ht (m : M) : P.constantTerm dg dm χ₀ f (C.left m y) =
      factor P (C.left m y) * ∫ z, H (m,j z) • w z ∂μ := by
    rw [restrict_formula P dg dm χ₀ hD (fun a b hab => (h a b (subset_tsupport f hab)).2)]
    simp_rw [he m]
    rfl
  rw [funext ht]
  exact contMDiff_mul_complex (factor_smooth P F dm y) hI

private theorem estimate_vec (hω : Continuous χ₀) (hb : SmoothTwist B 𝓘(ℝ, E))
    (hc : SmoothTwist C 𝓘(ℝ, F)) (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i)
    {S : Set X} (hS : IsCompact S) :
    ∃ T : Set Y, IsCompact T ∧
      (∀ f : X → ℂ, (∀ x, f x ≠ 0 → x ∈ S) →
        ∀ y, P.constantTerm dg dm χ₀ f y ≠ 0 → y ∈ T) ∧
      ∀ l : List OP(M), ∃ (L : Finset (List OP(G))) (c : ℝ),
        ∀ f : X → ℂ, SmoothFunction B 𝓘(ℝ, E) f → (∀ x, f x ≠ 0 → x ∈ S) →
        ∀ a : ℝ, (∀ l' ∈ L, ∀ x, ‖iteratedRightDeriv B l' f x‖ ≤ a) →
          ∀ y, ‖iteratedRightDeriv C l (P.constantTerm dg dm χ₀ f) y‖ ≤ c * a := by
  classical
  obtain ⟨T,D,hT,hD,h⟩ := compact_control P hS
  have hsup (f : X → ℂ) (hf : ∀ x, f x ≠ 0 → x ∈ S) (y : Y)
      (hn : P.constantTerm dg dm χ₀ f y ≠ 0) : y ∈ T := by
    by_contra hy
    have hz (z : P.U × P.K) : f (arg P y z) = 0 := by
      by_contra hn'
      exact hy (h _ _ (hf _ hn')).1
    apply hn
    change factor P y * (∫ z, (χ₀ z.2.val : ℂ) * f (arg P y z) ∂P.radicalMeasure dg dm) = 0
    simp [hz]
  refine ⟨T,hT,hsup,?_⟩
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : IsFiniteMeasureOnCompacts (P.radicalMeasure dg dm) := radical_finite P dg dm
  let μ : Measure D := (P.radicalMeasure dg dm).comap Subtype.val
  let : IsFiniteMeasure μ := Langlands.Analysis.isFiniteMeasure_comap_subtype_of_isCompact
    _ hD.measurableSet hD
  let q : D → ℂ := fun z => χ₀ z.val.2.val
  have hq : Continuous q := Units.continuous_val.comp
    (hω.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  let A (f : X → ℂ) (y : Y) (z : D) := factor P y * q z * f (arg P y z.val)
  have hA : Good F P D A := .atom _ (factor_smooth P F dm) q hq []
  intro l
  obtain ⟨H,hH,hder⟩ := hA.iterate μ hb hc hi l
  obtain ⟨L,c,hc',hbound⟩ := hH.bound hT
  refine ⟨insert [] L, c * μ.real univ, ?_⟩
  intro f hf hfs a ha y
  have ha' : 0 ≤ a := (norm_nonneg _).trans (ha [] (Finset.mem_insert_self _ _)
    (Classical.choice B.nonempty))
  by_cases hy : y ∈ T
  · have he : P.constantTerm dg dm χ₀ f = fun y => ∫ z, A f y z ∂μ := by
      funext y
      rw [restrict_formula P dg dm χ₀ hD (fun a b hab => (h a b (hfs _ hab)).2),
        ← integral_const_mul]
      apply integral_congr_ae (Eventually.of_forall ?_)
      intro z
      change factor P y * (f (arg P y z.val) * q z) = factor P y * q z * f (arg P y z.val)
      ring
    rw [he, hder f hf, mul_right_comm c (μ.real univ)]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall
      (hbound f a ha' (fun k hk => ha k (Finset.mem_insert_of_mem hk)) y hy))
  · have hz := not_ne_iff.mp (mt (support_list P.leviTopological hT.isClosed (hsup f hfs) l y) hy)
    rw [hz, norm_zero]
    exact mul_nonneg (mul_nonneg hc' measureReal_nonneg) ha'
end VectorModels

end SmoothProof
open SmoothProof
universe u v w z

/-- The normalized constant term preserves smoothness and satisfies the
fixed-support estimates for all lists of one-parameter subgroups. -/
theorem constantTermSmoothness : ConstantTermSmoothnessStatement.{u,v,w,z} := by
  constructor
  · intro G _ _ _ _ _ _ _ _ E _ _ _ H _ I _ _ _ X _ _
      M _ _ _ _ _ _ _ _ F _ _ _ H' _ I' _ _ _ Y _ _ B C P hb _ hi dg _ dm _ χ₀ hω f hf hfs
    let := vecCharts I G
    let := vecCharts I' M
    let := vecLie I G
    let := vecLie I' M
    have hb' : SmoothTwist B 𝓘(ℝ, E) := fun x => (toVec I).comp ((hb x).comp (fromVec I))
    have hi' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i := (toVec I).comp (hi.comp (fromVec I'))
    have hf' : SmoothFunction B 𝓘(ℝ, E) f := fun x => (hf x).comp (fromVec I)
    intro y
    exact (smooth_vec P dg dm χ₀ hω hb' hi' hf' hfs y).comp (toVec I')
  · intro G _ _ _ _ _ _ _ _ E _ _ _ H _ I _ _ _ X _ _
      M _ _ _ _ _ _ _ _ F _ _ _ H' _ I' _ _ _ Y _ _ B C P hb hc hi dg _ dm _ χ₀ hω S hS
    let := vecCharts I G
    let := vecCharts I' M
    let := vecLie I G
    let := vecLie I' M
    have hb' : SmoothTwist B 𝓘(ℝ, E) := fun x => (toVec I).comp ((hb x).comp (fromVec I))
    have hc' : SmoothTwist C 𝓘(ℝ, F) := fun y => (toVec I').comp ((hc y).comp (fromVec I'))
    have hi' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ P.i := (toVec I).comp (hi.comp (fromVec I'))
    obtain ⟨T,hT,hs,h⟩ := estimate_vec P dg dm χ₀ hω hb' hc' hi' hS
    refine ⟨T,hT,hs,?_⟩
    intro l
    obtain ⟨L,c,hl⟩ := h l
    exact ⟨L,c,fun f hf => hl f (fun x => (hf x).comp (fromVec I))⟩

end Langlands.TraceFormula.Local.ConstantTerm
