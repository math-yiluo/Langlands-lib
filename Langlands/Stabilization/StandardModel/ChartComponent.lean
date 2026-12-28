import Langlands.Stabilization.StandardModel.ChartFolding

/-! # The Weyl enumeration on a single component -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ChartWeyl

open Endoscopy.Parameter Coefficient WeylCoordinates RootOrientations SigmaRecursion
open WeylRestriction

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {Q : BasedTorus G} {s : ComplexGL n}

theorem rebase (Q : BasedTorus G) (D : WeylFibre G G) (hD : D.base.T = Q.T) :
    ∃ E : WeylFibre G G, E.base = Q := by
  have hn (i : D.W) : D.rep i ∈ Subgroup.normalizer (Q.T : Set _) := by
    rw [← hD]; exact (D.mem i).2
  let F (i : D.W) := Classical.choice (change_exists Q.chart Q.chart
    (Subgroup.mem_normalizer_iff.mp (hn i)))
  refine ⟨{ base := Q, W := D.W, finite := D.finite, rep := D.rep,
            mem := fun i => ⟨(D.mem i).1,hn i⟩,
            complete := by rw [← hD]; exact D.complete,
            action := fun i => LinearMap.toMatrix' (F i).lattice.toLinearMap,
            induced := ?_ },rfl⟩
  intro i a z z' he
  have hz : (F i).points z' = z := Q.chart.coord.injective (Subtype.ext
    (((F i).conjugate z').trans (by rw [he,mul_inv_cancel_right])))
  rw [LinearMap.toMatrix'_mulVec,← hz]
  exact (F i).pairing _ _

theorem enumeration (hr : Reductive G) (Q : BasedTorus G) :
    ∃ E : WeylFibre G G, E.base = Q := by
  let _ := TorusNormalizer.finite hr.1 Q.chart
    (MaximalTorus.centralizer hr Q.chart Q.le Q.maximal)
  obtain ⟨D,hD⟩ := NormalizerEnumeration.exists_fibre Q.chart Q.le
  exact rebase Q D hD

theorem Data.action_iff (D : Data Q) (x y : normalizer Q) :
    D.action x = D.action y ↔ x.val⁻¹*y.val ∈ Q.T := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,D.kernel]
  rfl

variable (E : WeylFibre G G) (D : Data E.base) (hn : s ∈ Subgroup.normalizer (E.base.T : Set _))

abbrev component (s : ComplexGL n) := {i : E.W // E.rep i ∈ Component G s}

def translate (i : component E s) : normalizer E.base :=
  ⟨E.rep i.val * s⁻¹,i.property,Subgroup.mul_mem _ (E.mem i.val).2 (Subgroup.inv_mem _ hn)⟩

def project (i : component E s) : D.W :=
  ⟨D.action (translate E hn i),D.mem _⟩

theorem project_iff (i : component E s) (x : normalizer E.base) :
    (project E D hn i).val = D.action x ↔ (E.rep i.val)⁻¹ * (x.val*s) ∈ E.base.T := by
  rw [show (project E D hn i).val = D.action (translate E hn i) from rfl,D.action_iff,
    Subgroup.mem_normalizer_iff.mp hn ((E.rep i.val)⁻¹ * (x.val*s))]
  change (E.rep i.val*s⁻¹)⁻¹*x.val ∈ E.base.T ↔ _
  rw [mul_inv_rev,inv_inv,show s * ((E.rep i.val)⁻¹ * (x.val*s)) * s⁻¹ =
    s * (E.rep i.val)⁻¹ * x.val by group]

theorem bijective (hs : s ∈ G) : Function.Bijective (project E D hn) := by
  constructor
  · intro i j he
    have h := (project_iff E D hn i (translate E hn j)).mp (congrArg Subtype.val he)
    have e : (translate E hn j).val*s = E.rep j.val := inv_mul_cancel_right _ _
    rw [e] at h
    exact Subtype.ext ((E.complete _ (E.mem j.val).1 (E.mem j.val).2).unique h (by simp))
  · rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := D.image.ge hw
    obtain ⟨i,hi,_⟩ := E.complete (x.val*s) (G.mul_mem (neutral_le_self G x.property.1) hs)
      (Subgroup.mul_mem _ x.property.2 hn)
    have h : E.rep i ∈ Component G s := by
      have h' := E.base.le ((Subgroup.mem_normalizer_iff.mp hn _).mp hi)
      have ha : s * ((E.rep i)⁻¹ * (x.val*s)) * s⁻¹ = (E.rep i*s⁻¹)⁻¹ * x.val := by group
      rw [ha] at h'
      simpa [Component,mul_assoc] using (neutral G).mul_mem x.property.1 ((neutral G).inv_mem h')
    exact ⟨⟨i,h⟩,Subtype.ext ((project_iff E D hn _ x).mpr hi)⟩

theorem denominator : count E (neutral G) = Nat.card D.W := by
  let _ := E.finite
  have h := Nat.card_congr (Equiv.ofBijective _ (bijective E D (Subgroup.one_mem _) (G.one_mem)))
  rw [← h,component,WeylTorusSum.component,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem matrix_action (F : Change E.base.chart E.base.chart s) (i : component E s)
    (a : Lattice E.base) :
    ((project E D hn i).val * F.lattice) a = (E.action i.val).mulVec a := by
  let x := translate E hn i
  obtain ⟨H⟩ := change_exists E.base.chart E.base.chart (Subgroup.mem_normalizer_iff.mp x.property.2)
  change (D.action x * F.lattice) a = _
  rw [D.action_eq x H]
  exact RegularSlice.action_lattice E i.val (product (Q := E.base) H F)
    (fun _ _ => by rw [show x.val*s = E.rep i.val from inv_mul_cancel_right _ _]) a

theorem matrix_order (hr : Reductive G) (F : Change E.base.chart E.base.chart s)
    (i : component E s) (hd : (E.action i.val-1).det ≠ 0) :
    IsOfFinOrder ((project E D hn i).val * F.lattice) := by
  obtain ⟨H⟩ := change_exists E.base.chart E.base.chart (Subgroup.mem_normalizer_iff.mp (E.mem i.val).2)
  have he : (project E D hn i).val * F.lattice = H.lattice := LinearEquiv.ext fun a =>
    (matrix_action E D hn F i a).trans (RegularSlice.action_lattice E i.val H (fun _ _ => rfl) a).symm
  rw [he]
  exact RegularSlice.change_order E.base H (RegularComparison.torsion hr E i.val hd)

include hn

theorem numerator (hs : s ∈ G) (F : Change E.base.chart E.base.chart s) :
    Nat.card {i : E.W // E.rep i ∈ Component G s ∧ (E.action i-1).det ≠ 0} =
      Nat.card {w : D.W // Regular (Q := E.base) (w.val * F.lattice)} := by
  let I := {i : E.W // E.rep i ∈ Component G s ∧ (E.action i-1).det ≠ 0}
  let J := {w : D.W // Regular (Q := E.base) (w.val * F.lattice)}
  have h (i : component E s) := regular_iff _ _ (matrix_action E D hn F i)
  let f (i : I) : J := ⟨project E D hn ⟨i.val,i.property.1⟩,
    (h ⟨i.val,i.property.1⟩).mpr i.property.2⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro i j e
    have he : project E D hn ⟨i.val,i.property.1⟩ = project E D hn ⟨j.val,j.property.1⟩ :=
      congrArg Subtype.val e
    exact Subtype.ext (congrArg (fun x : component E s => x.val) ((bijective E D hn hs).1 he))
  · rintro ⟨w,hw⟩
    obtain ⟨i,rfl⟩ := (bijective E D hn hs).2 w
    exact ⟨⟨i.val,i.property,(h i).mp hw⟩,rfl⟩

theorem connected_formula (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (F : Change E.base.chart E.base.chart s)
    (hp : ∀ a, F.lattice a ∈ E.base.positive ↔ a ∈ E.base.positive) :
    RegularComparison.connected E s = if WeylDisplacement.even E.base then
      (Nat.card D.W : ℝ)⁻¹ *
        (Nat.card {w : D.W // Regular (Q := E.base) (w.val * F.lattice)} *
          (-1 : ℝ)^Module.finrank ℤ (LinearMap.ker (F.lattice.toLinearMap-1))) else 0 := by
  let _ := E.finite
  let θ : RootMap E.base E.base := WeylIndependence.rootMap hs F
  have sign (i : E.W) (hi : E.rep i ∈ Component G s ∧ (E.action i-1).det ≠ 0) :
      (rootSign E.base.positive (E.action i) : ℝ) =
        (-1 : ℝ)^Module.finrank ℤ (LinearMap.ker (F.lattice.toLinearMap-1)) := by
    let j : component E s := ⟨i,hi.1⟩
    have e := D.coset_sign θ (RegularSlice.change_order E.base F hf) (fun a => (hp a).mpr)
      _ (project E D hn j).property (matrix_order E D hn hr F j hi.2)
      _ (matrix_action E D hn F j) hi.2
    exact_mod_cast e
  rw [RegularComparison.connected,WeylDisplacement.regularAverage,denominator E D,
    ← numerator E D hn hs F,Nat.card_eq_fintype_card (α := {i : E.W //
      E.rep i ∈ Component G s ∧ (E.action i-1).det ≠ 0}),Fintype.card_subtype]
  split
  · congr 1
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => sign i (Finset.mem_filter.mp hi).2
  · rfl

end Langlands.Stabilization.StandardModel.ChartWeyl
