import Langlands.Stabilization.StandardModel.SliceComparison
import Langlands.Stabilization.StandardModel.SliceProjection

/-! # Lifting the commuting Weyl group from a system of restricted simple roots -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion CommutingPair WeylCoordinates SliceNormalizer
open ChartWeyl (Data Aut)
open RootOrientations (Lattice)
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s : ComplexGL n}

theorem move (B : BasedTorus A) (V : Data B) (f : Lattice B →+ ℝ) :
    ∃ y : ChartWeyl.normalizer B, ∀ a ∈ B.positive, 0 ≤ f (V.action y a) := by
  let _ := Fintype.ofFinite V.W
  let d := ∑ᶠ (i : V.J) (_ : V.Φ.root i ∈ positiveCone V.Φ V.base), V.Φ.root i
  obtain ⟨v,_,hv⟩ := Finset.univ.exists_max_image (fun v : V.W => f (v.val d)) Finset.univ_nonempty
  obtain ⟨y,hy⟩ := V.image.ge v.property
  refine ⟨y,fun a ha => ?_⟩
  rw [hy]
  have h : a ∈ positiveCone V.Φ V.base := ((V.pos _).mp ha).2
  clear ha
  induction h using AddSubmonoid.closure_induction with
  | mem b hb =>
    obtain ⟨i,rfl⟩ := hb
    have he : V.Φ.coroot' i d = 2 := pairing_sum_positiveRoots_eq_two V.base i
    let r : V.W := ⟨V.Φ.reflection i,reflection_mem_reflectionGroup V.Φ i⟩
    have hi : f (v.val (V.Φ.reflection i d)) ≤ f (v.val d) := hv (v*r) (Finset.mem_univ _)
    rw [RootPairing.reflection_apply,he,two_smul,map_sub,map_add,map_sub,map_add] at hi
    linarith
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,map_add]; exact add_nonneg ha hb

variable (P : BasedTorus (cent G s)) (Q : BasedTorus G) (hl : P.T ≤ Q.T)
    (F : Change Q.chart Q.chart s) (U : Data Q)

def Pinned : Prop := ∀ i : U.base.support, restriction P Q hl (U.Φ.root i) ∈ P.positive

theorem commutes_mod (hs : s ∈ G) (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    (x : ChartWeyl.normalizer Q) (hc : Commute (U.action x) F.lattice) :
    x.val*s*x.val⁻¹ ∈ TorsionCoset.coset s Q.T := by
  let y : ChartWeyl.normalizer Q := ⟨s⁻¹*x.val*s,by
    simpa using WeylIndependence.conj_mem (G.inv_mem hs) x.property.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) x.property.2) hn⟩
  obtain ⟨K⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp x.property.2)
  have he : U.action y = U.action x := by
    rw [U.action_eq y (ChartWeyl.product (Q := Q) (ChartWeyl.product (Q := Q) F.symm K) F)]
    change F.lattice⁻¹ * K.lattice * F.lattice = _
    rw [← U.action_eq x K,mul_assoc,hc.eq,inv_mul_cancel_left]
  have h : y * x⁻¹ ∈ U.action.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  rw [U.kernel] at h
  exact ⟨y.val*x.val⁻¹,h,by change s * (s⁻¹*x.val*s*x.val⁻¹) = _; group⟩

def measure (G : Subgroup (ComplexGL n)) (B : BasedTorus A) : Lattice B →+ ℝ where
  toFun a := ∑ i, (a i : ℝ) * (TorusChamber.chamber (neutral G) B.chart).choose i
  map_zero' := by simp
  map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]

include hl in
theorem lifts (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    (hz : neutral G ⊓ Subgroup.centralizer (P.T : Set _) = Q.T)
    (ho : Ordered P Q hl) (V : Data P) (hpin : Pinned P Q hl U) : Lifts Q P F U := by
  intro w
  obtain ⟨x,hx⟩ := U.image.ge w.property.1
  have hc : Commute (U.action x) F.lattice := by
    rw [hx]; exact Subgroup.mem_centralizer_singleton_iff.mp w.property.2
  have hx' := SliceProjection.fixed_normalizer hr hs hf P Q hl
    (show x.val ∈ TorusNormalizer.N G Q.T from ⟨neutral_le_self _ x.property.1,x.property.2⟩)
    (commutes_mod Q F U hs hn x hc)
  obtain ⟨H⟩ := change_exists P.chart P.chart (Subgroup.mem_normalizer_iff.mp hx')
  obtain ⟨K⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp x.property.2)
  obtain ⟨y,hy⟩ := move P V ((measure G P).comp H.lattice.toAddMonoidHom)
  let z : ChartWeyl.normalizer Q := ⟨y.val,inclusion hr hs hf P Q hl
    (lift_mem P y.property.1 y.property.2)⟩
  obtain ⟨J⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp z.property.2)
  obtain ⟨I⟩ := change_exists P.chart P.chart (Subgroup.mem_normalizer_iff.mp y.property.2)
  have he : U.action (x*z) = 1 := by
    apply eq_one_of_forall_simple U.base (U.mem _)
    intro i
    let a := U.Φ.root i
    have hr' : IsRoot (neutral G) Q.chart (U.action (x*z) a) :=
      ((U.asRootMap _ (U.mem (x*z))).roots a).mp ((U.roots _).mp (Set.mem_range_self i.val))
    apply ((U.pos _).mp ((ho _).mpr ⟨hr',?_⟩)).2
    have hne := (TorusChamber.chamber (neutral G) P.chart).choose_spec _
      (restrict_root P Q hl hr hz hr')
    apply lt_of_le_of_ne _ (Ne.symm hne)
    change 0 ≤ measure G P (restriction P Q hl (U.action (x*z) a))
    rw [map_mul,LinearEquiv.mul_apply,U.action_eq x K,U.action_eq z J,
      restriction_commutes P Q hl K H,restriction_commutes P Q hl J I,← V.action_eq y I]
    exact hy _ (hpin i)
  refine ⟨z⁻¹,Subgroup.inv_mem _ y.property.1,Subgroup.inv_mem _ y.property.2,?_⟩
  rw [map_mul] at he
  rw [map_inv,← hx,eq_inv_of_mul_eq_one_left he]

end Langlands.Stabilization.StandardModel.RegularSlice
