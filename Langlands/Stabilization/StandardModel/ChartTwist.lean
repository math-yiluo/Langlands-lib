import Langlands.Stabilization.StandardModel.SliceRank
import Langlands.LinearAlgebra.FoldingEllipticStatement

/-! # Transport of simple roots and coroots by a component -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ChartWeyl

open Endoscopy.Parameter Coefficient WeylCoordinates RootOrientations
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter
open WeylDisplacement (point covers)

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {Q : BasedTorus G} {s t x : ComplexGL n}

def product (F : Change Q.chart Q.chart s) (H : Change Q.chart Q.chart t) :
    Change Q.chart Q.chart (s*t) where
  points := H.points.trans F.points
  conjugate z := by rw [MulEquiv.trans_apply,F.conjugate,H.conjugate]; group
  lattice := F.lattice * H.lattice
  pairing a z := by rw [MulEquiv.trans_apply,LinearEquiv.mul_apply,F.pairing,H.pairing]

theorem congruent (F : Change Q.chart Q.chart s) (H : Change Q.chart Q.chart t)
    (h : ∀ x ∈ Q.T, s*x*s⁻¹ = t*x*t⁻¹) : F.lattice = H.lattice := by
  apply LinearEquiv.ext
  intro a
  apply character_inj
  intro z
  obtain ⟨y,rfl⟩ := F.points.surjective z
  have he : F.points y = H.points y := Q.chart.coord.injective (Subtype.ext (by
    rw [F.conjugate,H.conjugate,h _ (Q.chart.coord y).property]))
  rw [F.pairing,he,H.pairing]

theorem congruent_mod (F : Change Q.chart Q.chart s) (H : Change Q.chart Q.chart t)
    (h : t⁻¹*s ∈ Q.T) : F.lattice = H.lattice := by
  apply congruent (Q := Q) F H
  intro a ha
  have e := commutes Q.chart h ha
  calc
    _ = t * (t⁻¹*s*a) * s⁻¹ := by group
    _ = _ := by rw [e]; group

theorem commute (F : Change Q.chart Q.chart s) (H : Change Q.chart Q.chart t)
    (h : t*s*t⁻¹ ∈ TorsionCoset.coset s Q.T) : Commute H.lattice F.lattice := by
  obtain ⟨a,ha,e⟩ := h
  have hc := congruent_mod (Q := Q) (product (Q := Q) (product (Q := Q) H F) H.symm) F
    (by rw [← e,inv_mul_cancel_left]; exact ha)
  change H.lattice * F.lattice * H.lattice⁻¹ = F.lattice at hc
  exact mul_inv_eq_iff_eq_mul.mp hc

namespace Data
variable (D : Data Q)

theorem twist_mem (hs : s ∈ G) (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    (F : Change Q.chart Q.chart s) {w : Aut Q} (hw : w ∈ reflectionGroup D.Φ) :
    F.lattice * w * F.lattice⁻¹ ∈ reflectionGroup D.Φ := by
  rw [← D.image] at hw
  obtain ⟨g,rfl⟩ := hw
  let a : normalizer Q := ⟨s*g.val*s⁻¹,WeylIndependence.conj_mem hs g.property.1,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hn g.property.2) (Subgroup.inv_mem _ hn)⟩
  obtain ⟨H⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp g.property.2)
  have he := D.action_eq a (product (Q := Q) (product (Q := Q) F H) F.symm)
  rw [D.action_eq g H]
  have h := D.mem a
  rw [he] at h
  exact h

theorem transport {θ : Aut Q} {i j : D.J} (he : θ (D.Φ.root i) = D.Φ.root j)
    (hw : θ * D.Φ.reflection i * θ⁻¹ ∈ reflectionGroup D.Φ) (x : Lattice Q) :
    D.Φ.coroot' j (θ x) = D.Φ.coroot' i x := by
  obtain ⟨ρ,hρ⟩ := exists_perm_of_mem_reflectionGroup hw
  have hj : ρ j = D.Φ.reflectionPerm j j := by
    apply D.Φ.root.injective
    rw [← (hρ j).1,RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self]
    change θ (D.Φ.reflection i (θ.symm (D.Φ.root j))) = _
    rw [← he,LinearEquiv.symm_apply_apply,RootPairing.reflection_apply_self,map_neg]
  have h := (hρ j).2 (θ x)
  change D.Φ.coroot' (ρ j) (θ (D.Φ.reflection i (θ.symm (θ x)))) = _ at h
  rw [LinearEquiv.symm_apply_apply,RootPairing.reflection_apply,map_sub,map_smul,he,
    hj,← RootPairing.coroot'_reflection,RootPairing.reflection_apply] at h
  simp only [map_sub,map_smul,RootPairing.root_coroot'_eq_pairing,RootPairing.pairing_same,
    smul_eq_mul] at h
  omega

theorem simple_image (θ : RootMap Q Q) (hp : ∀ a, θ.e a ∈ Q.positive ↔ a ∈ Q.positive)
    {i j : D.J} (hi : i ∈ D.base.support) (he : θ.e (D.Φ.root i) = D.Φ.root j)
    (hw : θ.e * D.Φ.reflection i * θ.e⁻¹ ∈ reflectionGroup D.Φ) : j ∈ D.base.support := by
  by_contra hn
  have heq : θ.e * D.Φ.reflection i * θ.e⁻¹ = 1 := by
    apply eq_one_of_forall_simple D.base hw
    intro a
    have hpos := (D.pos _).mpr ⟨Set.mem_range_self a.val,root_mem_positiveCone D.Φ D.base a⟩
    have hv : θ.e.symm (D.Φ.root a) ∈ Q.positive := (hp _).mp (by simpa)
    obtain ⟨⟨b,hb⟩,hv'⟩ := (D.pos _).mp hv
    have hbi : b ≠ i := by
      rintro rfl
      have h := congrArg θ.e hb
      rw [he,LinearEquiv.apply_symm_apply] at h
      exact hn ((D.Φ.root.injective h).symm ▸ a.property)
    rw [← hb] at hv'
    have hh := reflection_root_mem_of_ne D.base hi hv' hbi
    change θ.e (D.Φ.reflection i (θ.e.symm (D.Φ.root a))) ∈ _
    rw [← hb]
    exact ((D.pos _).mp ((hp _).mpr ((D.pos _).mpr
      ⟨⟨_,D.Φ.root_reflectionPerm i b⟩,hh⟩))).2
  have hr : D.Φ.reflection i = 1 := by
    apply mul_left_cancel (a := θ.e)
    rw [mul_one,← mul_inv_eq_one,heq]
  have h := root_reflectionPerm_self_notMem D.base hi
  rw [RootPairing.root_reflectionPerm,hr] at h
  exact h (root_mem_positiveCone D.Φ D.base ⟨i,hi⟩)

theorem based (hs : s ∈ G) (hn : s ∈ Subgroup.normalizer (Q.T : Set _))
    (F : Change Q.chart Q.chart s) (hp : ∀ a, F.lattice a ∈ Q.positive ↔ a ∈ Q.positive) :
    ∃ σ : Equiv.Perm D.J, (∀ i, F.lattice (D.Φ.root i) = D.Φ.root (σ i)) ∧
      (∀ i x, D.Φ.coroot' (σ i) (F.lattice x) = D.Φ.coroot' i x) ∧
      (∀ i, σ i ∈ D.base.support ↔ i ∈ D.base.support) := by
  let θ : RootMap Q Q := WeylIndependence.rootMap hs F
  have h (i : D.J) : ∃ j, θ.e (D.Φ.root i) = D.Φ.root j := by
    obtain ⟨j,he⟩ := (D.roots _).mpr ((θ.roots _).mp ((D.roots _).mp (Set.mem_range_self i)))
    exact ⟨j,he.symm⟩
  choose σ hσ using h
  have hi : Function.Injective σ := fun i j he => D.Φ.root.injective (θ.e.injective (by
    rw [hσ,hσ,he]))
  have hw (i) := D.twist_mem hs hn F (reflection_mem_reflectionGroup D.Φ i)
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),hσ,
    fun i => D.transport (hσ i) (hw i),fun i => ⟨fun hj => ?_,fun hi =>
      D.simple_image θ hp hi (hσ i) (hw i)⟩⟩
  have he : θ.symm.e (D.Φ.root (σ i)) = D.Φ.root i := by
    rw [← hσ]; exact θ.e.symm_apply_apply _
  apply D.simple_image θ.symm _ hj he
  · exact D.twist_mem (G.inv_mem hs) (Subgroup.inv_mem _ hn) F.symm
      (reflection_mem_reflectionGroup D.Φ _)
  · intro a
    have hh := hp (F.lattice.symm a)
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh.symm

end Data
end Langlands.Stabilization.StandardModel.ChartWeyl
