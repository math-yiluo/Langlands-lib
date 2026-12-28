import Langlands.Stabilization.StandardModel.InnerComponent

/-! Vanishing when a component fixes infinitely many central elements. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.FixedCenter

open Endoscopy.Parameter Coefficient SigmaRecursion SigmaUnionReduction EllipticLift
  InnerComponent

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {g s : ComplexGL n}

def fixed (G : Subgroup (ComplexGL n)) (g : ComplexGL n) :=
  Z (neutral G) ⊓ Subgroup.centralizer {g}

theorem commutes {z} (hz : z ∈ fixed G g) : Commutes G z := fun x hx =>
  (Subgroup.mem_centralizer_iff.mp hz.1.2 x hx).symm

theorem central {z} (hz : z ∈ fixed G g) (hs : s ∈ Component G g) : z*s = s*z := by
  have he := commutes hz _ (show s*g⁻¹ ∈ neutral G from hs)
  have h : Commute z g := Subgroup.mem_centralizer_singleton_iff.mp hz.2
  rw [← mul_assoc,mul_assoc s,← h.inv_right.eq,← mul_assoc s] at he
  exact mul_right_cancel he

theorem le (hs : s ∈ Component G g) : fixed G g ≤ Z (cent G s) := by
  intro z hz
  refine ⟨⟨hz.1.1,Subgroup.mem_centralizer_singleton_iff.mpr (central hz hs)⟩,?_⟩
  exact Subgroup.mem_centralizer_iff.mpr fun _ ht => (commutes hz _ ht.1).symm

theorem finite (ha : Algebraic G) (hs : s ∈ Component G g) (he : Elliptic G s) :
    Finite (fixed G g) := by
  let _ := he.2
  let _ := finite_Z (fun _ h => MaximalTorus.exists_weyl h) (ComponentCentralizer.algebraic ha s)
  exact Finite.of_injective (Subgroup.inclusion (le hs)) (Subgroup.inclusion_injective _)

theorem singular [Infinite (fixed G g)] (D : WeylFibre G G) (w : D.W)
    (hw : D.rep w ∈ Component G g) : (D.action w - 1).det = 0 := by
  let _ := D.finite
  choose f hf using fun z : fixed G g => (D.complete z.val
    (neutral_le_self G z.property.1.1) (normalizes (commutes z.property) D.base)).exists
  by_contra hd
  apply (InfiniteCenter.ratios f Subtype.val Subtype.val_injective ?_).not_finite
    (InfiniteCenter.fixed_finite D w hd)
  intro x y h
  have hx := hf x
  rw [h] at hx
  refine ⟨by simpa [mul_assoc] using D.base.T.mul_mem (D.base.T.inv_mem hx) (hf y),?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (central ((fixed G g).mul_mem ((fixed G g).inv_mem x.property) y.property) hw)

theorem vanish (hr : Reductive G) (hg : g ∈ G) [Infinite (fixed G g)] :
    Sample G (Component G g) := by
  obtain ⟨D⟩ := MaximalTorus.exists_weyl hr
  let F := restrict (full_union G) D hg
  have hd (w : F.W) : (F.action w - 1).det = 0 := singular D w.val (same.mp w.property)
  refine ⟨F,∅,⟨by simp,fun s hs he => False.elim ?_⟩,?_⟩
  · exact (inferInstance : Infinite (fixed G g)).not_finite (finite hr.1 hs he)
  · simp [iWeight,weylWeight,hd,eWeight]

def OuterFinite : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H →
    ¬Nonempty (TorusChart (neutral H)) → ∀ g ∈ H,
    (∀ z ∈ Component H g, ¬Commutes H z) → Finite (fixed H g) → Sample H (Component H g)

theorem reduce (t : TorusComparisonStatement) (ho : OuterFinite) : SigmaStatement := by
  apply InnerComponent.reduce t
  intro m H hr hn g hg hc
  rcases finite_or_infinite (fixed H g) with h | h
  · exact ho H hr hn g hg hc h
  · exact vanish hr hg

end Langlands.Stabilization.StandardModel.FixedCenter
