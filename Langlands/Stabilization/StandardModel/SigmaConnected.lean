import Langlands.Stabilization.StandardModel.EllipticIndependence
import Langlands.Stabilization.StandardModel.InfiniteCenter

/-! # Connected comparison for arbitrary enumerations -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.SigmaConnected

open Endoscopy.Parameter Coefficient SigmaUnionReduction SigmaRecursion SigmaReductions

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

theorem compare (ht : TorusConjugacy) (he : EnumerationInput) (C : Choices)
    (hf : FiniteCenterInput C) (hr : Reductive G) (hc : neutral G = G)
    (D : WeylFibre G G) {R} (hR : EllReps G G R) :
    iWeight D = eWeight (value C) G R := by
  rcases finite_or_infinite (Subgroup.center G) with hz | hz
  · have hG : Eligible G := ⟨hr,hc,hz⟩
    have hw := (WeylIndependence.independent ht hr (full_union G) D (C.weyl G hG)).2
    exact hw.trans ((comparison C hG).trans (EllipticIndependence.independent
      (supported C) (quotient C hf) (C.elliptic G hG) hR))
  · exact InfiniteCenter.vanish ht he hr hc D hR (value C)

/-- One comparison per component of each disconnected group with non-toral neutral group. -/
def Disconnected (σ : Sigma) : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H → neutral H ≠ H →
    ¬Nonempty (TorusChart (neutral H)) → ∀ g ∈ H,
    ∃ D : WeylFibre H (Component H g), ∃ R, EllReps H (Component H g) R ∧
      iWeight D = eWeight σ H R

theorem nonToral (ht : TorusConjugacy) (he : EnumerationInput) (C : Choices)
    (hf : FiniteCenterInput C) (hd : Disconnected (value C)) : NonToral (value C) := by
  intro m H hr h g hg
  by_cases hc : neutral H = H
  · have heq : Component H g = (H : Set _) := by
      ext x
      change x * g⁻¹ ∈ neutral H ↔ x ∈ H
      rw [hc]
      exact ⟨fun hx => by simpa using H.mul_mem hx hg, fun hx => H.mul_mem hx (H.inv_mem hg)⟩
    rw [heq]
    exact fun D _ hR => compare ht he C hf hr hc D hR
  · intro D R hR
    obtain ⟨D',R',hR',hi⟩ := hd H hr hc h g hg
    have hU : ComponentUnion H (Component H g) :=
      ⟨(full_union H).2 _ hg,fun _ hx => (same.mpr hx).le⟩
    exact (WeylIndependence.independent ht hr hU D D').2.trans (hi.trans
      (EllipticIndependence.independent (supported C) (quotient C hf) hR' hR))

theorem reduce (ht : TorusConjugacy) (he : EnumerationInput) (t : TorusComparisonStatement)
    (q : CentralQuotientRealizations) (C : Choices) (hf : FiniteCenterInput C)
    (hd : Disconnected (value C)) : SigmaStatement :=
  SigmaReductions.reduce ht he t q C hf (nonToral ht he C hf hd)

end Langlands.Stabilization.StandardModel.SigmaConnected
