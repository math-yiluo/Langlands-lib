import Langlands.Stabilization.TwistedElliptic.SpecialPairsFunctoriality
import Langlands.Stabilization.TwistedElliptic.IdentifiesProof
import Langlands.Stabilization.TwistedElliptic.CorrectionComposition

/-! # Functoriality of special point comparisons from inner comparisons -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem specialCompose_of_identifies_canonical (hi : SpecialIdentifiesStatement.{u})
    (hc : SpecialCanonicalStatement.{u}) : SpecialComposeStatement.{u} := by
  intro F _ _ G hG θ L D X Y Z y z C C' h h'
  have hyz := (hi hG D X Y Z y z h.1).2 h'.1
  obtain ⟨C'', hC⟩ := hc hG D X Z (y * z) hyz
  obtain ⟨A⟩ := h.2.1
  obtain ⟨A'⟩ := h'.2.1
  obtain ⟨B⟩ := (h.2.2 A).1
  obtain ⟨B'⟩ := (h'.2.2 A').1
  obtain ⟨φ, hφ⟩ := ((h.2.2 A).2 B).1
  obtain ⟨ψ, hψ⟩ := ((h'.2.2 A').2 B').1
  have hm : onPoints Y.model.i A.k ∈ L.I Y.point := by
    rw [← Y.model.range_onPoints]
    exact ⟨_, rfl⟩
  have hm' := h'.1.conj_mem hm
  rw [← Z.model.range_onPoints] at hm'
  obtain ⟨a, ha⟩ := hm'
  let k := A'.k * a
  let u := fun g : Geom L.group => (y * z)⁻¹ * g * (y * z)
  have hk : ∀ x, onPoints Z.R.t (geomIso A'.t (geomIso A.t x)) =
      onPoints Z.model.i k * u (onPoints X.R.t x) * (onPoints Z.model.i k)⁻¹ := by
    intro x
    dsimp only [k, u]
    rw [A'.ambient, A.ambient, map_mul, ha]
    group
  have hz : ∀ x, IsCentralPoint (onPoints X.R.t x) →
      IsCentralPoint (onPoints Y.R.t (geomIso A.t x)) := by
    intro x hx
    rw [A.ambient, ← (commute_of_mem_center hx y⁻¹).eq, mul_assoc (onPoints X.R.t x),
      inv_mul_cancel, mul_one, ← (commute_of_mem_center hx (onPoints Y.model.i A.k)).eq,
      mul_inv_cancel_right]
    exact hx
  have hcomp := hφ.compose (u := u) hψ k hk hz
  have heq : C'' = C.trans C' := by
    ext x
    have he := ((hC.2 (A.compose A' k hk)).2 (B.compose B' k hk hz)).2 (φ.comp ψ) hcomp x
    rw [CoeffComplex.Transport.onH0_comp, MonoidHom.comp_apply,
      ((h.2.2 A).2 B).2 φ hφ, ((h'.2.2 A').2 B').2 ψ hψ] at he
    exact he.symm
  exact heq ▸ hC

theorem specialPairsFunctoriality : SpecialPairsFunctorialityStatement.{u} :=
  ⟨specialIdentifies_of_centre, specialCanonical_of_inner, specialCompose_of_identifies_canonical⟩

end Langlands.Stabilization.TwistedElliptic
