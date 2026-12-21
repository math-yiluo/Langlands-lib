import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoRegularity
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorels
import Langlands.Global.AdelicWeilPointTransport
import Langlands.GroupScheme.GaloisPointRational

/-! # The ordinary and pinned proper Levi transfers for GL₂ over ℚ -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme
  Langlands.Global Langlands.Global.AdelicGroupPoints

namespace GLTwoTransfer

local notation "Gₐ" => AdelicGroupPoints ℚ GLTwo.G

/-- Principal adelic image of the rational permutation matrix. -/
def exchange : Gₐ := rational ℚ GLTwo.G (GaloisPointComparison.rationalCoeffEquiv ℚ GLTwo.G
  GLTwo.w)

/-- The adelic action of the signed inverse transpose. -/
def pinned : Gₐ ≃* Gₐ := (adelicPointsIso ℚ GLTwo.θ).toMulEquiv

/-- Transfer for one automorphism, with trivial characters. The subgroup on the lower
Borel is indexed by the transported upper subgroup as in `RealizesTransfer`. -/
def HasTransfer (b : GLTwoBorels) (θ : Gₐ ≃* Gₐ) : Prop :=
  let X := b.X
  let Y := b.Y
  let Γ := parabolicQuotientSubgroup ℚ X.p X.iU X.l
  let Γ' := Γ.map (adjoint θ exchange).toMonoidHom
  Nonempty (X.RealizedAction 1 Γ) ∧ Nonempty (Y.RealizedAction 1 Γ') ∧
  ∀ (B : X.RealizedAction 1 Γ) (C : Y.RealizedAction 1 Γ'),
    ∃ T : Gₐ → X.Space ≃ₗᵢ[ℂ] Y.Space,
      (∀ a, RealizesTransfer θ 1 Γ (fun _ _ => rfl) exchange a B.R C.R (T a)) ∧
      (∀ a h v, X.IsSection h v →
        Y.IsSection (T a h) (fun g => v (θ.symm (exchange⁻¹ * g * a)))) ∧
      (∀ a h, T a h = C.ρ (a * exchange⁻¹) (T exchange h)) ∧
      (∀ a, IsTwistedTransfer B.ρ C.ρ (adjoint θ a) 1 (T a)) ∧
      ∀ a (S : X.Space ≃ₗᵢ[ℂ] Y.Space),
        RealizesTransfer θ 1 Γ (fun _ _ => rfl) exchange a B.R C.R S → S = T a

/-- The rational automorphism gives precisely this adelic adjoint action, has
nonzero determinant after subtracting the identity modulo scalars, and gives
transfer on every presentation of the two Borels. -/
def RegularTransfer (τ : GLTwo.G ≅ GLTwo.G) (θ : Gₐ ≃* Gₐ)
    (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) : Prop :=
  HasDiagonalDet τ L (-2) ∧
  (∀ g, AdelicGroupPoints.map ℚ GLTwo.G GLTwo.G τ.hom g = adjoint θ exchange g) ∧
  ∀ b : GLTwoBorels, HasTransfer b θ

end GLTwoTransfer

open GLTwoTransfer

/-- Nonvacuous simultaneous specialization to the two rational exchanges. -/
def GLTwoTransferStatement : Prop :=
  Nonempty GLTwoBorels ∧
    RegularTransfer (GLTwo.G.innerIso GLTwo.w) (MulEquiv.refl _) swapCoordinates ∧
    RegularTransfer (GLTwo.θ ≪≫ GLTwo.G.innerIso GLTwo.w) pinned twistTranspose

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
