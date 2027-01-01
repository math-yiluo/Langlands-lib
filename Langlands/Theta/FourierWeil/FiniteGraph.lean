import Langlands.Theta.FourierWeil.FiniteRepresentation
import Mathlib.RepresentationTheory.Intertwining

/-! # Graph coordinates and independence of polarization -/

noncomputable section

namespace Langlands

open Langlands.LinearMap.BilinForm (isometryGroup)

universe u v

variable {k V : Type u} [Field k] [Invertible (2 : k)] [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {L M N : Submodule k V}

namespace Witt

variable [FiniteDimensional k V] (hτ : MaslovIdentities.{u}) (ha : η.IsAlt)
  (hn : η.Nondegenerate) (hL : IsLagrangian η L) (hM : IsLagrangian η M)

include hτ ha hn hL hM

/-- Changing the base twice adds the two quadrilateral indices. -/
theorem comparisonIndex_trans (hN : IsLagrangian η N) (g : isometryGroup η) :
    comparisonIndex η L M g + comparisonIndex η M N g = comparisonIndex η L N g := by
  have e₁ := maslov_diagonal_change hτ ha hn hL hM hN (hN.translate g)
  have e₂ := maslov_diagonal_change hτ ha hn hL hM (hN.translate g) (hM.translate g)
  have e₃ := maslov_diagonal_change hτ ha hn hL (hN.translate g) (hM.translate g) (hL.translate g)
  rw [maslov_translate, ← maslov_cyclic η L N M, (hτ k V η ha hn L M N hL hM hN).1] at e₃
  simp only [comparisonIndex, maslovPolygon_four]
  rw [eq_sub_of_add_eq e₁.symm, eq_sub_of_add_eq e₂.symm, eq_sub_of_add_eq e₃]
  abel

theorem graphComparison_change (g : isometryGroup η) :
    graphComparison η L g = comparisonIndex η L M g + graphComparison η M g := by
  have e := comparisonIndex_trans hτ (doubled_isAlt ha) (doubled_nondegenerate hn)
    (hL.doubled_prod hL) (hM.doubled_prod hM) (graph_isLagrangian hn 1) (secondFactor η g)
  rw [graphComparison_eq, graphComparison_eq] at e
  have h₁ : maslov (-η) L M M = 0 :=
    (maslov_swap η L M M ha).symm.trans ((hτ k V η ha hn L M M hL hM hM).2.1 (.inr (.inl rfl)))
  have h₂ : maslov (-η) L M L = 0 :=
    (maslov_swap η L M L ha).symm.trans ((hτ k V η ha hn L L M hL hL hM).2.1 (.inl rfl))
  rw [← e, comparisonIndex, maslovPolygon_four, translate_secondFactor, translate_secondFactor,
    doubled, maslov_prod, maslov_prod, h₁, h₂, zero_add, zero_add, comparisonIndex,
    maslovPolygon_four]

theorem graphComparison_triangle (g : isometryGroup η) :
    graphComparison η L g + maslov η M L (translate g L) =
      graphComparison η M g + maslov η M (translate g M) (translate g L) := by
  rw [graphComparison_change hτ ha hn hM hL, comparisonIndex, maslovPolygon_four,
    (hτ k V η ha hn M (translate g L) (translate g M) hM (hL.translate g) (hM.translate g)).1]
  abel

end Witt

namespace Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] Langlands.trivialCoefficientAction

variable {ψ : AddChar k ℂ}
  (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
  (hψ : ψ ≠ 1) (hL : IsLagrangian η L) (hM : IsLagrangian η M)
  {A : Type v} [CommGroup A] (χ : Multiplicative (QW k) →* A) (ρ : A →* Circle)

section Coordinates

variable [FiniteDimensional k V]

/-- Changing the extension coordinates fixes the normal Heisenberg subgroup. -/
def jacobiGraphToRelative : Jacobi (projection (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ)) ≃*
    Jacobi (projection (CentralTwoCocycle.map (relativeCocycle hτ ha hn hL) χ)) :=
  SemidirectProduct.congr (MulEquiv.refl _) (graphToRelative hτ ha hn hL χ) (fun _ => rfl)

end Coordinates

variable [Finite V] [Finite k] (fact : ρ.comp χ = gammaTilde hψ)

/-- Fourier–Heisenberg–Weil action in graph coordinates. -/
def graphFourierWeil : Representation ℂ
    (Jacobi (projection (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ)))
    (lagrangianEquivariantSubmodule η ψ L) :=
  (relativeFourierWeil hτ ha hn hψ hL χ ρ fact).comp
    (jacobiGraphToRelative hτ ha hn hL χ).toMonoidHom

theorem graphFourierWeil_apply
    (x : Jacobi (projection (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ)))
    (f : lagrangianEquivariantSubmodule η ψ L) :
    graphFourierWeil hτ ha hn hψ hL χ ρ fact x f =
      (ρ x.right.left : ℂ) • (gammaTilde hψ (.ofAdd (graphComparison η L x.right.right)) : ℂ) •
        heis ha ψ L x.left (rotation ha ψ hL x.right.right f) := by
  change heis ha ψ L x.left
    (relativeWeil hτ ha hn hψ hL χ ρ fact (graphToRelative hτ ha hn hL χ x.right) f) = _
  have ef (w : Multiplicative (QW k)) : ρ (χ w) = gammaTilde hψ w := DFunLike.congr_fun fact w
  rw [relativeWeil_apply, graphToRelative_left, graphToRelative_right, map_mul, ef,
    Circle.coe_mul, map_smul, smul_smul]

theorem graphFourierWeil_unitary
    (x : Jacobi (projection (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ)))
    (f f' : lagrangianEquivariantSubmodule η ψ L) :
    modelPair (graphFourierWeil hτ ha hn hψ hL χ ρ fact x f)
      (graphFourierWeil hτ ha hn hψ hL χ ρ fact x f') = modelPair f f' :=
  relativeFourierWeil_unitary hτ ha hn hψ hL χ ρ fact (jacobiGraphToRelative hτ ha hn hL χ x) f f'

@[simp] theorem graphFourierWeil_inl (y : HeisenbergGroup η) :
    graphFourierWeil hτ ha hn hψ hL χ ρ fact (SemidirectProduct.inl y) = heis ha ψ L y := by
  change relativeFourierWeil hτ ha hn hψ hL χ ρ fact
    (SemidirectProduct.mk y (graphToRelative hτ ha hn hL χ 1)) = _
  rw [map_one]
  exact relativeFourierWeil_inl hτ ha hn hψ hL χ ρ fact y

theorem graphFourierWeil_central (a : A) (f : lagrangianEquivariantSubmodule η ψ L) :
    graphFourierWeil hτ ha hn hψ hL χ ρ fact
      (SemidirectProduct.inr (NormalizedTwoCocycle.Extension.inl _ a)) f = (ρ a : ℂ) • f := by
  change relativeFourierWeil hτ ha hn hψ hL χ ρ fact
    (SemidirectProduct.inr (graphToRelative hτ ha hn hL χ (NormalizedTwoCocycle.Extension.inl _ a))) f = _
  rw [graphToRelative_inl, relativeFourierWeil_inr, relativeWeil_central]

include hτ hn in
theorem fourier_graph_rotation (g : isometryGroup η) (f : lagrangianEquivariantSubmodule η ψ L) :
    (gammaTilde hψ (.ofAdd (graphComparison η L g)) : ℂ) •
        fourier ha ψ hM L (rotation ha ψ hL g f) =
      (gammaTilde hψ (.ofAdd (graphComparison η M g)) : ℂ) •
        rotation ha ψ hM g (fourier ha ψ hM L f) := by
  rw [rotation_apply, rotation_apply, transport_fourier,
    fourier_comp ha hψ hM hL (hL.translate g),
    fourier_comp ha hψ hM (hM.translate g) (hL.translate g), smul_smul, smul_smul,
    maslovPhase, maslovPhase, ← Circle.coe_mul, ← Circle.coe_mul,
    ← map_mul (gammaTilde hψ), ← map_mul (gammaTilde hψ)]
  exact congrArg (fun w : QW k => (gammaTilde hψ (.ofAdd w) : ℂ) •
    fourier ha ψ hM (translate g L) (transport ψ g L f)) (graphComparison_triangle hτ ha hn hL hM g)

/-- The normalized Fourier isomorphism intertwines the entire action. -/
theorem fourier_graphFourierWeil
    (x : Jacobi (projection (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ)))
    (f : lagrangianEquivariantSubmodule η ψ L) :
    fourier ha ψ hM L (graphFourierWeil hτ ha hn hψ hL χ ρ fact x f) =
      graphFourierWeil hτ ha hn hψ hM χ ρ fact x (fourier ha ψ hM L f) := by
  rw [graphFourierWeil_apply, graphFourierWeil_apply, map_smul, map_smul, fourier_heis,
    ← map_smul (heis ha ψ M x.left), fourier_graph_rotation hτ ha hn hψ hL hM, map_smul]

/-- Change of polarization for the representation in graph coordinates. -/
def graphFourierWeilEquiv :
    Representation.Equiv (graphFourierWeil hτ ha hn hψ hL χ ρ fact)
      (graphFourierWeil hτ ha hn hψ hM χ ρ fact) :=
  Representation.Equiv.mk (fourierEquiv ha hψ hL hM)
    (fun x => LinearMap.ext (fourier_graphFourierWeil hτ ha hn hψ hL hM χ ρ fact x))

end Theta.FourierWeil

end Langlands
