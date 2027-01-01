import Langlands.Theta.FourierWeil.FinitePushout

/-! # Common coordinates for the genuine finite Weil representations -/

noncomputable section

namespace Langlands.Theta.FourierWeil

open Langlands.Witt Langlands.HeisenbergGroup WittGauss Langlands.GroupTheory
open Langlands.LinearMap.BilinForm (isometryGroup)
open CentralTwoCocycle (toCenter)
attribute [local instance] Langlands.trivialCoefficientAction

universe u v w

variable {k V : Type u} [Field k] [Invertible (2 : k)] [Finite k] {ψ : AddChar k ℂ}

/-- A choice of intermediate coefficients through which the eighth-root character factors. -/
structure WeilFactor (hψ : ψ ≠ 1) where
  A : Type v
  [grp : CommGroup A]
  χ : Multiplicative (QW k) →* A
  θ : A →* rootsOfUnity 8 ℂ
  fact : θ.comp χ = gammaTildeEight hψ

attribute [instance] WeilFactor.grp

namespace WeilFactor

/-- The full Witt group as the intermediate coefficient group. -/
def full (hψ : ψ ≠ 1) : WeilFactor.{u,u+1} hψ where
  A := Multiplicative (QW k)
  χ := MonoidHom.id _
  θ := gammaTildeEight hψ
  fact := rfl

variable [AddCommGroup V] [Module k V] [Finite V]
  {η : LinearMap.BilinForm k V} {L : Submodule k V} {hψ : ψ ≠ 1}
  (D : WeilFactor.{u,v} hψ) (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
  (hL : IsLagrangian η L)

/-- The actual pushout, with coefficients chosen by `D`. -/
abbrev Cover := CentralPushout ((graphCocycle hτ ha hn).map D.χ).groupExtension
  ((graphCocycle hτ ha hn).map D.χ).groupExtension_central (toCenter D.θ)

/-- Projection of the pushout to the symplectic group. -/
abbrev proj : D.Cover hτ ha hn →* isometryGroup η :=
  centralPushoutProjection _ ((graphCocycle hτ ha hn).map D.χ).groupExtension_central (toCenter D.θ)

/-- The central eighth roots. -/
abbrev center : rootsOfUnity 8 ℂ →* D.Cover hτ ha hn :=
  centralPushoutInl _ ((graphCocycle hτ ha hn).map D.χ).groupExtension_central (toCenter D.θ)

private def identify : GraphExtension hτ ha hn (D.θ.comp D.χ) ≃*
    GraphExtension hτ ha hn (gammaTildeEight hψ) where
  toFun x := ⟨x.left, x.right⟩
  invFun x := ⟨x.left, x.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    refine NormalizedTwoCocycle.Extension.ext ?_ rfl
    rw [graph_mul_left hτ ha hn (gammaTildeEight hψ)]
    exact (graph_mul_left hτ ha hn (D.θ.comp D.χ) x y).trans
      (congrArg (x.left * y.left * ·) (DFunLike.congr_fun D.fact _))

/-- Every such pushout has the same graph coordinates, independent of `D`. -/
def coords : D.Cover hτ ha hn ≃* GraphExtension hτ ha hn (gammaTildeEight hψ) :=
  (((graphCocycle hτ ha hn).map D.χ).mapEquivPushout D.θ).symm.trans (D.identify hτ ha hn)

@[simp] theorem coords_center (z : rootsOfUnity 8 ℂ) :
    D.coords hτ ha hn (D.center hτ ha hn z) = NormalizedTwoCocycle.Extension.inl _ z := by
  unfold center coords
  erw [MulEquiv.trans_apply, ← CentralTwoCocycle.mapEquivPushout_inl, MulEquiv.symm_apply_apply]
  rfl

@[simp] theorem coords_right (x : D.Cover hτ ha hn) :
    (D.coords hτ ha hn x).right = D.proj hτ ha hn x := by
  let e := ((graphCocycle hτ ha hn).map D.χ).mapEquivPushout D.θ
  obtain ⟨y, rfl⟩ := e.surjective x
  change (e.symm (e y)).right = _
  rw [MulEquiv.symm_apply_apply]
  exact (CentralTwoCocycle.projection_mapEquivPushout _ D.θ y).symm

/-- The semidirect product representation for this factorization. -/
abbrev jacobiRep := pushoutFourierWeil hτ ha hn hψ hL D.χ D.θ D.fact

/-- Its restriction to the pushout. -/
abbrev weil := pushoutWeil hτ ha hn hψ hL D.χ D.θ D.fact

theorem jacobiRep_apply (x : Jacobi (D.proj hτ ha hn))
    (f : lagrangianEquivariantSubmodule η ψ L) :
    D.jacobiRep hτ ha hn hL x f = ((D.coords hτ ha hn x.right).left.val : ℂ) •
      (gammaTilde hψ (.ofAdd (graphComparison η L (D.proj hτ ha hn x.right))) : ℂ) •
        heis ha ψ L x.left (rotation ha ψ hL (D.proj hτ ha hn x.right) f) := by
  rw [← D.coords_right hτ ha hn]
  exact graphFourierWeil_apply hτ ha hn hψ hL (D.θ.comp D.χ) (rootsOfUnitytoCircle 8)
    (factor_circle hψ D.χ D.θ D.fact) (pushoutCoordinates ((graphCocycle hτ ha hn).map D.χ) D.θ x) f

theorem weil_apply (x : D.Cover hτ ha hn) (f : lagrangianEquivariantSubmodule η ψ L) :
    D.weil hτ ha hn hL x f = ((D.coords hτ ha hn x).left.val : ℂ) •
      (gammaTilde hψ (.ofAdd (graphComparison η L (D.proj hτ ha hn x))) : ℂ) •
        rotation ha ψ hL (D.proj hτ ha hn x) f := by
  refine (D.jacobiRep_apply hτ ha hn hL (SemidirectProduct.inr x) f).trans ?_
  rw [SemidirectProduct.left_inr, map_one]
  rfl

variable (E : WeilFactor.{u,w} hψ)

/-- Identify two pushouts of the graph extension with the same composite character. -/
def change : D.Cover hτ ha hn ≃* E.Cover hτ ha hn :=
  (D.coords hτ ha hn).trans (E.coords hτ ha hn).symm

@[simp] theorem coords_change (x : D.Cover hτ ha hn) :
    E.coords hτ ha hn (D.change hτ ha hn E x) = D.coords hτ ha hn x :=
  (E.coords hτ ha hn).apply_symm_apply _

@[simp] theorem change_center (z : rootsOfUnity 8 ℂ) :
    D.change hτ ha hn E (D.center hτ ha hn z) = E.center hτ ha hn z := by
  apply (E.coords hτ ha hn).injective
  rw [coords_change, coords_center, coords_center]

@[simp] theorem proj_change (x : D.Cover hτ ha hn) :
    E.proj hτ ha hn (D.change hτ ha hn E x) = D.proj hτ ha hn x := by
  rw [← coords_right, coords_change, coords_right]

theorem weil_change (x : D.Cover hτ ha hn) :
    E.weil hτ ha hn hL (D.change hτ ha hn E x) = D.weil hτ ha hn hL x := by
  apply LinearMap.ext
  intro f
  rw [weil_apply, weil_apply, coords_change, proj_change]

end WeilFactor

end Langlands.Theta.FourierWeil
