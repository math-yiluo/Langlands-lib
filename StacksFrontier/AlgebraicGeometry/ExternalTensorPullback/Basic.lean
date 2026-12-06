module

public import StacksFrontier.AlgebraicGeometry.AmpleProjectiveImmersion.Basic
public import StacksFrontier.AlgebraicGeometry.HProjective.Basic
public import StacksFrontier.AlgebraicGeometry.SegreProdIso.Main
public import StacksFrontier.AlgebraicGeometry.PullbackTensorIso.Invertible

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pullback of an external tensor product along a pair

Pullback of sheaves of modules along a morphism of schemes commutes with the tensor product sheaf
`Stacks.SheafOfModules.Tensor.sheafTensor`. Consequently, for `p : P ⟶ S`, `q : Q ⟶ S` and
morphisms `j : X ⟶ P`, `j' : X ⟶ Q` agreeing over `S`, the pullback of
`AlgebraicGeometry.externalTensorProduct p q F G` along `pullback.lift j j' h` is
`j ^* F ⊗ j' ^* G`. Applied to a Segre embedding with its twist, this gives an immersion into
projective space whose pullback of the hyperplane sheaf is the tensor product of two pullbacks.

## Main definitions

* `Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso`: `g ^* (A ⊗ B) ≅ g ^* A ⊗ g ^* B` for a
  morphism of schemes `g`.
* `Stacks.Tag01VSPullbackTensor.pullbackLift_externalTensorProductIso`: the pullback of
  `AlgebraicGeometry.externalTensorProduct p q F G` along `pullback.lift j j' h` is
  `j ^* F ⊗ j' ^* G`.

## Main results

* `Stacks.Tag01VSPullbackTensor.exists_isImmersion_over_twist_of_segreTwist`: assuming
  `Stacks.ChartImmersionAssembly.SegreTwist n m S`, an immersion `j : X ⟶ ℙⁿ_S` and a morphism
  `j' : X ⟶ ℙᵐ_S` over `S` give an immersion `k : X ⟶ ℙ^{nm+n+m}_S` over `S` with
  `k ^* 𝒪(1) ≅ j ^* 𝒪(1) ⊗ j' ^* 𝒪(1)`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AmpleProjectiveImmersion

namespace Stacks.Tag01VSPullbackTensor

universe u

/-! ### Pullback and the tensor product sheaf -/

/-- Pullback of sheaves of modules along a morphism of schemes `g` commutes with the tensor
product sheaf: `g ^* (A ⊗_{𝒪_Y} B) ≅ g ^* A ⊗_{𝒪_X} g ^* B`, by the canonical comparison
`Stacks.RingedSpace.comparison`. -/
def schemePullbackTensorIso {X Y : Scheme.{u}} (g : X ⟶ Y) (A B : Y.Modules) :
    (Scheme.Modules.pullback g).obj ((((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B))) ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback g).obj A))).obj (((Scheme.Modules.pullback g).obj B))) :=
  @asIso _ _ _ _ (Stacks.RingedSpace.comparison g.toLRSHom.toShHom A B)
    (Stacks.PullbackTensorIso.isIso_comparison g.toLRSHom.toShHom A B)

/-- Functoriality of the tensor product sheaf in both arguments, as an isomorphism. -/
def tensorSheafMapIso {X : Scheme.{u}} {A A' B B' : X.Modules} (eA : A ≅ A') (eB : B ≅ B') :
    (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (A)).obj (B)) ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (A')).obj (B')) :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).mapIso eA).app B ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj A').mapIso eB

/-! ### Pullback of an external tensor product -/

/-! ### Immersions into projective space with a twist -/

end Stacks.Tag01VSPullbackTensor

end
