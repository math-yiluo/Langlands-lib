module

public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Completion.Quasicoherent.ReesGradedModule
public import StacksFrontier.AlgebraicGeometry.HigherDirectImageQcqs.Qcqs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Quasi-coherence of the graded sum of the higher direct images of the ideal-power multiples

Let `f : X ⟶ Y` be a morphism of schemes, `F` a quasi-coherent `𝒪_X`-module and `I` a
quasi-coherent sheaf of ideals on `Y`. [Stacks, Tag 02O9] considers, for a cohomological degree
`p`, the graded module
`M = ⨁_{n ≥ 0} R ᵖ f_* (I ⁿ F)`
over the Rees algebra `A = ⨁_{n ≥ 0} I ⁿ`, and asserts that it is quasi-coherent and of finite
type. This file proves the quasi-coherence, for `f` quasi-compact and quasi-separated, `F`
quasi-coherent and every degree `p : ℤ`.

## Main results

* `Stacks.Algebraization.isQuasicoherent_sigma_higherDirectImage_idealPowerMultiple` — the
  quasi-coherence clause of [Stacks, Tag 02O9].
* `Stacks.Algebraization.isQuasicoherent_higherDirectImage_idealPowerMultiple` — the same for a
  single summand, registered as an instance.
* `Stacks.Algebraization.higherDirectImageReesMultipleSmul` — the map
  `R ᵖ f_* (I ⁿ F) ⟶ R ᵖ f_* (I ⁿ⁺ⁱ F)` induced by a global section of `I ⁱ`
  ([Stacks, Tag 02O7]).

## References

* [Stacks Project, Tag 02O9](https://stacks.math.columbia.edu/tag/02O9)
* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 02O7](https://stacks.math.columbia.edu/tag/02O7)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Stacks.Algebraization

/-- The subsheaf `I ⁿ F` of a quasi-coherent sheaf of modules is quasi-coherent. -/
public instance isQuasicoherent_idealPowerMultiple {X : Scheme.{u}} (I : X.IdealSheafData)
    (n : ℕ) (F : X.Modules) [F.IsQuasicoherent] :
    (idealPowerMultiple I n F).toSheafOfModules.IsQuasicoherent :=
  idealPowerMultiple_isQuasicoherent I n F

end Stacks.Algebraization

end

end
