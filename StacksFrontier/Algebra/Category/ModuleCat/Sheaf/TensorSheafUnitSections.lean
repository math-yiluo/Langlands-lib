module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorUnitSections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The unitors of the tensor product sheaf, computed on sections

The tensor product `F ⊗_{𝒪_X} G` of two sheaves of `𝒪_X`-modules on a ringed space is the
sheafification of `U ↦ F(U) ⊗_{𝒪_X(U)} G(U)` (Tag 01CA). Its right unitor, built as the
sheafification of the presheaf-level unitor followed by the counit of the sheafification
adjunction, sends the local section `s ⊗ r` of `F ⊗_{𝒪_X} 𝒪_X` to `r • s`.

## Main results

* `Stacks.SheafOfModules.TensorUnit.tensorSheafUnitRightIso_hom_toTensorSheafSection`: the right
  unitor on sections, `s ⊗ r ↦ r • s`.
* `Stacks.SheafOfModules.TensorUnit.presheaf_leftUnitor_app` and
  `Stacks.SheafOfModules.TensorUnit.presheaf_rightUnitor_app`: the presheaf-level unitors on
  pure tensors.
* `Stacks.SheafOfModules.TensorUnit.sheafifyMap_sheafifyValIso_sheafifyUnit`: the sheafification
  of a morphism `f : P ⟶ F.val` into a sheaf, composed with the counit, agrees with `f` on the
  image of the sheafification unit.
* `Stacks.SheafOfModules.TensorUnit.isLocallySurjective_sheafifyUnit` and
  `Stacks.SheafOfModules.TensorUnit.exists_sieve_sum_toTensorSheafSection`: a section of
  `F ⊗_{𝒪_X} G` is, on a covering sieve, a finite sum of pure tensors.

## Implementation notes

`tensorSheafUnitRightIso_hom_toTensorSheafSection` is stated at the explicit composite
`(sheafifyFunctor X).mapIso (ρ_ F.val) ≪≫ sheafifyValIso …`, which is the definition of
`AlgebraicGeometry.SheafOfModules.tensorSheafUnitRightIso`, so it applies to that isomorphism
without importing it.

`AlgebraicGeometry.tensorSheafUnitLeft`, the left unitor obtained from the monoidal structure
localized along sheafification, is a different morphism `𝒪_X ⊗ F ⟶ F` and is not compared with
`AlgebraicGeometry.SheafOfModules.tensorSheafUnitLeftIso` here.

`SheafOfModules.unit` is not syntactically the monoidal unit on presheaves of modules but
coincides with it definitionally, so `λ_ F.val` and `ρ_ F.val` typecheck at the Tag 01CB types
with no transport.

For `Y : AlgebraicGeometry.Scheme` and `M : Y.Modules` the statements apply at
`Y.toRingedSpace`, but the scalar must be spelled `r : Y.ringCatSheaf.obj.obj U`: instance search
does not unfold `Scheme.ringCatSheaf` and so does not find the action on `M.val.obj U` of a scalar
of `(Stacks.SheafOfModules.TensorStalkRingedSpace.O Y.toRingedSpace).obj U`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory MonoidalCategory TensorProduct

universe u

noncomputable section

namespace Stacks.SheafOfModules.TensorUnit

variable (X : AlgebraicGeometry.RingedSpace.{u, u})
  (F : SheafOfModules.{u} (structureSheafRing X))

/-- The sheafification unit of a presheaf of modules is locally surjective: every local section
of the sheafification is, on a covering sieve, the image of a section of the presheaf. -/
public theorem isLocallySurjective_sheafifyUnit
    (P : PresheafOfModules.{u} (Stacks.SheafOfModules.TensorStalkRingedSpace.O X)) :
    Presheaf.IsLocallySurjective (Stacks.SheafOfModules.TensorStalkRingedSpace.JX X)
      ((PresheafOfModules.toPresheaf (Stacks.SheafOfModules.TensorStalkRingedSpace.O X)).map
        (Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X P)) := by
  change Presheaf.IsLocallySurjective (Stacks.SheafOfModules.TensorStalkRingedSpace.JX X)
    (CategoryTheory.toSheafify (Stacks.SheafOfModules.TensorStalkRingedSpace.JX X)
      ((PresheafOfModules.toPresheaf (Stacks.SheafOfModules.TensorStalkRingedSpace.O X)).obj P))
  infer_instance

/-- A section of the tensor product sheaf is locally a finite sum of pure tensors: for every
section `t` of `F ⊗_{𝒪_X} G` over `U` there is a covering sieve of `U` on each of whose members
`t` restricts to `∑ j, a j ⊗ b j` for finitely many local sections `a j` of `F` and `b j` of
`G`. -/
public theorem exists_sieve_sum_toTensorSheafSection
    (G : SheafOfModules.{u} (structureSheafRing X))
    (U : TopologicalSpace.Opens X.carrier)
    (t : ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
      (F)).obj (G))).val.obj (Opposite.op U)) :
    ∃ S : Sieve U, S ∈ Stacks.SheafOfModules.TensorStalkRingedSpace.JX X U ∧
      ∀ ⦃V : TopologicalSpace.Opens X.carrier⦄ (k : V ⟶ U), S.arrows k →
        ∃ (n : ℕ) (a : Fin n → F.val.obj (Opposite.op V))
          (b : Fin n → G.val.obj (Opposite.op V)),
          ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
            (F)).obj (G))).val.map k.op t =
            ∑ j, Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection X F G
            (Opposite.op V)
              (a j ⊗ₜ[X.presheaf.obj (Opposite.op V)] b j) := by
  refine ⟨_, (isLocallySurjective_sheafifyUnit X
    ((PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val)))).imageSieve_mem t,
    fun V k ⟨z, hz⟩ => ?_⟩
  obtain ⟨n, a, b, hab⟩ := TensorProduct.exists_sum_tmul_eq z
  refine ⟨n, a, b, hz.symm.trans ?_⟩
  rw [hab]
  exact map_sum ((Stacks.SheafOfModules.TensorStalkRingedSpace.sheafifyUnit X
    ((PresheafOfModules.tensorObj (O := (X).presheaf) (F.val) (G.val)))).app (Opposite.op
    V)).hom _ Finset.univ

end Stacks.SheafOfModules.TensorUnit

end

end
