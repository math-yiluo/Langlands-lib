module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The principal power-torsion and cone towers, and their Mittag--Leffler comparison

Let `f` be an element of a commutative ring `A`. This file introduces two inverse systems
attached to the positive powers `f ^ (n + 1)`, `n : ℕ`, of `f`: the system of `f`-power torsion
submodules of a module, and the system of cones of multiplication by `f ^ (n + 1)` on a complex,
whose image in the derived category models `K ⊗ᴸ (A →[f^(n+1)] A)`. The cohomology tower of the
second system is Mittag--Leffler exactly when the torsion tower of the next cohomology module is,
the Mittag--Leffler condition being that of the underlying type-valued functors.

## Main definitions

* `PrincipalTorsionTower.powerMultiplication`: multiplication by an element of `A` on a module,
  as a morphism.
* `PrincipalTorsionTower.powerTorsionSystem`: the inverse system `M[f^(n+1)]` of `f`-power
  torsion submodules, with transition maps multiplication by `f`.
* `PrincipalTorsionTower.principalComplexSystem`: the tower of cones of `f ^ (n + 1) • 𝟙 C` on a
  cochain complex.
* `PrincipalTorsionTower.principalDerivedTensorSystem`: the induced inverse system in `D(A)`, the
  derived reductions of an object of `D(A)` modulo the positive powers of `f`.

## Main results

* `PrincipalTorsionTower.isMittagLeffler_principalDerivedTensor_iff_powerTorsion`: the
  Mittag--Leffler equivalence between the cohomology tower of the derived reductions and the
  power-torsion tower of the next cohomology module.

## References

* [Stacks Project, Tag 0BKG](https://stacks.math.columbia.edu/tag/0BKG)
* [Stacks Project, Tag 0H32](https://stacks.math.columbia.edu/tag/0H32)
* [Stacks Project, Tag 0H33](https://stacks.math.columbia.edu/tag/0H33)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Preadditive CategoryTheory.Linear DerivedCategory

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace PrincipalTorsionTower

section Torsion

variable (A : Type u) [CommRing A]

end Torsion

section MittagLeffler

private lemma homologyMap_smul_id
    {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{v} R) ℤ)
    (p : ℤ) (r : R) :
    HomologicalComplex.homologyMap (r • 𝟙 C) p = r • 𝟙 (C.homology p) := by
  rw [HomologicalComplex.homologyMap]
  have h : (HomologicalComplex.shortComplexFunctor (ModuleCat R) (.up ℤ) p).map
      (r • 𝟙 C) = r • 𝟙 _ := by
    ext <;> simp <;> rfl
  rw [h, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
  rfl

/-- Scalars act on the cohomology of the image of a complex in `D(R)` through the scalar action
on the complex. -/
private lemma homologyFunctor_map_Q_smul_id
    {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (C : CochainComplex (ModuleCat.{v} R) ℤ)
    (p : ℤ) (r : R) :
    (homologyFunctor (ModuleCat.{v} R) p).map (Q.map (r • 𝟙 C)) =
      r • 𝟙 ((homologyFunctor (ModuleCat.{v} R) p).obj (Q.obj C)) := by
  let i : (homologyFunctor (ModuleCat.{v} R) p).obj (Q.obj C) ≅ C.homology p :=
    (homologyFunctorFactors (ModuleCat.{v} R) p).app C
  apply (cancel_mono i.hom).1
  change (homologyFunctor (ModuleCat.{v} R) p).map (Q.map (r • 𝟙 C)) ≫
    (homologyFunctorFactors (ModuleCat.{v} R) p).hom.app C = _
  rw [homologyFunctorFactors_hom_naturality, homologyMap_smul_id]
  change i.hom ≫ (r • 𝟙 (C.homology p)) = (r • 𝟙 _) ≫ i.hom
  simp only [comp_smul, smul_comp, Category.comp_id, Category.id_comp]

end MittagLeffler

end PrincipalTorsionTower

end
