module

public import Mathlib.Algebra.DirectSum.Ring
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerIntegerCoherence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The graded ring and graded module structures on the sections of the twists

Let `𝒪` be a sheaf of commutative rings on a site with a terminal object and let `L` be an
invertible sheaf of `𝒪`-modules. The coherent multiplication of the integer tensor powers of
`L` makes the section ring `⨁ n : ℕ, Γ(L^{⊗ n})` a graded commutative ring and the section
module `⨁ j : ℤ, Γ(F ⊗ L^{⊗ j})` of a sheaf of modules `F` a graded module over it.

## Main definitions

* `Stacks.SheafOfModules.tensorSectionsAt` is the section of a tensor product of sheaves of
  modules determined by a pair of sections of the factors.
* `Stacks.SheafOfModules.sectionRingMul` multiplies two homogeneous sections of tensor powers.
* `Stacks.SheafOfModules.sectionModuleAction` acts by a homogeneous section of a tensor power
  on a homogeneous section of a twist.
* `Stacks.SheafOfModules.tensorPowerMulSectionAt` multiplies a section of `L^{⊗ n}` and a
  section of `L^{⊗ m}` over an arbitrary object, and
  `Stacks.SheafOfModules.tensorPowerMulHom` multiplies two morphisms `𝒪 ⟶ L^{⊗ n}`,
  `𝒪 ⟶ L^{⊗ m}`.
* `Stacks.SheafOfModules.twistActionHom` is multiplication of the twist `F ⊗ L^{⊗ j}` by a
  morphism `𝒪 ⟶ L^{⊗ n}`, as a morphism of sheaves, and
  `Stacks.SheafOfModules.globalSectionHom` is the morphism `𝒪 ⟶ M` determined by a global
  section of `M`.
* `Stacks.SheafOfModules.SectionRingStructure` and
  `Stacks.SheafOfModules.SectionModuleStructure` package a graded ring, resp. module,
  structure together with the requirement that it be the one above on homogeneous elements.

## Main results

* `Stacks.SheafOfModules.sectionRingStructure_exists`: the section ring carries a graded
  commutative ring structure whose homogeneous product is `sectionRingMul`.
* `Stacks.SheafOfModules.sectionModuleStructure_exists`: the section module carries a module
  structure over the section ring whose action on homogeneous elements is
  `sectionModuleAction`.
* `Stacks.SheafOfModules.tensorSections_leftUnitorAt`,
  `Stacks.SheafOfModules.tensorSections_rightUnitorAt`,
  `Stacks.SheafOfModules.tensorSections_braidingAt`,
  `Stacks.SheafOfModules.tensorSections_associatorAt` and
  `Stacks.SheafOfModules.tensorSections_tensorProductIsoAt` evaluate the coherence
  isomorphisms of the monoidal structure on such sections; they are the section-level
  calculus that homogeneous localization consumes.
* `Stacks.SheafOfModules.sectionRingGradingGradedRing` and
  `Stacks.SheafOfModules.sectionModuleGradedSMul` record that the homogeneous components of
  `StacksFrontier/Topology/Sheaves/Modules/InvertibleAndOperators/SectionRing.lean` are an internal
  grading for these structures, which is what homogeneous localization consumes.

## Implementation notes

A homogeneous product is transported from the coherent multiplication
`L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` of Tag 01CU along the pairing of global sections, so the
graded ring axioms are the coherence laws of that multiplication evaluated on sections. The
unit, associativity and commutativity laws hold on the nose only after reindexing the degree,
so each law is proved by transporting the corresponding identity along
`Stacks.SheafOfModules.TensorPower.tensorPowerReindex` and then cancelling the two
reindexings against each other.

The module axioms are proved not on sections directly but on the sheaf morphisms they induce:
`twistActionHom` is the action of a *global section* of `L^{⊗ n}`, i.e. a morphism from the
unit, as a morphism of sheaves, and the associativity and unit laws for the action are
equalities of such morphisms. Those are checked on pure tensors by `tensorSheaf_hom_ext`,
which is where the universal property of sheafification enters. Evaluating them back on
sections, through `globalSectionHom`, gives the laws for `sectionModuleAction`.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped DirectSum TensorProduct

universe v u w

namespace Stacks.SheafOfModules

attribute [local implicit_reducible] TensorSheafification.structureSheaf Tensor.sheafTensor

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasTerminal C]
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (TensorSheafification.structureRingPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

omit [HasTerminal C] in
/-- The unit of the sheafification adjunction is natural in the presheaf of modules: the
sheafification of a morphism, evaluated on the image of a section under the unit, is the image
under the unit of the value of the morphism on that section. -/
theorem toSheafify_app_map_obj
    {P Q : PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj}
    (f : P ⟶ Q) (U : Cᵒᵖ) (x : P.obj U) :
    (((TensorSheafification.sheafify O hO).map f).val.app U)
        ((TensorSheafification.toSheafify O hO P).app U x) =
      (TensorSheafification.toSheafify O hO Q).app U ((f.app U) x) :=
  (congrArg (fun k => (k.app U) x)
    ((TensorSheafification.sheafifyAdjunction O hO).unit.naturality f)).symm

omit [HasTerminal C] in
/-- The triangle identity of the sheafification adjunction, on sections: the counit undoes the
unit on the sections of a sheaf of modules. -/
theorem sheafifyCounit_toSheafify_app
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (U : Cᵒᵖ) (x : M.val.obj U) :
    ((TensorSheafification.sheafifyAdjunction O hO).counit.app M).val.app U
      ((TensorSheafification.toSheafify O hO M.val).app U x) = x :=
  congrArg (fun f => (f.app U) x)
    ((TensorSheafification.sheafifyAdjunction O hO).right_triangle_components M)

section

omit [HasTerminal C]

/-- The section of the tensor product sheaf `F ⊗ G` over `U` determined by a section of `F`
and a section of `G` over `U`: the image of the pure tensor under the unit of the
sheafification adjunction. -/
noncomputable def tensorSectionsAt (U : Cᵒᵖ)
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : F.val.obj U) (t : G.val.obj U) :
    ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O)
        (forget₂ CommRingCat RingCat) (hO)⟩).obj (F)).obj (G))).val.obj U :=
  (TensorSheafification.toSheafify O hO (F.val ⊗ G.val)).app U
    (s ⊗ₜ[(O.obj U)] t)

/-- The tensor product of two morphisms of sheaves of modules sends the section determined by
a pair of sections to the section determined by their images. -/
theorem tensorSections_tensorMapAt (U : Cᵒᵖ)
    (F F' G G' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (f : F ⟶ F') (g : G ⟶ G')
    (s : F.val.obj U) (t : G.val.obj U) :
    (((Invertible.tensorProductBifunctor O hO).map
      (X := (F, G)) (Y := (F', G')) (f, g)).val.app
      U)
      (tensorSectionsAt O hO U F G s t) =
        tensorSectionsAt O hO U F' G' (f.val.app U s)
          (g.val.app U t) := by
  change (((TensorSheafification.sheafify O hO).map (f.val ⊗ₘ g.val)).val.app U)
      ((TensorSheafification.toSheafify O hO (F.val ⊗ G.val)).app U (s ⊗ₜ t)) = _
  refine (toSheafify_app_map_obj (O := O) (hO := hO) (f := f.val ⊗ₘ g.val) U
    (s ⊗ₜ t)).trans ?_
  change (TensorSheafification.toSheafify O hO (F'.val ⊗ G'.val)).app U
      (((f.val ⊗ₘ g.val).app U) (s ⊗ₜ t)) =
    (TensorSheafification.toSheafify O hO (F'.val ⊗ G'.val)).app U
      ((f.val.app U s) ⊗ₜ (g.val.app U t))
  congr 1

/-- The left unitor sends the section determined by the unit section `1` of the structure sheaf
and a section `t` back to `t`. -/
theorem tensorSections_leftUnitorAt (U : Cᵒᵖ)
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (t : M.val.obj U) :
    (((Invertible.tensorProductLeftUnitor O hO M).hom.val.app U)
      (tensorSectionsAt O hO U (SheafOfModules.unit (TensorSheafification.structureSheaf O hO)) M
        (1 : O.obj U) t)) = t := by
  change ((TensorSheafification.sheafifyAdjunction O hO).counit.app M).val.app U
      ((((TensorSheafification.sheafify O hO).map (λ_ M.val).hom).val.app U)
        ((TensorSheafification.toSheafify O hO
          (𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj)
            ⊗ M.val)).app U
          ((1 : O.obj U) ⊗ₜ t))) = t
  refine Eq.trans (congrArg
    (fun y => ((TensorSheafification.sheafifyAdjunction O hO).counit.app M).val.app U y)
    (toSheafify_app_map_obj (O := O) (hO := hO) (f := (λ_ M.val).hom)
      U ((1 : O.obj U) ⊗ₜ t))) ?_
  refine Eq.trans (sheafifyCounit_toSheafify_app (O := O) (hO := hO) M U
    (((λ_ M.val).hom.app U) ((1 : O.obj U) ⊗ₜ t))) ?_
  let _i : CommRing ↑(((TensorSheafification.structureSheaf O hO).obj).obj U) :=
    inferInstanceAs (CommRing (O.obj U))
  change ((λ_ (M.val.obj U)).hom) (1 ⊗ₜ t) = t
  rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  exact one_smul _ _

/-- The right unitor sends the section determined by a section `t` and the unit section `1` of
the structure sheaf back to `t`. -/
theorem tensorSections_rightUnitorAt (U : Cᵒᵖ)
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (t : M.val.obj U) :
    (((Invertible.tensorProductRightUnitor O hO M).hom.val.app U)
      (tensorSectionsAt O hO U M (SheafOfModules.unit (TensorSheafification.structureSheaf O hO))
        t (1 : O.obj U))) = t := by
  unfold TensorSheafification.structureSheaf at *
  change ((TensorSheafification.sheafifyAdjunction O hO).counit.app M).val.app U
      ((((TensorSheafification.sheafify O hO).map (ρ_ M.val).hom).val.app U)
        ((TensorSheafification.toSheafify O hO
          (M.val
            ⊗ 𝟙_ (PresheafOfModules.{w} (TensorSheafification.structureSheaf O hO).obj))).app U
          (t ⊗ₜ (1 : O.obj U)))) = t
  refine Eq.trans (congrArg
    (fun y => ((TensorSheafification.sheafifyAdjunction O hO).counit.app M).val.app U y)
    (toSheafify_app_map_obj (O := O) (hO := hO) (f := (ρ_ M.val).hom)
      U (t ⊗ₜ (1 : O.obj U)))) ?_
  refine Eq.trans (sheafifyCounit_toSheafify_app (O := O) (hO := hO) M U
    (((ρ_ M.val).hom.app U) (t ⊗ₜ (1 : O.obj U)))) ?_
  let _i : CommRing ↑(((TensorSheafification.structureSheaf O hO).obj).obj U) :=
    inferInstanceAs (CommRing (O.obj U))
  change ((ρ_ (M.val.obj U)).hom) (t ⊗ₜ (1 : O.obj U)) = t
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  exact one_smul _ _

/-- The braiding exchanges the two sections determining a section of a tensor product. -/
theorem tensorSections_braidingAt (U : Cᵒᵖ)
    (F G : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : F.val.obj U) (t : G.val.obj U) :
    (((Invertible.tensorProductBraiding O hO F G).hom.val.app U)
      (tensorSectionsAt O hO U F G s t)) =
      tensorSectionsAt O hO U G F t s := by
  unfold TensorSheafification.structureSheaf at *
  let _i : CommRing ↑(((TensorSheafification.structureSheaf O hO).obj).obj U) :=
    inferInstanceAs (CommRing (O.obj U))
  have hβApp : (ConcreteCategory.hom ((β_ F.val G.val).hom.app U))
      (s ⊗ₜ t) = t ⊗ₜ s := by
    exact ModuleCat.MonoidalCategory.braiding_hom_apply s t
  change (((TensorSheafification.sheafify O hO).map (β_ F.val G.val).hom).val.app
      U)
      ((TensorSheafification.toSheafify O hO (F.val ⊗ G.val)).app U (s ⊗ₜ t)) = _
  exact (toSheafify_app_map_obj (O := O) (hO := hO)
    (f := (β_ F.val G.val).hom) U (s ⊗ₜ t)).trans
    (congrArg (fun y => (TensorSheafification.toSheafify O hO (G.val ⊗ F.val)).app U y) hβApp)

/-- The associator reassociates the three sections determining a section of an iterated tensor
product. -/
theorem tensorSections_associatorAt (U : Cᵒᵖ)
    (F G H : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (s : F.val.obj U) (t : G.val.obj U)
    (u : H.val.obj U) :
    (((Invertible.tensorProductAssociator O hO F G H).hom.val.app U)
      (tensorSectionsAt O hO U ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨O,
          Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (F)).obj
          (G))) H
        (tensorSectionsAt O hO U F G s t) u)) =
      tensorSectionsAt O hO U F ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨O,
          Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (G)).obj
          (H))) s
        (tensorSectionsAt O hO U G H t u) := by
  unfold TensorSheafification.structureSheaf at *
  let fLeft := TensorSheafification.toSheafify O hO (F.val ⊗ G.val) ▷ H.val
  let fRight := F.val ◁ TensorSheafification.toSheafify O hO (G.val ⊗ H.val)
  let _iL : IsIso ((TensorSheafification.sheafify O hO).map fLeft) :=
    TensorSheafification.isIso_sheafify_map_whiskerRight O hO
      (TensorSheafification.toSheafify O hO (F.val ⊗ G.val)) H.val
      (TensorSheafification.isIso_sheafify_map_toSheafify O hO (F.val ⊗ G.val))
  let _iR : IsIso ((TensorSheafification.sheafify O hO).map fRight) :=
    TensorSheafification.isIso_sheafify_map_whiskerLeft O hO F.val
      (TensorSheafification.toSheafify O hO (G.val ⊗ H.val))
      (TensorSheafification.isIso_sheafify_map_toSheafify O hO (G.val ⊗ H.val))
  let eLeft := asIso ((TensorSheafification.sheafify O hO).map fLeft)
  let eRight := asIso ((TensorSheafification.sheafify O hO).map fRight)
  let _i : CommRing ↑(((TensorSheafification.structureSheaf O hO).obj).obj U) :=
    inferInstanceAs (CommRing (O.obj U))
  let x : ((F.val ⊗ G.val) ⊗ H.val).obj U := (s ⊗ₜ t) ⊗ₜ u
  let y : ((((TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val)).val ⊗ H.val).obj U) :=
      (TensorSheafification.toSheafify O hO (F.val ⊗ G.val)).app U (s ⊗ₜ t) ⊗ₜ u
  let z : (F.val ⊗ (G.val ⊗ H.val)).obj U := s ⊗ₜ (t ⊗ₜ u)
  let x' : (F.val ⊗ ((TensorSheafification.sheafify O hO).obj (G.val ⊗ H.val)).val).obj U := s ⊗ₜ
      (TensorSheafification.toSheafify O hO (G.val ⊗ H.val)).app U
        (t ⊗ₜ u)
  have hLeftMap : (eLeft.hom.val.app U)
      ((TensorSheafification.toSheafify O hO
        (((F.val ⊗ G.val) ⊗ H.val))).app U x) =
      (TensorSheafification.toSheafify O hO
        (((TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val)).val ⊗ H.val)).app U y := by
    change (((TensorSheafification.sheafify O hO).map fLeft).val.app U)
        ((TensorSheafification.toSheafify O hO ((F.val ⊗ G.val) ⊗ H.val)).app U x) = _
    calc
      _ = (TensorSheafification.toSheafify O hO
          (((TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val)).val ⊗ H.val)).app U
          ((fLeft.app U) x) :=
        toSheafify_app_map_obj (O := O) (hO := hO) (f := fLeft) U x
      _ = (TensorSheafification.toSheafify O hO
          (((TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val)).val ⊗ H.val)).app U y := by
        rfl
  have hLeftInv : (eLeft.inv.val.app U)
      ((TensorSheafification.toSheafify O hO
        (((TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val)).val ⊗ H.val)).app U y) =
      (TensorSheafification.toSheafify O hO ((F.val ⊗ G.val) ⊗ H.val)).app U x := by
    rw [← hLeftMap]
    change ((eLeft.hom ≫ eLeft.inv).val.app U)
      ((TensorSheafification.toSheafify O hO ((F.val ⊗ G.val) ⊗ H.val)).app U x) = _
    rw [eLeft.hom_inv_id]
    rfl
  have hAlphaApp : ((α_ F.val G.val H.val).hom.app U) x = z := by
    change ((CategoryTheory.MonoidalCategoryStruct.associator F.val G.val H.val).hom.app U) x = z
    exact ModuleCat.MonoidalCategory.associator_hom_apply s t u
  have hAlpha : (((TensorSheafification.sheafify O hO).map (α_ F.val G.val H.val).hom).val.app U)
      ((TensorSheafification.toSheafify O hO ((F.val ⊗ G.val) ⊗ H.val)).app U x) =
      (TensorSheafification.toSheafify O hO (F.val ⊗ (G.val ⊗ H.val))).app U z := by
    calc
      _ = (TensorSheafification.toSheafify O hO (F.val ⊗ (G.val ⊗ H.val))).app U
          ((α_ F.val G.val H.val).hom.app U x) :=
        toSheafify_app_map_obj (O := O) (hO := hO)
          (f := (α_ F.val G.val H.val).hom) U x
      _ = (TensorSheafification.toSheafify O hO (F.val ⊗ (G.val ⊗ H.val))).app U z := by
        rw [hAlphaApp]
  have hRightMap : (eRight.hom.val.app U)
      ((TensorSheafification.toSheafify O hO (F.val ⊗ (G.val ⊗ H.val))).app U z) =
      (TensorSheafification.toSheafify O hO
        (F.val ⊗ ((TensorSheafification.sheafify O hO).obj (G.val ⊗ H.val)).val)).app U x' := by
    change (((TensorSheafification.sheafify O hO).map fRight).val.app U)
        ((TensorSheafification.toSheafify O hO (F.val ⊗ (G.val ⊗ H.val))).app U z) = _
    calc
      _ = (TensorSheafification.toSheafify O hO
          (F.val ⊗ ((TensorSheafification.sheafify O hO).obj (G.val ⊗ H.val)).val)).app U
          ((fRight.app U) z) :=
        toSheafify_app_map_obj (O := O) (hO := hO) (f := fRight) U z
      _ = (TensorSheafification.toSheafify O hO
          (F.val ⊗ ((TensorSheafification.sheafify O hO).obj (G.val ⊗ H.val)).val)).app U x' := by
        rfl
  change (eRight.hom.val.app U)
      (((TensorSheafification.sheafify O hO).map (α_ F.val G.val H.val).hom).val.app U
        ((eLeft.inv.val.app U)
          ((TensorSheafification.toSheafify O hO
            (((TensorSheafification.sheafify O hO).obj (F.val ⊗ G.val)).val ⊗ H.val)).app U y))) =
    (TensorSheafification.toSheafify O hO
      (F.val ⊗ ((TensorSheafification.sheafify O hO).obj (G.val ⊗ H.val)).val)).app U x'
  rw [hLeftInv, hAlpha, ← hRightMap]

/-- The tensor product of two isomorphisms of sheaves of modules sends the section determined
by a pair of sections to the section determined by their images. -/
theorem tensorSections_tensorProductIsoAt (U : Cᵒᵖ)
    (F F' G G' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    (e : F ≅ F') (f : G ≅ G')
    (s : F.val.obj U) (t : G.val.obj U) :
    (((Invertible.tensorProductIso O hO e f).hom.val.app U)
      (tensorSectionsAt O hO U F G s t)) =
      tensorSectionsAt O hO U F' G' (e.hom.val.app U s)
        (f.hom.val.app U t) :=
  tensorSections_tensorMapAt O hO U F F' G G' e.hom f.hom s t

end

section

omit [HasTerminal C]

end

end Stacks.SheafOfModules

end
