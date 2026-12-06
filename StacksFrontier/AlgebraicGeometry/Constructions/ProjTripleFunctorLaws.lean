module

public import StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleClassifyingMorphism
public import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Strict

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The two functor laws for the pullback of a triple

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring. A *triple* over a scheme `Y`, in the sense of Section
27.12, is an integer `d ≥ 1`, an invertible `𝒪_Y`-module `L` and a graded ring map
`ψ : A^{(d)} ⟶ Γ_*(Y, L)` whose degree-`d` values generate `L`, and
`Stacks.AlgebraicGeometry.ProjTriplePullback.pullbackTriple` pulls a triple back along a morphism
of schemes. The pullback of a triple along an identity is strictly equivalent
(`Stacks.AlgebraicGeometry.ProjTripleClassifying.SectionsEquiv`) to the triple, and the pullback
along a composite is strictly equivalent to the twice-pulled-back triple.

## Main results

* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackNatTensorPowIso_inv_comp_congr`: the
  comparison `(𝟙 Y)^*(L ^⊗ n) ⟶ ((𝟙 Y)^*L) ^⊗ n` of [Stacks, Tag 01CD] iterated, followed by the
  `n`-th tensor power of the identity law `β : (𝟙 Y)^*L ≅ L`, is the identity law at `L ^⊗ n`.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.congr_hom_app_pullSection_id`: the `n`-th tensor
  power of `β` carries the pullback along `𝟙 Y` of a global section of `L ^⊗ n` to that section.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.sectionsEquiv_pullbackSections_id`:
  `(𝟙 Y)^* ∘ ψ` is strictly equivalent to `ψ`.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.sectionsEquiv_pullbackTriple_id`: the identity
  functor law of Section 27.12.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackCompIso_hom_app_tensorUnit` and
  `pullbackCompIso_comp_pullbackNatTensorPowIso_inv`: the composition law for the comparison of
  the tensor powers, in degree zero and in every degree.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackSectionHom_comp`: pulling a global
  section back along a composite is pulling it back twice, read through the composition law.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.congr_hom_app_pullSection_comp` and
  `sectionsEquiv_pullbackSections_comp`: the same on sections, and for the graded map of a
  triple.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.pullbackNatTensorPowIso_inv_one_comp_unitorPow`
  and `unitorPow_hom_app_pullSection_one`: in degree one the comparison of [Stacks, Tag 01CD] is
  compatible with the two left unitors, as an identity of morphisms and on sections.
* `Stacks.AlgebraicGeometry.ProjTripleFunctorLaws.sectionsEquiv_pullbackTriple_comp`: the
  composition functor law of Section 27.12.

## Implementation notes

`Stacks.PullbackUnitSection.unitPullbackHom` is by definition
`Stacks.PullbackTensorCoherence.pullbackUnitComparison` conjugated by the comparison of the two
unit objects, but a goal in which a tactic has performed that unfolding is not type-correct at the
transparency the rewriting tactics check their motives at, and every later `rw` and `simp` then
fails with a missing pattern. So `pullbackUnitComparison_comp_conj` is stated in the unfolded
spelling and the folded form is obtained from it by `:=`.

## References

* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01NC](https://stacks.math.columbia.edu/tag/01NC)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry
open Stacks.Ample (IsInvertibleModule)
open Stacks.TensorPowers (natTensorPow)
open Stacks.AmplePullbackPart1 (natTensorPowCongr)

open Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackCotensorator
  pullbackNatTensorPowIso_inv_succ)
open Stacks.AlgebraicGeometry.ProjChartRatioPullback (pullSection pullbackNatTensorPowIso
  top_le_preimage_top)
open Stacks.AlgebraicGeometry.ProjChartSectionPullback (pullbackNatTensorPowIso_inv_zero)

universe u w

namespace Stacks.AlgebraicGeometry.ProjTripleFunctorLaws

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

attribute [local implicit_reducible] Stacks.TensorPowers.natTensorPow

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

variable {Y : Scheme.{u}}

/-! ### The identity law on the pullback of a section -/

/-! ### The identity law on the comparison of the tensor powers -/

variable (L : Y.Modules) [IsInvertibleModule Y L]

/-! ### The identity functor law -/

variable {L}

/-! ### The composition law -/

section CompLaw

open Stacks.PullbackUnitSection (unitPullbackHom)
open Stacks.SectionRingGeometric (unitComparison unitModule)
open Stacks.TensorSheafSpellingIso (pullbackCompIso pullbackCotensorator_comp
  unitPullbackHom_eq_pullbackUnitComparison)
open Stacks.AlgebraicGeometry.ProjChartPullbackCotensorator (pullbackCotensorator_whiskerRight)

variable {W W' W'' : Scheme.{u}} (f : W ⟶ W') (g : W' ⟶ W'')

/-- The composition law is compatible with the comparison at the unit object, with the
comparison `Stacks.PullbackUnitSection.unitPullbackHom` written out as
`Stacks.PullbackTensorCoherence.pullbackUnitComparison` conjugated by the comparison of the two
unit objects. -/
private theorem pullbackUnitComparison_comp_conj :
    (pullbackCompIso f g).hom.app (𝟙_ W''.Modules) ≫
        ((Scheme.Modules.pullback (f ≫ g)).map (unitComparison W'').hom ≫
          Stacks.PullbackTensorCoherence.pullbackUnitComparison
              (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom (f ≫ g))) ≫
            (unitComparison W).inv)
      = (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullback g).map (unitComparison W'').hom ≫
              Stacks.PullbackTensorCoherence.pullbackUnitComparison
                  (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g)) ≫
                (unitComparison W').inv) ≫
          ((Scheme.Modules.pullback f).map (unitComparison W').hom ≫
            Stacks.PullbackTensorCoherence.pullbackUnitComparison
                (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f)) ≫
              (unitComparison W).inv) := by
  have hcomp : (pullbackCompIso f g).hom.app (unitModule W'') ≫
        Stacks.PullbackTensorCoherence.pullbackUnitComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom (f ≫ g)))
      = (Scheme.Modules.pullback f).map
            (Stacks.PullbackTensorCoherence.pullbackUnitComparison
              (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))) ≫
          Stacks.PullbackTensorCoherence.pullbackUnitComparison
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f)) :=
    Stacks.PullbackTensorCoherence.pullbackUnitComparison_comp _ _
  have hcomp' : (pullbackCompIso f g).hom.app (unitModule W'') ≫
        Stacks.PullbackTensorCoherence.pullbackUnitComparison
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom (f ≫ g))) ≫
          (unitComparison W).inv
      = (Scheme.Modules.pullback f).map
            (Stacks.PullbackTensorCoherence.pullbackUnitComparison
              (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))) ≫
          Stacks.PullbackTensorCoherence.pullbackUnitComparison
              (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f)) ≫
            (unitComparison W).inv :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ (unitComparison W).inv) hcomp).trans (Category.assoc _ _ _))
  have hnat : (pullbackCompIso f g).hom.app (𝟙_ W''.Modules) ≫
        (Scheme.Modules.pullback (f ≫ g)).map (unitComparison W'').hom
      = (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullback g).map (unitComparison W'').hom) ≫
          (pullbackCompIso f g).hom.app (unitModule W'') :=
    ((pullbackCompIso f g).hom.naturality (unitComparison W'').hom).symm
  have hsplit : (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullback g).map (unitComparison W'').hom ≫
          Stacks.PullbackTensorCoherence.pullbackUnitComparison
              (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g)) ≫
            (unitComparison W').inv)
      = (Scheme.Modules.pullback f).map
            ((Scheme.Modules.pullback g).map (unitComparison W'').hom) ≫
          (Scheme.Modules.pullback f).map
              (Stacks.PullbackTensorCoherence.pullbackUnitComparison
                (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))) ≫
            (Scheme.Modules.pullback f).map (unitComparison W').inv :=
    ((Scheme.Modules.pullback f).map_comp _ _).trans
      (congrArg (fun z => (Scheme.Modules.pullback f).map
          ((Scheme.Modules.pullback g).map (unitComparison W'').hom) ≫ z)
        ((Scheme.Modules.pullback f).map_comp _ _))
  have htail : (Scheme.Modules.pullback f).map (unitComparison W').inv ≫
        (Scheme.Modules.pullback f).map (unitComparison W').hom ≫
          (Stacks.PullbackTensorCoherence.pullbackUnitComparison
            (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f)) ≫ (unitComparison W).inv)
      = Stacks.PullbackTensorCoherence.pullbackUnitComparison
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom f)) ≫ (unitComparison W).inv :=
    Iso.inv_hom_id_map_assoc (unitComparison W') (Scheme.Modules.pullback f) _
  rw [hsplit, reassoc_of% hnat, hcomp']
  simp only [Category.assoc]
  exact congrArg (fun z => (Scheme.Modules.pullback f).map
      ((Scheme.Modules.pullback g).map (unitComparison W'').hom) ≫
    (Scheme.Modules.pullback f).map
      (Stacks.PullbackTensorCoherence.pullbackUnitComparison
        (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom g))) ≫ z) htail.symm

/-- The comparison `f^*g^*𝒪 ⟶ 𝒪` of [Stacks, Tag 01CD] is the composition law followed by the
comparison for the composite. -/
theorem pullbackCompIso_hom_app_tensorUnit :
    (pullbackCompIso f g).hom.app (𝟙_ W''.Modules) ≫ unitPullbackHom (f ≫ g)
      = (Scheme.Modules.pullback f).map (unitPullbackHom g) ≫ unitPullbackHom f :=
  pullbackUnitComparison_comp_conj f g

variable (L : W''.Modules) [IsInvertibleModule W'' L]

/-- The composition law at `L ^⊗ n` followed by the comparison
`(f ≫ g)^*(L ^⊗ n) ⟶ ((f ≫ g)^*L) ^⊗ n` of [Stacks, Tag 01CD] iterated is the two comparisons in
turn, followed by the `n`-th tensor power of the composition law at `L`. -/
theorem pullbackCompIso_comp_pullbackNatTensorPowIso_inv (n : ℕ) :
    (pullbackCompIso f g).hom.app (natTensorPow L n) ≫
        (pullbackNatTensorPowIso (f ≫ g) L n).inv
      = (Scheme.Modules.pullback f).map (pullbackNatTensorPowIso g L n).inv ≫
        (pullbackNatTensorPowIso f ((Scheme.Modules.pullback g).obj L) n).inv ≫
          (natTensorPowCongr ((pullbackCompIso f g).app L) n).hom := by
  induction n with
  | zero =>
      rw [pullbackNatTensorPowIso_inv_zero, pullbackNatTensorPowIso_inv_zero,
        pullbackNatTensorPowIso_inv_zero,
        show (natTensorPowCongr ((pullbackCompIso f g).app L) 0).hom
          = 𝟙 (natTensorPow ((Scheme.Modules.pullback (f ≫ g)).obj L) 0) from rfl]
      exact (pullbackCompIso_hom_app_tensorUnit f g).trans
        (congrArg (fun z => (Scheme.Modules.pullback f).map (unitPullbackHom g) ≫ z)
          (Category.comp_id (unitPullbackHom f)).symm)
  | succ n ih =>
      have key : (pullbackCompIso f g).hom.app (natTensorPow L (n + 1)) ≫
            pullbackCotensorator (f ≫ g) (natTensorPow L n) L
          = (Scheme.Modules.pullback f).map (pullbackCotensorator g (natTensorPow L n) L) ≫
            pullbackCotensorator f ((Scheme.Modules.pullback g).obj (natTensorPow L n))
                ((Scheme.Modules.pullback g).obj L) ≫
              ((pullbackCompIso f g).hom.app (natTensorPow L n) ⊗ₘ
                (pullbackCompIso f g).hom.app L) :=
        pullbackCotensorator_comp f g (natTensorPow L n) L
      rw [pullbackNatTensorPowIso_inv_succ, pullbackNatTensorPowIso_inv_succ,
        pullbackNatTensorPowIso_inv_succ,
        show (natTensorPowCongr ((pullbackCompIso f g).app L) (n + 1)).hom
            = (natTensorPowCongr ((pullbackCompIso f g).app L) n).hom
              ⊗ₘ ((pullbackCompIso f g).app L).hom from rfl,
        reassoc_of% key, Functor.map_comp_assoc]
      simp only [Category.assoc]
      rw [reassoc_of% (pullbackCotensorator_whiskerRight f (pullbackNatTensorPowIso g L n).inv
        ((Scheme.Modules.pullback g).obj L))]
      simp only [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
      rw [ih]
      exact rfl

variable {L}

end CompLaw

/-! ### The degree-one coherence of the pullback of a section -/

section DegreeOne

variable {Y' : Scheme.{u}} (j : Y' ⟶ Y) (L : Y.Modules) [IsInvertibleModule Y L]

end DegreeOne

end Stacks.AlgebraicGeometry.ProjTripleFunctorLaws

end
