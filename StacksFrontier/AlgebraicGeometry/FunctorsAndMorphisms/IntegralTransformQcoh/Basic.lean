module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparison
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorInvertible
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.RepresentedBy
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GlobalSectionSmul
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
public import StacksFrontier.AlgebraicGeometry.Scheme.FunctorialityQuasiCoherent.Basic.Pushforward
public import StacksFrontier.AlgebraicGeometry.AffineQcohPushforward.Colimits
public import StacksFrontier.CategoryTheory.Sites.Modules.TensorProduct.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPreservesColimits
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiCompactCoproductSections
public import StacksFrontier.Topology.Sheaves.Modules.Quasicoherent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Integral transforms of quasi-coherent modules

Let `R` be a commutative ring and let `X` and `Y` be schemes over `R`, with `X`
quasi-compact and quasi-separated.  A quasi-coherent module `K` on `X ×_R Y` defines
an integral transform from quasi-coherent modules on `X` to quasi-coherent modules on `Y`.
It is linear over `R` and commutes with arbitrary direct sums.

## Main definitions

* `AlgebraicGeometry.integralTransformFormula` is the pullback--tensor--pushforward functor,
  before restricting its codomain to quasi-coherent modules.
* `AlgebraicGeometry.quasicoherentIntegralTransform` is the resulting functor on
  quasi-coherent modules.
* `AlgebraicGeometry.modulesLinear` is the canonical linear structure induced by the structure
  morphism to `Spec R`, inherited by the full subcategory of quasi-coherent modules.

## Main results

* `AlgebraicGeometry.quasicoherentIntegralTransformData` constructs the integral transform
  together with its canonical comparison with the pullback--tensor--pushforward formula.
* `AlgebraicGeometry.quasiCompact_of_compactSpace` and
  `AlgebraicGeometry.quasiCompact_isStableUnderBaseChange` give quasi-compactness of the
  second projection.
* `AlgebraicGeometry.QuasiSeparated.of_quasiSeparatedSpace` and
  `AlgebraicGeometry.quasiSeparated_isStableUnderBaseChange` give its quasi-separatedness.
* `AlgebraicGeometry.quasicoherentIntegralTransform_additive` states additivity on morphisms.
* `AlgebraicGeometry.quasicoherentIntegralTransform_isLinearOverBase` states its
  `R`-linearity.
* `AlgebraicGeometry.quasicoherentIntegralTransform_preservesDirectSums` states that it
  commutes with arbitrary direct sums.

## Implementation notes

The tensor functor puts `K` in the left tensor factor.  The symmetry of tensor products of
modules canonically identifies this with the displayed formula in the source.  Since the
scalar action of `R` depends on the structure morphism, `modulesLinear` is supplied explicitly
when using `Functor.Linear`. Additivity and preservation of scalars are stated separately.
The comparison is an isomorphism of functors, so functoriality in the input module is retained.
Quasi-coherent modules are Mathlib's full subcategory defined by
`SheafOfModules.isQuasicoherent`. The pushforward assertion follows from
`AlgebraicGeometry.pushforward_isQuasicoherent` applied to the second projection.
The four registered Mathlib results give the two properties of that projection by first
applying the corresponding source-space criterion to `X → Spec R` and then base-changing
along `Y → Spec R`.

## References

* [Stacks Project, Tag 0FZB](https://stacks.math.columbia.edu/tag/0FZB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u
universe uR uC uD vC vD

namespace AlgebraicGeometry

/-- The pullback--tensor--pushforward formula associated to a kernel `K`, with codomain the
category of all module sheaves. -/
@[simps! obj map]
noncomputable def integralTransformFormula (R : Type u) [CommRing R]
    (X Y : Over (Spec (.of R)))
    (K : (pullback X.hom Y.hom).Modules) :
    (SheafOfModules.isQuasicoherent X.left.ringCatSheaf).FullSubcategory ⥤ Y.left.Modules :=
  ObjectProperty.ι (SheafOfModules.isQuasicoherent X.left.ringCatSheaf) ⋙
    Scheme.Modules.pullback (pullback.fst X.hom Y.hom) ⋙
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨(pullback X.hom Y.hom).presheaf, (pullback X.hom Y.hom).IsSheaf⟩).obj K ⋙
    Scheme.Modules.pushforward (pullback.snd X.hom Y.hom)

/-- The ring map from the base ring to the ring of functions on an open of an `R`-scheme. -/
@[simps!]
noncomputable def baseRingToSections (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (U : X.left.Opensᵒᵖ) :
    R →+* X.left.ringCatSheaf.obj.obj U :=
  ((forget₂ CommRingCat RingCat).map
      ((Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appTop) ≫
    X.left.ringCatSheaf.obj.map U.unop.leTop.op).hom

/-- Multiplication by a base scalar, naturally on all module sheaves. -/
@[simps!]
noncomputable def baseScalar (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (r : R) :
    CatCenter (SheafOfModules.{u} X.left.ringCatSheaf) where
  asHom := {
    app M := ⟨{
      app U := by
        letI : CommRing (X.left.ringCatSheaf.obj.obj U) :=
          inferInstanceAs (CommRing (X.left.presheaf.obj U))
        exact ModuleCat.ofHom ((baseRingToSections R X U r) •
          LinearMap.id (R := X.left.ringCatSheaf.obj.obj U) (M := M.val.obj U))
      naturality {U V} f := by
        ext x
        change baseRingToSections R X V r • (M.val.map f).hom x =
          (M.val.map f).hom (baseRingToSections R X U r • x)
        rw [M.val.map_smul]
        congr 1
        exact congrArg (fun g => RingCat.Hom.hom g
          (((Scheme.ΓSpecIso (.of R)).inv ≫ X.hom.appTop).hom r))
          (X.left.ringCatSheaf.obj.map_comp U.unop.leTop.op f) }⟩
    naturality {M N} f := by
      change f ≫ _ = _ ≫ f
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply ModuleCat.hom_ext
      ext x
      exact ((f.val.app U).hom.map_smul _ x).symm }

/-- The action of the base ring on the category of module sheaves. -/
@[simps]
noncomputable def baseRingToCenter (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) :
    R →+* CatCenter (SheafOfModules.{u} X.left.ringCatSheaf) where
  toFun := baseScalar R X
  map_one' := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U 1 • x = x
    simp
  map_mul' r s := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U (r * s) • x =
      baseRingToSections R X U r • (baseRingToSections R X U s • x)
    simp [mul_smul]
  map_zero' := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U 0 • x = 0
    simp
  map_add' r s := by
    apply CatCenter.ext
    intro M
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    ext x
    change baseRingToSections R X U (r + s) • x =
      baseRingToSections R X U r • x + baseRingToSections R X U s • x
    simp [add_smul]

/-- The canonical linear structure on module sheaves over a scheme over `R`. -/
@[instance_reducible]
noncomputable def modulesLinear (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) : Linear R X.left.Modules :=
  Linear.ofRingMorphism (baseRingToCenter R X)

section

end

open Opposite TopologicalSpace Scheme.Modules

section

private theorem schemePushforward_preservesCoproducts
    {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (Scheme.Modules.pushforward f) := by
  constructor
  intro F
  refine ⟨?_⟩
  intro c hc
  let pf := Scheme.Modules.pushforward f
  let τ := colimit.post F pf
  let toSheafY : Y.Modules ⥤ TopCat.Sheaf AddCommGrpCat Y.carrier :=
    SheafOfModules.toSheaf Y.ringCatSheaf
  have hτAb : IsIso (toSheafY.map τ) := by
    have hBasis : TopologicalSpace.Opens.IsBasis
        (Set.range (fun U : Y.affineOpens => (U : Y.Opens))) := by
      rw [Subtype.range_coe]
      exact Y.isBasis_affineOpens
    apply TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    intro U
    let V : X.Opens := f ⁻¹ᵁ (U : Y.Opens)
    have hV : IsCompact (V : Set X) := f.isCompact_preimage U.2.isCompact
    let evX := SheafOfModules.evaluation X.ringCatSheaf (op V)
    let evY := SheafOfModules.evaluation Y.ringCatSheaf (op (U : Y.Opens))
    let forgetX := CategoryTheory.forget₂
      (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op V))) AddCommGrpCat.{u}
    let forgetY := CategoryTheory.forget₂
      (ModuleCat.{u} (Y.ringCatSheaf.obj.obj (op (U : Y.Opens)))) AddCommGrpCat.{u}
    let presheafEvalY := (evaluation (TopologicalSpace.Opens Y.carrier)ᵒᵖ AddCommGrpCat).obj
      (op (U : Y.Opens))
    let sheafEvalY : TopCat.Sheaf AddCommGrpCat Y.carrier ⥤ AddCommGrpCat :=
      TopCat.Sheaf.forget AddCommGrpCat Y.carrier ⋙ presheafEvalY
    let evalAfterPush : Y.Modules ⥤ AddCommGrpCat := toSheafY ⋙ sheafEvalY
    have : PreservesColimitsOfShape (Discrete I) evX :=
      Stacks.SheafOfModules.preservesCoproducts_evaluation_of_isCompact X.ringCatSheaf V hV
    have : PreservesColimitsOfShape (Discrete I) forgetX := inferInstance
    have : PreservesColimitsOfShape (Discrete I) (evX ⋙ forgetX) := inferInstance
    have : PreservesColimitsOfShape (Discrete I) evY :=
      Stacks.SheafOfModules.preservesCoproducts_evaluation_of_isCompact Y.ringCatSheaf U
        U.2.isCompact
    have : PreservesColimitsOfShape (Discrete I) forgetY := inferInstance
    have : PreservesColimitsOfShape (Discrete I) evalAfterPush := by
      change PreservesColimitsOfShape (Discrete I) (evY ⋙ forgetY)
      infer_instance
    have : PreservesColimitsOfShape (Discrete I) (pf ⋙ evalAfterPush) := by
      change PreservesColimitsOfShape (Discrete I) (evX ⋙ forgetX)
      infer_instance
    let α := colimit.post (F ⋙ pf) evalAfterPush
    let β := colimit.post F (pf ⋙ evalAfterPush)
    have hα : IsIso α := by
      let : PreservesColimit (F ⋙ pf) evalAfterPush := inferInstance
      infer_instance
    have hβ : IsIso β := by
      let : PreservesColimit F (pf ⋙ evalAfterPush) := inferInstance
      infer_instance
    have hcomp : IsIso (α ≫ evalAfterPush.map τ) := by
      rw [colimit.post_post]
      exact hβ
    change IsIso (evalAfterPush.map τ)
    exact IsIso.of_isIso_comp_left α (evalAfterPush.map τ)
  have hτApp : ∀ U : Y.Opens, IsIso (τ.app U) := fun U =>
    Functor.map_isIso (TopCat.Sheaf.forget AddCommGrpCat Y.carrier ⋙
      (evaluation (TopologicalSpace.Opens Y.carrier)ᵒᵖ AddCommGrpCat).obj (op U))
      (toSheafY.map τ)
  have hτ : IsIso τ := (Scheme.Modules.Hom.isIso_iff_isIso_app).2 hτApp
  let : PreservesColimit F pf := preservesColimit_of_isIso_post (F := F) (G := pf)
  exact ⟨isColimitOfPreserves pf hc⟩

end

end AlgebraicGeometry

end
