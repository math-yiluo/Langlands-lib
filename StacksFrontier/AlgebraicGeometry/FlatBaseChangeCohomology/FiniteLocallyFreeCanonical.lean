module

public import StacksFrontier.AlgebraicGeometry.SectionsIso.QuasicoherentArbitraryOpen
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyComparison.Basic
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.CechComparison
public import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.TorsionInFirstCohomology
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Finite locally free base change of cohomology

Let

```
Y --p--> X
|        |
k        iX
v        v
T --q--> S
```

be a cartesian square of schemes with `S = Spec A` and `T = Spec B` affine and `q` finite locally
free, and let `F` be a quasi-coherent `𝒪_X`-module. This file proves [Stacks, Tag 0CKW]: for every
`n` the canonical map

  `B ⊗_A Hⁿ(X, F) ⟶ Hⁿ(Y, p^* F)`,  `b ⊗ x ↦ b • p^* x`,

is an isomorphism of `B`-modules, with no hypothesis on `X`.

## The argument

The morphism `p` is affine, so `Hⁿ(Y, p^* F) = Hⁿ(X, p_* p^* F)` ([Stacks, Tag 089W]); this
identification is natural in the module, and the pullback map is the unit `F ⟶ p_* p^* F` on
cohomology followed by it. Over every open `U` of `X` the sections of `p_* p^* F` are
`B ⊗_A Γ(U, F)` (`Stacks.Tag0CKW.bijective_sectionsBaseChangeMap_of_isFiniteLocallyFree`). The
module `B` is finite projective over `A`, so it has a finite dual basis `(eⱼ, fⱼ)`, and two kinds
of morphisms of `𝒪_X`-modules can be written down:

* for `b ∈ B` the twisted unit `u_b : F ⟶ p_* p^* F`, `x ↦ b • p^* x`;
* for an `A`-linear `f : B ⟶ A` the trace `tr_f : p_* p^* F ⟶ F`, `b ⊗ x ↦ f(b) x`.

They satisfy `u_b ≫ tr_f = f(b) • 𝟙` and `∑ⱼ tr_{fⱼ} ≫ u_{eⱼ} = 𝟙`. Applying the additive,
`Γ(X, 𝒪_X)`-linear functor `Hⁿ(X, -)` and using that multiplication by a function on `Y` acts on
`Hⁿ(Y, -)` as the cohomology of that multiplication, `y ↦ ∑ⱼ eⱼ ⊗ tr_{fⱼ}(y)` is a two-sided
inverse of the base change map.

## Main definitions

* `Stacks.Tag0CKW.cohomologyPullback`: the pullback map `Hⁿ(X, F) ⟶ Hⁿ(Y, p^* F)`.
* `Stacks.Tag0CKW.cohomologyBaseChangeMap`: its `B`-linear extension
  `B ⊗_A Hⁿ(X, F) ⟶ Hⁿ(Y, p^* F)`.
* `Stacks.Tag0CKW.twistedUnit` and `Stacks.Tag0CKW.trace`: the two morphisms above.

## Main results

* `Stacks.Tag0CKW.isIso_cohomologyBaseChangeMap`: **[Stacks, Tag 0CKW]**, over affine bases `S`
  and `T` with `T ⟶ S` finite locally free.
* `Stacks.Tag0CKW.isIso_cohomologyBaseChangeMap_of_isFiniteLocallyFree_module`: the same for
  `Spec B ⟶ Spec A` with `B` a finite locally free `A`-module.
* `Stacks.Tag0CKW.cohomologyIsoPushforward_hom_naturality`: [Stacks, Tag 089W] is natural in
  the module.

## References

* [Stacks Project, Tag 0CKW](https://stacks.math.columbia.edu/tag/0CKW)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 059K](https://stacks.math.columbia.edu/tag/059K)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.SectionsBaseChange
open scoped TensorProduct ChangeOfRings

universe u

namespace Stacks.Tag0CKW

/-! ### A finite dual basis of a flat, finitely presented module -/

/-! ### Sections-level constructions of morphisms of modules -/

section HomOfSections

variable {X : Scheme.{u}} {M N : X.Modules}

/-- A morphism of `𝒪_X`-modules from a family of `Γ(X, U)`-linear maps on sections compatible
with restriction. -/
def homOfSections (σ : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U))
    (hσ : ∀ {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)),
      σ V (M.presheaf.map i.op x) = N.presheaf.map i.op (σ U x)) : M ⟶ N :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (σ U.unop).toAddMonoidHom
      naturality := fun U V i => by
        ext x
        exact hσ i.unop x }
    (fun U r m => (σ U.unop).map_smul r m)⟩

/-- The sections of `homOfSections σ hσ` over `U` are given by `σ U`. -/
@[simp]
theorem homOfSections_app (σ : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U))
    (hσ : ∀ {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)),
      σ V (M.presheaf.map i.op x) = N.presheaf.map i.op (σ U x)) (U : X.Opens)
    (x : Γ(M, U)) : (homOfSections σ hσ).app U x = σ U x := rfl

end HomOfSections

/-! ### The unit, twisted by a function on the base -/

section Twist

variable {S T X Y : Scheme.{u}} {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}

/-- Restricting `f.appLE ⊤ ⊤` to `U` gives `f.appLE ⊤ U`. -/
private theorem appLE_top_apply_eq_map {X Y : Scheme.{u}} (f : X ⟶ Y) (U : X.Opens)
    (b : Γ(Y, ⊤)) : (f.appLE ⊤ U (le_preimage_top f U)).hom b =
      X.presheaf.map (isTerminalTop.from U).op ((f.appLE ⊤ ⊤ (le_preimage_top f ⊤)).hom b) :=
  congrArg (fun m : Γ(Y, ⊤) ⟶ Γ(X, U) => m.hom b)
    (Scheme.Hom.appLE_map f (le_preimage_top f ⊤) (isTerminalTop.from U).op).symm

/-- The unit `F ⟶ p_* p^* F` followed by multiplication by the pullback along `k` of a function
`b` on `T`. -/
def twistedUnit (k : Y ⟶ T) (p : Y ⟶ X) (F : X.Modules) (b : Γ(T, ⊤)) :
    F ⟶ (Scheme.Modules.pushforward p).obj ((Scheme.Modules.pullback p).obj F) :=
  (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F ≫
    (Scheme.Modules.pushforward p).map
      ((Scheme.smulEnd Y ((k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom b)).asHom.app _)

/-- On sections over `U`, the twisted unit sends `x` to `b • p^* x`. -/
theorem twistedUnit_app (k : Y ⟶ T) (p : Y ⟶ X) (F : X.Modules) (b : Γ(T, ⊤)) (U : X.Opens)
    (x : Γ(F, U)) :
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    (twistedUnit k p F b).app U x = b • pullbackUnitSections p F U x := by
  let := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  change Y.presheaf.map (isTerminalTop.from (p ⁻¹ᵁ U)).op
      ((k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom b) • pullbackUnitSections p F U x =
    (k.appLE ⊤ (p ⁻¹ᵁ U) (le_preimage_top k _)).hom b • pullbackUnitSections p F U x
  rw [← appLE_top_apply_eq_map]

end Twist

/-! ### The trace of a functional on the base, as a map `p_* p^* F ⟶ F` -/

section Trace

variable {S T X Y : Scheme.{u}} {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}
  (H : IsPullback p k iX q) [IsAffine S] [IsAffine T] [Stacks.Morphisms.IsFiniteLocallyFree q]
  (F : X.Modules) [F.IsQuasicoherent]

/-- The canonical comparison `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} Γ(F, U) ≅ Γ(p^* F, p⁻¹U)`, over an arbitrary
open of `X`. -/
def sectionsBaseChangeEquiv (U : X.Opens) :
    letI := baseAlgebra q
    letI := baseModule iX F U
    letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
    Γ(T, ⊤) ⊗[Γ(S, ⊤)] Γ(F, U) ≃ₗ[Γ(T, ⊤)] Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ U) :=
  letI := baseAlgebra q
  letI := baseModule iX F U
  letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ U)
  LinearEquiv.ofBijective (sectionsBaseChangeMap H F U)
    (bijective_sectionsBaseChangeMap_of_isFiniteLocallyFree H F U)

/-- Multiplication by a function on `U`, as a `Γ(S, ⊤)`-linear endomorphism of `Γ(F, U)`. -/
def sectionsSmul (U : X.Opens) (r : Γ(X, U)) :
    letI := baseModule iX F U
    Γ(F, U) →ₗ[Γ(S, ⊤)] Γ(F, U) :=
  letI := baseModule iX F U
  { toFun := fun x => r • x
    map_add' := smul_add r
    map_smul' := fun a x => by
      change r • ((iX.appLE ⊤ U (le_preimage_top iX U)).hom a • x) =
        (iX.appLE ⊤ U (le_preimage_top iX U)).hom a • (r • x)
      rw [← mul_smul, ← mul_smul, mul_comm] }

/-- A section of `p_* G` over `U` is a section of `G` over `p⁻¹U`. -/
abbrev pushforwardSection {G : Y.Modules} {U : X.Opens}
    (y : Γ((Scheme.Modules.pushforward p).obj G, U)) : Γ(G, p ⁻¹ᵁ U) := y

end Trace

/-! ### Naturality of the collapse of a composite at acyclic objects -/

section CollapseNaturality

open Stacks.Cohomology.AffineComparison

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

omit [EnoughInjectives B] in
/-- The forward map of `rightDerivedFunctorPlusObjSingleIso F X hX`, written out as a
composite. -/
theorem rightDerivedFunctorPlusObjSingleIso_hom (X : A) (hX : F.stacksRightAcyclic X)
    [IsIso (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X))] :
    (rightDerivedFunctorPlusObjSingleIso F X hX).hom =
      F.rightDerivedFunctorPlus.map ((Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.app X) ≫
        inv (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) ≫
        F.mapSingleFunctorCompQhIso.hom.app X := rfl

omit [EnoughInjectives B] in
/-- At an `F`-acyclic object `X`, the unit of `RF` is invertible at `X[0]`. -/
private theorem isIso_rightDerivedFunctorPlusUnith_app_single (X : A) (hX : F.stacksRightAcyclic X) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) := by
  have hX' : IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)).app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) := hX
  have hd := (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith).1 inferInstance
  rw [← Functor.rightDerived_fac_app _
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith]
  infer_instance

omit [EnoughInjectives B] in
/-- The isomorphism `rightDerivedFunctorPlusObjSingleIso` is natural in the `F`-acyclic
object. -/
theorem rightDerivedFunctorPlusObjSingleIso_hom_naturality {X X' : A} (φ : X ⟶ X')
    (hX : F.stacksRightAcyclic X) (hX' : F.stacksRightAcyclic X') :
    F.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.singleFunctor A 0).map φ) ≫
        (rightDerivedFunctorPlusObjSingleIso F X' hX').hom =
      (rightDerivedFunctorPlusObjSingleIso F X hX).hom ≫
        (DerivedCategory.Plus.singleFunctor B 0).map (F.map φ) := by
  have := isIso_rightDerivedFunctorPlusUnith_app_single F X hX
  have := isIso_rightDerivedFunctorPlusUnith_app_single F X' hX'
  have hα := (Functor.singleFunctorPlusIsoCompQh (A := A) 0).hom.naturality φ
  have hu := F.rightDerivedFunctorPlusUnith.naturality
    ((HomotopyCategory.Plus.singleFunctor A 0).map φ)
  have hβ := (F.mapSingleFunctorCompQhIso).hom.naturality φ
  have hu' : F.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.singleFunctor A 0).map φ)) ≫
      inv (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X')) =
      inv (F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) ≫
        DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map
          ((HomotopyCategory.Plus.singleFunctor A 0).map φ)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact hu.symm
  rw [rightDerivedFunctorPlusObjSingleIso_hom F X hX,
    rightDerivedFunctorPlusObjSingleIso_hom F X' hX',
    ← Functor.map_comp_assoc, hα, Functor.map_comp_assoc]
  simp only [Functor.comp_map, Category.assoc] at hβ ⊢
  rw [reassoc_of% hu', hβ]

/-- The isomorphism `rightDerivedPlusCollapseIso`, `R⁺(F ⋙ G) X ≅ R⁺G (F X)` for an `F`-acyclic
`X`, is natural in `X`. -/
theorem rightDerivedPlusCollapseIso_hom_naturality
    (hFG : ∀ I : A, Injective I → G.stacksRightAcyclic (F.obj I)) {X X' : A} (φ : X ⟶ X')
    (hX : F.stacksRightAcyclic X) (hX' : F.stacksRightAcyclic X') (n : ℤ) :
    ((F ⋙ G).rightDerivedPlus n).map φ ≫ (rightDerivedPlusCollapseIso F G hFG X' hX' n).hom =
      (rightDerivedPlusCollapseIso F G hFG X hX n).hom ≫ (G.rightDerivedPlus n).map (F.map φ) := by
  simp only [Functor.rightDerivedPlus, Functor.comp_map, rightDerivedPlusCollapseIso,
    Functor.mapIso_hom, Iso.trans_hom, Iso.app_hom, ← Functor.map_comp]
  congr 1
  have hc := (Stacks.Cohomology.DerivedPushforwardSections.compIso F G hFG).hom.naturality
    ((DerivedCategory.Plus.singleFunctor A 0).map φ)
  simp only [Functor.comp_map] at hc
  rw [reassoc_of% hc, ← Functor.map_comp,
    rightDerivedFunctorPlusObjSingleIso_hom_naturality F φ hX hX', Functor.map_comp,
    Category.assoc]

/-- The isomorphism `rightDerivedCollapseIso`, `Rⁿ(F ⋙ G) X ≅ RⁿG (F X)` for an `F`-acyclic `X`,
is natural in `X`. -/
theorem rightDerivedCollapseIso_hom_naturality
    (hFG : ∀ I : A, Injective I → G.stacksRightAcyclic (F.obj I)) {X X' : A} (φ : X ⟶ X')
    (hX : F.stacksRightAcyclic X) (hX' : F.stacksRightAcyclic X') (n : ℕ) :
    ((F ⋙ G).rightDerived n).map φ ≫ (rightDerivedCollapseIso F G hFG X' hX' n).hom =
      (rightDerivedCollapseIso F G hFG X hX n).hom ≫ (G.rightDerived n).map (F.map φ) := by
  simp only [rightDerivedCollapseIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  rw [NatTrans.naturality_assoc,
    reassoc_of% (rightDerivedPlusCollapseIso_hom_naturality F G hFG φ hX hX' (n : ℤ)),
    NatTrans.naturality]

end CollapseNaturality

/-! ### Naturality of the comparison of cohomology along an affine morphism -/

section AffineNaturality

open Stacks.Cohomology.AffineComparison Stacks.Cohomology.AffineBase

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The identification `Hⁿ(X, F) ≅ Hⁿ(S, f_* F)` along an affine morphism `f : X ⟶ S`
([Stacks, Tag 089W]) is natural in the quasi-coherent module `F`. -/
theorem cohomologyIsoPushforward_hom_naturality {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f]
    {F F' : X.Modules} [F.IsQuasicoherent] [F'.IsQuasicoherent] (φ : F ⟶ F') (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).map (((moduleGlobalSections X).rightDerived n).map φ) ≫
        (cohomologyIsoPushforward f F' n).hom =
      (cohomologyIsoPushforward f F n).hom ≫
        ((moduleGlobalSections S).rightDerived n).map ((Scheme.Modules.pushforward f).map φ) := by
  simp only [cohomologyIsoPushforward, restrictScalarsRightDerivedIso, Iso.trans_hom,
    Iso.app_hom, Category.assoc]
  rw [← Functor.comp_map, NatTrans.naturality_assoc,
    rightDerivedCollapseIso_hom_naturality]

end AffineNaturality

/-! ### The canonical base change map on cohomology -/

section BaseChange

open Stacks.Cohomology.AffineComparison Stacks.Cohomology.AffineBase

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {S T X Y : Scheme.{u}} {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}
  (H : IsPullback p k iX q) [IsAffine S] [IsAffine T]

include H in
/-- The base change `p` of `iX : X ⟶ S` along a morphism `q` of affine schemes is affine. -/
theorem isAffineHom_of_isPullback : IsAffineHom p :=
  MorphismProperty.of_isPullback H.flip inferInstance

include H in
omit [IsAffine S] [IsAffine T] in
/-- The two ways round the square of global sections agree. -/
theorem appTop_appLE_comm (a : Γ(S, ⊤)) :
    p.appTop.hom ((iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤)).hom a) =
      (k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom ((q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom a) := by
  have e1 : iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤) ≫ p.appLE ⊤ ⊤ (le_preimage_top p ⊤) =
      (p ≫ iX).appLE ⊤ ⊤ (le_preimage_top (p ≫ iX) ⊤) :=
    Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
  rw [← sectionsSquare_comm H ⊤ a, ← e1, CommRingCat.hom_comp, RingHom.comp_apply,
    appLE_top_eq_appTop, appLE_top_eq_appTop]

/-- **The pullback map on cohomology** `Hⁿ(X, F) ⟶ Hⁿ(Y, p^* F)`: the unit `F ⟶ p_* p^* F`
on cohomology, followed by the identification `Hⁿ(X, p_* G) = Hⁿ(Y, G)` along the affine
morphism `p` ([Stacks, Tag 089W]). -/
def cohomologyPullback (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    ((moduleGlobalSections X).rightDerived n).obj F ⟶
      (ModuleCat.restrictScalars p.appTop.hom).obj
        (((moduleGlobalSections Y).rightDerived n).obj ((Scheme.Modules.pullback p).obj F)) :=
  haveI := isAffineHom_of_isPullback H
  ((moduleGlobalSections X).rightDerived n).map
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F) ≫
    (cohomologyIsoPushforward p ((Scheme.Modules.pullback p).obj F) n).inv

/-- The pullback map on cohomology, evaluated at a class. -/
theorem cohomologyPullback_apply (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
    (x : ((moduleGlobalSections X).rightDerived n).obj F) :
    haveI := isAffineHom_of_isPullback H
    (cohomologyPullback H F n).hom x =
      (cohomologyIsoPushforward p ((Scheme.Modules.pullback p).obj F) n).inv.hom
        ((((moduleGlobalSections X).rightDerived n).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F)).hom x) := rfl

/-- Multiplication by a function on `Y` on `Hⁿ(Y, G)` is, through [Stacks, Tag 089W], the
cohomology of the direct image of that multiplication. -/
theorem smul_cohomologyIsoPushforward_inv [IsAffineHom p] (G : Y.Modules) [G.IsQuasicoherent]
    (n : ℕ) (r : Γ(Y, ⊤))
    (w : ((moduleGlobalSections X).rightDerived n).obj ((Scheme.Modules.pushforward p).obj G)) :
    (r • (cohomologyIsoPushforward p G n).inv.hom w :
        ((moduleGlobalSections Y).rightDerived n).obj G) =
      (cohomologyIsoPushforward p G n).inv.hom
        ((((moduleGlobalSections X).rightDerived n).map
          ((Scheme.Modules.pushforward p).map ((Scheme.smulEnd Y r).asHom.app G))).hom w) := by
  have hnat := cohomologyIsoPushforward_hom_naturality p (F := G) (F' := G)
    ((Scheme.smulEnd Y r).asHom.app G) n
  have hinv : (cohomologyIsoPushforward p G n).inv ≫
      (ModuleCat.restrictScalars p.appTop.hom).map
        (((moduleGlobalSections Y).rightDerived n).map ((Scheme.smulEnd Y r).asHom.app G)) =
      ((moduleGlobalSections X).rightDerived n).map
          ((Scheme.Modules.pushforward p).map ((Scheme.smulEnd Y r).asHom.app G)) ≫
        (cohomologyIsoPushforward p G n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  refine Eq.trans ?_ (congrArg (fun h => h.hom w) hinv)
  exact (Scheme.rightDerived_sectionsFunctor_map_smulEnd_apply Y r n G _).symm

/-- The pullback of a class, multiplied by a function `b` on `T`, is the cohomology of the
twisted unit applied to the class. -/
theorem smul_cohomologyPullback (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) (b : Γ(T, ⊤))
    (x : ((moduleGlobalSections X).rightDerived n).obj F) :
    haveI := isAffineHom_of_isPullback H
    ((k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom b • (cohomologyPullback H F n).hom x :
        ((moduleGlobalSections Y).rightDerived n).obj ((Scheme.Modules.pullback p).obj F)) =
      (cohomologyIsoPushforward p ((Scheme.Modules.pullback p).obj F) n).inv.hom
        ((((moduleGlobalSections X).rightDerived n).map (twistedUnit k p F b)).hom x) := by
  have := isAffineHom_of_isPullback H
  rw [cohomologyPullback_apply, smul_cohomologyIsoPushforward_inv, twistedUnit, Functor.map_comp,
    ModuleCat.hom_comp, LinearMap.comp_apply]

section Inverse

variable [Stacks.Morphisms.IsFiniteLocallyFree q] (F : X.Modules) [F.IsQuasicoherent] (n : ℕ)
  {m : ℕ} (e : Fin m → Γ(T, ⊤))
  (f : Fin m → (letI := baseAlgebra q; Γ(T, ⊤) →ₗ[Γ(S, ⊤)] Γ(S, ⊤)))

end Inverse

end BaseChange

end Stacks.Tag0CKW

end
