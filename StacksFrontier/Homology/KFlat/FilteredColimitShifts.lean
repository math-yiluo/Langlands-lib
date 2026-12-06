module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import StacksFrontier.Algebra.Homology.DerivedCategory.Coproducts
public import StacksFrontier.Homology.HomologyColimit
public import StacksFrontier.Homology.KFlat.Resolution
public import Mathlib.Tactic.CrossRefAttribute

set_option autoImplicit false
set_option maxSynthPendingDepth 3

@[expose] public section

/-!
# Split filtered resolutions and generation of the derived category by shifts of the ring

Let `R` be a ring. Every cochain complex of `R`-modules receives a quasi-isomorphism from a
complex carrying an exhaustive filtration whose successive inclusions split degreewise and
whose graded pieces are coproducts of shifts of the regular module. The filtration produces the
canonical mapping-telescope distinguished triangle in the derived category. Consequently a
property of objects of `D(R)` which is closed under coproducts, satisfies two-out-of-three for
distinguished triangles, and holds for every shift of `R`, holds for every object of `D(R)`:
the shifts of `R` generate `D(R)` under coproducts and distinguished triangles. This is the
remark of Stacks 09PB refining the K-flat resolution of Stacks 06Y4.

## Main definitions

* `CochainComplex.KFlat.SplitFilteredFreeResolution`: the filtered resolution of Stacks 09PB
  together with its canonical mapping-telescope triangle.

## Main results

* `CochainComplex.KFlat.property_of_coproducts_of_two_out_of_three_of_shifts`: every complex of
  `R`-modules admits a `SplitFilteredFreeResolution`, and every property of objects of `D(R)`
  closed under coproducts, satisfying two-out-of-three for distinguished triangles and holding
  on all shifts of `R`, holds on all of `D(R)`.

## Implementation notes

The stage `F (-1) = 0` is represented by the separate description of `F 0` as a coproduct of
shifts. Successive quotients are represented by short exact sequences of complexes. The
telescope maps are characterized on the coproduct injections; this records their canonical
naturality without choosing an implementation of coproducts. The regular module is transported
into the independent module universe using `Shrink`; the smallness hypothesis makes this a
linearly equivalent copy of `R`.

Proving that the telescope triangle is distinguished needs `DerivedCategory.Q` to preserve
coproducts of arbitrary shape; this is established here by transporting coproducts through the
homotopy category and the localization, which is the bulk of the private
`CoproductBridge` namespace.

## References

* [The Stacks Project, Tag 09PB](https://stacks.math.columbia.edu/tag/09PB)
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open ZeroObject

attribute [local instance] HasDerivedCategory.standard

open Stacks.HomologyColimit

namespace CochainComplex.StacksKFlat

universe u v w

namespace CoproductBridge

set_option backward.isDefEq.respectTransparency false

universe t

/-- `A` has exact coproducts indexed by the types of a universe: all such coproducts exist, and
each coproduct functor `colim : (Discrete J ⥤ A) ⥤ A` is exact.

This is Grothendieck's axiom AB4 for the index universe `t₁`, packaged as data rather than as a
typeclass so that it can be supplied at a universe chosen by the caller. A Grothendieck abelian
category satisfies it in its own Grothendieck universe: `HasCoproducts` and
`AB4OfSize.ofShape` are then both instances. -/
structure HasExactCoproducts.{t₁, u₁, v₁}
    (A : Type u₁) [Category.{v₁} A] [Abelian A] : Prop where

  /-- Coproducts indexed by the types of the universe `t₁` exist in `A`. -/
  hasCoproducts : HasCoproducts.{t₁} A

  /-- Each coproduct functor is exact: it preserves finite limits as well as the finite colimits
  it preserves formally, being a left adjoint. -/
  exact_colim : ∀ (J : Type t₁) ,
    haveI : HasCoproductsOfShape J A := hasCoproducts J
    PreservesFiniteLimits (colim (J := Discrete J) (C := A)) ∧
    PreservesFiniteColimits (colim (J := Discrete J) (C := A))

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

omit [HasDerivedCategory A] in
open _root_.HomotopyCategoryCoproduct in
private theorem homotopyCategory_termwiseDirectSum_isColimit
    (J : Type t) (K : J → CochainComplex A ℤ)
    [HasCoproductsOfShape J A] [HasCoproduct K] :
    Nonempty (IsColimit ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapCocone
      (Cofan.mk (∐ K) (Sigma.ι K)))) :=
  ⟨(isColimitMapCoconeCofanMkEquiv (HomotopyCategory.quotient A (ComplexShape.up ℤ)) K
    (Sigma.ι K)).symm (cleanColimit A K)⟩

omit [HasDerivedCategory A] in
private theorem homotopyCategory_hasCoproductsOfShape
    (J : Type t) [HasCoproductsOfShape J A] :
    HasCoproductsOfShape J (HomotopyCategory A (ComplexShape.up ℤ)) := by
  constructor
  intro F
  have hco : HasCoproduct (fun j => F.obj ⟨j⟩) :=
    ⟨⟨_, _root_.HomotopyCategoryCoproduct.cleanColimit A (fun j => (F.obj ⟨j⟩).as)⟩⟩
  exact hasColimit_of_iso (F := Discrete.functor (fun j => F.obj ⟨j⟩))
    (Discrete.natIso (fun ⟨j⟩ => Iso.refl _))

namespace L3Aux

private noncomputable def homπ (J : Type t) :
    (ShortComplex.functorEquivalence (Discrete J) A).inverse ⋙ ShortComplex.homologyFunctor
        (Discrete J ⥤ A)
      ≅ (Functor.whiskeringRight (Discrete J) (ShortComplex A) A).obj (ShortComplex.homologyFunctor
          A) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun j => (ShortComplex.homologyFunctorIso ((evaluation (Discrete J) A).obj j)).symm.app
        ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K))
      (by rintro ⟨i⟩ ⟨j⟩ f
          obtain rfl : i = j := Discrete.eq_of_hom f
          obtain rfl : f = 𝟙 _ := by subsingleton
          simp))
    (by intro X Y f; ext ⟨j⟩
        dsimp [ShortComplex.homologyFunctorIso]
        exact ShortComplex.mapHomologyIso_inv_naturality
          ((ShortComplex.functorEquivalence (Discrete J) A).inverse.map f)
          ((evaluation (Discrete J) A).obj ⟨j⟩))

omit [HasDerivedCategory A] in
private lemma homπ_inv_app_app (J : Type t) (K : Discrete J ⥤ ShortComplex A) (j : Discrete J) :
    ((homπ A J).app K).inv.app j
      = (ShortComplex.homologyFunctorIso ((evaluation (Discrete J) A).obj j)).hom.app
          ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K) := by
  simp [homπ]

private noncomputable def termCofan (J : Type t) [HasCoproductsOfShape J A]
    (K : Discrete J ⥤ ShortComplex A) : Cocone K where
  pt := (colim (J:=Discrete J) (C:=A)).mapShortComplex.obj
      ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K)
  ι := {
    app := fun j => ShortComplex.homMk (colimit.ι (K ⋙ ShortComplex.π₁) j)
      (colimit.ι (K ⋙ ShortComplex.π₂) j) (colimit.ι (K ⋙ ShortComplex.π₃) j)
      (ι_colimMap _ _) (ι_colimMap _ _)
    naturality := by
      rintro ⟨i⟩ ⟨j⟩ f
      obtain rfl : i = j := Discrete.eq_of_hom f
      obtain rfl : f = 𝟙 _ := by subsingleton
      ext <;> simp }

private noncomputable def termIsColimit (J : Type t) [HasCoproductsOfShape J A]
    (K : Discrete J ⥤ ShortComplex A) : IsColimit (termCofan A J K) := by
  refine ShortComplex.isColimitOfIsColimitπ _ ?_ ?_ ?_
  · exact (colimit.isColimit (K ⋙ ShortComplex.π₁)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by intro j; simp [termCofan]))
  · exact (colimit.isColimit (K ⋙ ShortComplex.π₂)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by intro j; simp [termCofan]))
  · exact (colimit.isColimit (K ⋙ ShortComplex.π₃)).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by intro j; simp [termCofan]))

omit [HasDerivedCategory A] in
private lemma legEq (J : Type t) [HasCoproductsOfShape J A]
    [(colim (J := Discrete J) (C := A)).PreservesHomology] (K : Discrete J ⥤ ShortComplex A) (j :
        Discrete J) :
    (ShortComplex.homologyFunctorIso ((evaluation (Discrete J) A).obj j)).hom.app
        ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K) ≫
      colimit.ι ((ShortComplex.homologyFunctor (Discrete J ⥤ A)).obj
          ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K)) j ≫
        ((ShortComplex.homologyFunctorIso (colim (J:=Discrete J) (C:=A))).app
            ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K)).inv
      = (ShortComplex.homologyFunctor A).map
          (((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K).mapNatTrans
            (Limits.colim.ι (J:=Discrete J) (C:=A) j)) := by
  rw [ShortComplex.homologyFunctor_map, ShortComplex.homologyMap_mapNatTrans]
  simp only [ShortComplex.homologyFunctorIso, NatIso.ofComponents_hom_app,
    NatIso.ofComponents_inv_app, Iso.app_inv]
  rfl

private noncomputable def pointIso (J : Type t) [HasCoproductsOfShape J A]
    [(colim (J := Discrete J) (C := A)).PreservesHomology] (K : Discrete J ⥤ ShortComplex A) :
    (ShortComplex.homologyFunctor A).obj
        ((colim (J:=Discrete J) (C:=A)).mapShortComplex.obj
          ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K))
      ≅ colimit (K ⋙ ShortComplex.homologyFunctor A) :=
  ((ShortComplex.homologyFunctorIso (colim (J:=Discrete J) (C:=A))).app
      ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K)) ≪≫
    (colim (J:=Discrete J) (C:=A)).mapIso ((homπ A J).app K)

private noncomputable def mappedIsColimit (J : Type t) [HasCoproductsOfShape J A]
    [(colim (J := Discrete J) (C := A)).PreservesHomology] (K : Discrete J ⥤ ShortComplex A) :
    IsColimit ((ShortComplex.homologyFunctor A).mapCocone (termCofan A J K)) :=
  (colimit.isColimit (K ⋙ ShortComplex.homologyFunctor A)).ofIsoColimit
    (Cocone.ext (pointIso A J K).symm (by
      intro j
      have hleg : (termCofan A J K).ι.app j
          = ((ShortComplex.functorEquivalence (Discrete J) A).inverse.obj K).mapNatTrans
              (Limits.colim.ι (J:=Discrete J) (C:=A) j) := by
        ext <;> rfl
      simp only [pointIso, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv,
        Functor.mapCocone_ι_app, colimit.cocone_ι]
      rw [colim_map]
      simp only [ι_colimMap_assoc]
      rw [homπ_inv_app_app, hleg]
      exact legEq A J K j))

end L3Aux

omit [HasDerivedCategory A] in
private theorem shortComplex_homologyFunctor_preservesCoproducts
    (h : HasExactCoproducts.{t} A) (J : Type t)
    [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J) (ShortComplex.homologyFunctor A) := by
  obtain ⟨hpl, hpc⟩ := h.exact_colim J
  have := hpl
  have := hpc
  have : (colim (J := Discrete J) (C := A)).PreservesHomology := inferInstance
  exact
    { preservesColimit := fun {K} =>
        preservesColimit_of_preserves_colimit_cocone (L3Aux.termIsColimit A J K)
          (L3Aux.mappedIsColimit A J K) }

omit [HasDerivedCategory A] in
private theorem homologicalComplex_homologyFunctor_preservesCoproducts
    (h : HasExactCoproducts.{t} A) (J : Type t)
    [HasCoproductsOfShape J A] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n) := by
  have : PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n) :=
    ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
      (ShortComplex.isColimitOfIsColimitπ _
        (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ)
          ((ComplexShape.up ℤ).prev n)) (colimit.isColimit K))
        (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) n)
          (colimit.isColimit K))
        (isColimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ)
          ((ComplexShape.up ℤ).next n)) (colimit.isColimit K)))⟩
  have := shortComplex_homologyFunctor_preservesCoproducts A h J
  have : PreservesColimitsOfShape (Discrete J)
      (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n ⋙
        ShortComplex.homologyFunctor A) := inferInstance
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso A (ComplexShape.up ℤ) n).symm

omit [HasDerivedCategory A] in
private theorem homotopyCategory_quotient_preservesCoproducts
    (J : Type t) [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)) := by
  constructor
  intro K
  have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk))
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)) := by
    refine preservesColimit_of_preserves_colimit_cocone
      (coproductIsCoproduct (K.obj ∘ Discrete.mk)) ?_
    exact (homotopyCategory_termwiseDirectSum_isColimit A J (K.obj ∘ Discrete.mk)).some
  exact preservesColimit_of_iso_diagram _ (Discrete.natIsoFunctor).symm

omit [HasDerivedCategory A] in
private theorem homotopyCategory_homologyFunctor_preservesCoproducts
    (h : HasExactCoproducts.{t} A) (J : Type t)
    [HasCoproductsOfShape J A] (n : ℤ) :
    PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) := by
  have := homotopyCategory_quotient_preservesCoproducts A J
  have := homologicalComplex_homologyFunctor_preservesCoproducts A h J n
  have : PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) :=
    preservesColimitsOfShape_of_natIso
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) n).symm
  exact _root_.preservesColimitsOfShape_discrete_of_essSurj_comp
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) J

omit [HasDerivedCategory A] in
private theorem homotopyCategory_quasiIso_stableUnderCoproducts
    (h : HasExactCoproducts.{t} A) (J : Type t) :
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsStableUnderCoproductsOfShape J := by
  have : HasCoproductsOfShape J A := h.hasCoproducts J
  have hpres : ∀ n, PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) :=
    fun n => homotopyCategory_homologyFunctor_preservesCoproducts A h J n
  apply MorphismProperty.IsStableUnderCoproductsOfShape.mk
  intro X₁ X₂ _ _ f hf
  rw [HomotopyCategory.mem_quasiIso_iff]
  intro n
  have := hpres n
  have : ∀ j, IsIso ((HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n).map (f j)) :=
    fun j => (HomotopyCategory.mem_quasiIso_iff _).mp (hf j) n
  set F := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n
  have hcomm : sigmaComparison F X₁ ≫ F.map (Limits.Sigma.map f)
      = Limits.Sigma.map (fun j => F.map (f j)) ≫ sigmaComparison F X₂ := by
    ext j
    rw [ι_comp_sigmaComparison_assoc, ← F.map_comp, Sigma.ι_map, F.map_comp,
      Sigma.ι_map_assoc, ι_comp_sigmaComparison]
  have : IsIso (Limits.Sigma.map (fun j => F.map (f j))) := by
    refine ⟨Limits.Sigma.map (fun j => inv (F.map (f j))), ?_, ?_⟩ <;> (ext j; simp)
  have : F.map (Limits.Sigma.map f)
      = inv (sigmaComparison F X₁) ≫ Limits.Sigma.map (fun j => F.map (f j)) ≫
        sigmaComparison F X₂ := by
    rw [← hcomm]
    simp
  rw [this]
  infer_instance

private theorem morphismProperty_pi_hasLeftCalculusOfFractions
    {J : Type t} {C : J → Type*} [∀ j, Category (C j)] (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).HasLeftCalculusOfFractions] :
    (MorphismProperty.pi W).HasLeftCalculusOfFractions := by
  have : (MorphismProperty.pi W).IsMultiplicative :=
    { id_mem := fun X j => (W j).id_mem (X j)
      comp_mem := fun f g hf hg j => (W j).comp_mem _ _ (hf j) (hg j) }
  constructor
  · intro X Y φ
    have hcomp : ∀ j, ∃ ψj : (W j).LeftFraction (X j) (Y j),
        φ.f j ≫ ψj.s = φ.s j ≫ ψj.f := fun j =>
      MorphismProperty.HasLeftCalculusOfFractions.exists_leftFraction
        (MorphismProperty.RightFraction.mk (φ.s j) (φ.hs j) (φ.f j))
    choose ψ hψ using hcomp
    refine ⟨{ Y' := fun j => (ψ j).Y', f := fun j => (ψ j).f, s := fun j => (ψ j).s,
              hs := fun j => (ψ j).hs }, ?_⟩
    funext j
    exact hψ j
  · intro X' X Y f₁ f₂ s hs hfs
    have hcomp : ∀ j, ∃ (Y' : C j) (t : Y j ⟶ Y'), ∃ (_ : W j t), f₁ j ≫ t = f₂ j ≫ t := fun j =>
      MorphismProperty.HasLeftCalculusOfFractions.ext (f₁ j) (f₂ j) (s j) (hs j)
        (congrFun hfs j)
    choose Y' t ht hfeq using hcomp
    exact ⟨Y', t, fun j => ht j, funext hfeq⟩

private theorem inv_pi_apply {J : Type t} {D : J → Type*} [∀ j, Category (D j)]
    {X Y : ∀ j, D j} (f : X ⟶ Y) [hf : IsIso f] (j : J) :
    haveI : IsIso (f j) := (isIso_pi_iff f).mp hf j
    (inv f) j = inv (f j) := by
  have : IsIso (f j) := (isIso_pi_iff f).mp hf j
  exact IsIso.eq_inv_of_hom_inv_id (congrFun (IsIso.hom_inv_id f) j)

private theorem functorPi_pi_isInvertedBy {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).ContainsIdentities] [∀ j, (L j).IsLocalization (W j)] :
    (MorphismProperty.pi W).IsInvertedBy (Functor.pi L) := by
  intro X Y s hs
  rw [isIso_pi_iff]
  intro j
  exact Localization.inverts (L j) (W j) _ (hs j)

private theorem functorPi_essSurj {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) [∀ j, (L j).EssSurj] :
    (Functor.pi L).EssSurj :=
  ⟨fun Y => ⟨fun j => (L j).objPreimage (Y j), ⟨Pi.isoMk fun j => (L j).objObjPreimageIso (Y j)⟩⟩⟩

private theorem functorPi_leftFraction_map_apply {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).ContainsIdentities] [∀ j, (L j).IsLocalization (W j)]
    (hinv : (MorphismProperty.pi W).IsInvertedBy (Functor.pi L))
    {X Y : ∀ j, C j} (φ : (MorphismProperty.pi W).LeftFraction X Y) (j : J) :
    (φ.map (Functor.pi L) hinv) j
      = (MorphismProperty.LeftFraction.mk (φ.f j) (φ.s j) (φ.hs j)).map (L j)
          (Localization.inverts (L j) (W j)) := by
  have : IsIso ((Functor.pi L).map φ.s) := hinv φ.s φ.hs
  change ((Functor.pi L).map φ.f ≫ inv ((Functor.pi L).map φ.s)) j = _
  have : IsIso ((L j).map (φ.s j)) := Localization.inverts (L j) (W j) _ (φ.hs j)
  change ((Functor.pi L).map φ.f) j ≫ (inv ((Functor.pi L).map φ.s)) j
      = (L j).map (φ.f j) ≫ inv ((L j).map (φ.s j))
  rw [Functor.pi_map]
  congr 1
  rw [inv_pi_apply ((Functor.pi L).map φ.s) j]
  rfl

private theorem functorPi_leftFraction_map_eq_iff {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).HasLeftCalculusOfFractions]
    [∀ j, (L j).IsLocalization (W j)]
    (hinv : (MorphismProperty.pi W).IsInvertedBy (Functor.pi L))
    {X Y : ∀ j, C j} (φ ψ : (MorphismProperty.pi W).LeftFraction X Y) :
    φ.map (Functor.pi L) hinv = ψ.map (Functor.pi L) hinv ↔
      MorphismProperty.LeftFractionRel φ ψ := by
  constructor
  · intro hmap
    have hcomp : ∀ j, MorphismProperty.LeftFractionRel
        (MorphismProperty.LeftFraction.mk (φ.f j) (φ.s j) (φ.hs j))
        (MorphismProperty.LeftFraction.mk (ψ.f j) (ψ.s j) (ψ.hs j)) := by
      intro j
      rw [← MorphismProperty.LeftFraction.map_eq_iff (L j) (W j),
          ← functorPi_leftFraction_map_apply L W hinv φ j,
          ← functorPi_leftFraction_map_apply L W hinv ψ j]
      exact congrFun hmap j
    choose Z t₁ t₂ hs hf hW using hcomp
    exact ⟨Z, t₁, t₂, funext hs, funext hf, fun j => hW j⟩
  · rintro ⟨Z, t₁, t₂, hs, hf, hW⟩
    funext j
    rw [functorPi_leftFraction_map_apply L W hinv φ j,
        functorPi_leftFraction_map_apply L W hinv ψ j]
    exact (MorphismProperty.LeftFraction.map_eq_iff (L j) (W j) _ _).mpr
      ⟨Z j, t₁ j, t₂ j, congrFun hs j, congrFun hf j, hW j⟩

private theorem functorPi_exists_leftFraction {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).HasLeftCalculusOfFractions]
    [∀ j, (L j).IsLocalization (W j)]
    (hinv : (MorphismProperty.pi W).IsInvertedBy (Functor.pi L))
    {X Y : ∀ j, C j} (g : (Functor.pi L).obj X ⟶ (Functor.pi L).obj Y) :
    ∃ φ : (MorphismProperty.pi W).LeftFraction X Y, g = φ.map (Functor.pi L) hinv := by
  have hcomp : ∀ j, ∃ φj : (W j).LeftFraction (X j) (Y j),
      g j = φj.map (L j) (Localization.inverts (L j) (W j)) := fun j =>
    Localization.exists_leftFraction (L j) (W j) (g j)
  choose φ hφ using hcomp
  refine ⟨{ Y' := fun j => (φ j).Y', f := fun j => (φ j).f, s := fun j => (φ j).s,
            hs := fun j => (φ j).hs }, ?_⟩
  funext j
  rw [functorPi_leftFraction_map_apply L W hinv _ j]
  exact hφ j

private theorem functorPi_lift_isEquivalence {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).HasLeftCalculusOfFractions]
    [∀ j, (L j).IsLocalization (W j)]
    [(MorphismProperty.pi W).HasLeftCalculusOfFractions] :
    (Localization.lift (Functor.pi L) (functorPi_pi_isInvertedBy L W)
      (MorphismProperty.pi W).Q).IsEquivalence := by
  set Lpi := Functor.pi L with hLpi
  set hinv := functorPi_pi_isInvertedBy L W with hhinv
  set Q := (MorphismProperty.pi W).Q with hQ
  set G' := Localization.lift Lpi hinv Q with hG'
  have fac : Q ⋙ G' ≅ Lpi := Localization.fac Lpi hinv Q
  have : ∀ j, (L j).EssSurj := fun j => Localization.essSurj (L j) (W j)
  have : Lpi.EssSurj := functorPi_essSurj L
  have hQs : Q.EssSurj := Localization.essSurj Q (MorphismProperty.pi W)
  have hQG'es : (Q ⋙ G').EssSurj := Functor.essSurj_of_iso fac.symm
  have essSurj : G'.EssSurj :=
    ⟨fun Z => ⟨Q.obj ((Q ⋙ G').objPreimage Z), ⟨(Q ⋙ G').objObjPreimageIso Z⟩⟩⟩
  have invQ : (MorphismProperty.pi W).IsInvertedBy Q :=
    Localization.inverts Q (MorphismProperty.pi W)
  have invQG' : (MorphismProperty.pi W).IsInvertedBy (Q ⋙ G') := by
    intro X Y s hs
    have := invQ s hs
    change IsIso (G'.map (Q.map s))
    infer_instance
  have keymap : ∀ {X Y : ∀ j, C j} (φ : (MorphismProperty.pi W).LeftFraction X Y),
      G'.map (φ.map Q invQ)
        = fac.hom.app X ≫ φ.map Lpi hinv ≫ fac.inv.app Y := by
    intro X Y φ
    rw [_root_.leftFraction_map_comp_functor Q G' φ invQ invQG']
    exact _root_.leftFraction_map_iso_transport Lpi (Q ⋙ G') fac.symm φ hinv invQG'
  have : G'.Faithful := by
    refine ⟨fun {a b} f₁ f₂ hf => ?_⟩
    set X := Q.objPreimage a with hX
    set Y := Q.objPreimage b with hY
    set eX : Q.obj X ≅ a := Q.objObjPreimageIso a with heX
    set eY : Q.obj Y ≅ b := Q.objObjPreimageIso b with heY
    set g₁ : Q.obj X ⟶ Q.obj Y := eX.hom ≫ f₁ ≫ eY.inv with hg1
    set g₂ : Q.obj X ⟶ Q.obj Y := eX.hom ≫ f₂ ≫ eY.inv with hg2
    suffices hg : g₁ = g₂ by
      have h2 : f₁ ≫ eY.inv = f₂ ≫ eY.inv := (cancel_epi eX.hom).mp hg
      exact (cancel_mono eY.inv).mp h2
    obtain ⟨φ₁, e₁⟩ := Localization.exists_leftFraction Q (MorphismProperty.pi W) g₁
    obtain ⟨φ₂, e₂⟩ := Localization.exists_leftFraction Q (MorphismProperty.pi W) g₂
    rw [e₁, e₂]
    have hG'g : G'.map (φ₁.map Q invQ) = G'.map (φ₂.map Q invQ) := by
      rw [← e₁, ← e₂, hg1, hg2, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp, hf]
    rw [keymap φ₁, keymap φ₂] at hG'g
    have hLpi : φ₁.map Lpi hinv = φ₂.map Lpi hinv := by
      rw [← cancel_epi (fac.hom.app X), ← cancel_mono (fac.inv.app Y)]
      simpa [Category.assoc] using hG'g
    rw [MorphismProperty.LeftFraction.map_eq_iff Q (MorphismProperty.pi W)]
    exact (functorPi_leftFraction_map_eq_iff L W hinv φ₁ φ₂).mp hLpi
  have : G'.Full := by
    refine ⟨fun {a b} g => ?_⟩
    set X := Q.objPreimage a with hX
    set Y := Q.objPreimage b with hY
    set eX : Q.obj X ≅ a := Q.objObjPreimageIso a with heX
    set eY : Q.obj Y ≅ b := Q.objObjPreimageIso b with heY
    obtain ⟨φ, hφ⟩ := functorPi_exists_leftFraction L W hinv
      (fac.inv.app X ≫ (G'.map eX.hom ≫ g ≫ G'.map eY.inv) ≫ fac.hom.app Y)
    refine ⟨eX.inv ≫ φ.map Q invQ ≫ eY.hom, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, keymap φ, ← hφ]
    have key : G'.map eX.inv ≫ fac.hom.app X ≫ fac.inv.app X ≫ G'.map eX.hom ≫ g ≫
        G'.map eY.inv ≫ fac.hom.app Y ≫ fac.inv.app Y ≫ G'.map eY.hom = g := by
      slice_lhs 2 3 => rw [fac.hom_inv_id_app]
      slice_lhs 6 7 => rw [fac.hom_inv_id_app]
      simp
    simp only [Category.assoc] at key ⊢
    exact key
  exact { }

private theorem functor_pi_isLocalization_of_hasLeftCalculusOfFractions
    {J : Type t} {C : J → Type*} {D : J → Type*}
    [∀ j, Category (C j)] [∀ j, Category (D j)]
    (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))
    [∀ j, (W j).HasLeftCalculusOfFractions]
    [∀ j, (L j).IsLocalization (W j)] :
    (Functor.pi L).IsLocalization (MorphismProperty.pi W) := by
  have := morphismProperty_pi_hasLeftCalculusOfFractions W
  have hinv := functorPi_pi_isInvertedBy L W
  have := functorPi_lift_isEquivalence L W
  exact Functor.IsLocalization.of_equivalence_target (MorphismProperty.pi W).Q
    (MorphismProperty.pi W) (Functor.pi L)
    (Localization.lift (Functor.pi L) hinv (MorphismProperty.pi W).Q).asEquivalence
    (Localization.fac (Functor.pi L) hinv (MorphismProperty.pi W).Q)

private theorem localizationFunctorCategory_discrete_isLocalization_of_countable
    {C : Type*} {D : Type*} [Category C] [Category D] (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [W.HasLeftCalculusOfFractions]
    (J : Type t) :
    ((Functor.whiskeringRight (Discrete J) C D).obj L).IsLocalization
      (W.functorCategory (Discrete J)) := by
  have : (Functor.pi (fun _ : J => L)).IsLocalization (MorphismProperty.pi (fun _ : J => W)) :=
    functor_pi_isLocalization_of_hasLeftCalculusOfFractions (fun _ => L) (fun _ => W)
  let E := piEquivalenceFunctorDiscrete J C
  let E' := piEquivalenceFunctorDiscrete J D
  let L₂ := (Functor.whiskeringRight (Discrete J) C D).obj L
  let L₁ := Functor.pi (fun (_ : J) => L)
  have : CatCommSq E.functor L₁ L₂ E'.functor :=
    ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _ E'.counitIso.symm ≪≫
      Functor.associator _ _ _≪≫ Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (by exact Iso.refl _) _) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight E.unitIso.symm L₁) _ ≪≫ Functor.isoWhiskerRight L₁.leftUnitor _⟩
  refine Functor.IsLocalization.of_equivalences L₁
    (MorphismProperty.pi (fun _ => W)) L₂ _ E E' ?_ ?_
  · intro X Y f hf
    exact MorphismProperty.le_isoClosure _ _ (fun ⟨j⟩ => hf j)
  · intro X Y f hf
    have : ∀ (j : Discrete J), IsIso ((L₂.map f).app j) :=
      fun j => Localization.inverts L W _ (hf j)
    apply NatIso.isIso_of_isIso_app

namespace ColimAux

variable {C : Type*} {D : Type*} [Category C] [Category D] (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] (J : Type t)
    [HasCoproductsOfShape J C] [W.IsStableUnderCoproductsOfShape J]

private theorem inverts : (W.functorCategory (Discrete J)).IsInvertedBy (colim ⋙ L) :=
  fun _ _ f hf =>
  Localization.inverts L W (colim.map f) (MorphismProperty.colimMap f hf)

variable [W.ContainsIdentities]
    [((Functor.whiskeringRight (Discrete J) C D).obj L).IsLocalization (W.functorCategory (Discrete
        J))]

@[reducible]
private noncomputable def colimitFunctor : (Discrete J ⥤ D) ⥤ D :=
  Localization.lift (colim ⋙ L) (inverts L W J) ((Functor.whiskeringRight (Discrete J) C D).obj L)

private noncomputable def compColimitFunctorIso :
    (Functor.whiskeringRight (Discrete J) C D).obj L ⋙ colimitFunctor L W J ≅ colim ⋙ L :=
  Localization.fac (colim ⋙ L) (inverts L W J) ((Functor.whiskeringRight (Discrete J) C D).obj L)

private noncomputable local instance catCommSq :
    CatCommSq colim ((Functor.whiskeringRight (Discrete J) C D).obj L) L (colimitFunctor L W J) :=
  CatCommSq.mk (compColimitFunctorIso L W J).symm

private noncomputable local instance constCatCommSq :
    CatCommSq (Functor.const (Discrete J)) L
      ((Functor.whiskeringRight (Discrete J) C D).obj L) (Functor.const (Discrete J)) :=
  ⟨(Functor.compConstIso (Discrete J) L).symm⟩

private noncomputable def adj : colimitFunctor L W J ⊣ Functor.const (Discrete J) :=
  colimConstAdj.localization ((Functor.whiskeringRight (Discrete J) C D).obj L)
    (W.functorCategory (Discrete J)) L W (colimitFunctor L W J) (Functor.const (Discrete J))

private noncomputable def isColimitMapCocone (F : Discrete J ⥤ C) :
    IsColimit (L.mapCocone (colimit.cocone F)) :=
  (_root_.ColimAux.isColimitCoconeOfAdj (adj L W J) (F ⋙ L)).ofIsoColimit
    (Cocone.ext ((compColimitFunctorIso L W J).app F) (fun j => by
      have hunit := Adjunction.localization_unit_app colimConstAdj
        ((Functor.whiskeringRight (Discrete J) C D).obj L) (W.functorCategory (Discrete J)) L W
        (colimitFunctor L W J) (Functor.const (Discrete J)) F
      dsimp [_root_.ColimAux.coconeOfAdj, adj]
      erw [hunit]
      simp only [Functor.comp_obj, Functor.const_obj_obj, NatTrans.comp_app, Functor.const_map_app,
        CatCommSq.iso, Iso.symm_hom, Functor.whiskeringRight_obj_obj]
      dsimp [colimConstAdj, Functor.compConstIso]
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_app]
      simp))

end ColimAux

private theorem localization_preservesCoproductsOfShape
    {C : Type*} {D : Type*} [Category C] [Category D] (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [W.ContainsIdentities] (J : Type t)
    [HasCoproductsOfShape J C] [W.IsStableUnderCoproductsOfShape J]
    [((Functor.whiskeringRight (Discrete J) C D).obj L).IsLocalization
      (W.functorCategory (Discrete J))] :
    PreservesColimitsOfShape (Discrete J) L := by
  exact
    { preservesColimit := fun {F} =>
        preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
          (ColimAux.isColimitMapCocone L W J F) }

private theorem derivedCategory_Qh_preservesCoproductsOfShape
    (h : HasExactCoproducts.{t} A) (J : Type t)
    [HasCoproductsOfShape J (HomotopyCategory A (ComplexShape.up ℤ))] :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Qh (C := A)) := by
  have : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsStableUnderCoproductsOfShape J :=
    homotopyCategory_quasiIso_stableUnderCoproducts A h J
  have := localizationFunctorCategory_discrete_isLocalization_of_countable
    (DerivedCategory.Qh (C := A)) (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) J
  exact localization_preservesCoproductsOfShape
    (DerivedCategory.Qh (C := A)) (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) J

/-- **The localization `Q : C(A) ⥤ D(A)` preserves `J`-indexed coproducts**, for every index type
`J` of a universe in which `A` has exact coproducts — with no countability restriction on `J`.

`Q` factors as `quotient ⋙ Qh` (`DerivedCategory.quotientCompQhIso`). The homotopy quotient
carries the termwise direct sum to a coproduct of `K(A)`, and `Qh` preserves `J`-coproducts
because the quasi-isomorphisms are stable under them, which is where exactness of the coproducts
is used. -/
theorem derivedCategory_Q_preservesCoproductsOfShape
    (h : HasExactCoproducts.{t} A) (J : Type t) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := A)) := by
  have : HasCoproductsOfShape J A := h.hasCoproducts J
  have : HasCoproductsOfShape J (HomotopyCategory A (ComplexShape.up ℤ)) :=
    homotopyCategory_hasCoproductsOfShape A J
  have := homotopyCategory_quotient_preservesCoproducts A J
  have := derivedCategory_Qh_preservesCoproductsOfShape A h J
  exact preservesColimitsOfShape_of_natIso (DerivedCategory.quotientCompQhIso A)

end CoproductBridge

namespace Telescope

variable {C : Type*} [Category C] [Preadditive C]

end Telescope

namespace Resolution

open CochainComplex CochainComplex.HomComplex HomologicalComplex

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [Ring R] [Small.{v} R]

section HomologyColimit

open Limits

variable {A : Type*} [Category A] [Abelian A]

end HomologyColimit

end Resolution

end CochainComplex.StacksKFlat

end

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.StacksKFlat.CoproductBridge

end CochainComplex.StacksKFlat.CoproductBridge

end
