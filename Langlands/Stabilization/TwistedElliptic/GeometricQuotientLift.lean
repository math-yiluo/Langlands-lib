import Langlands.Stabilization.TwistedElliptic.RationalCosetQuotient
import Langlands.Global.GeometricAdeleLifting
import Langlands.Global.NumberFieldAdeleTensorComparison
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.QuotientCell
import Langlands.GroupScheme.RelativeIdentityComponent.BaseChange
import Langlands.AlgebraicGeometry.Picard.IntermediateFieldBaseChangeLimit

/-! # Lifting quotient points over the geometric adeles -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Opposite
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme Adelic Global AdelicPair Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointTopology
universe u
namespace CosetChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {F : Type u} [Field F] [NumberField F]
  {X Y : Over (Spec (CommRingCat.of F))}

local notation "Kbar" => AlgebraicClosure F
local notation "A" => Spec.algebraMap F 𝔸[F]

private def tensorTest (F E : Type u) [Field F] [NumberField F] [Field E] [Algebra F E] :
    pullback (Spec.algebraMap F 𝔸[F]) (Spec.algebraMap F E) ≅
      Spec (CommRingCat.of (E ⊗[F] 𝔸[F])) :=
  pullbackSymmetry _ _ ≪≫ pullbackSpecIso F E 𝔸[F]

private theorem tensorTest_snd (E : Type u) [Field E] [Algebra F E] :
    (tensorTest F E).hom ≫ Spec.algebraMap E (E ⊗[F] 𝔸[F]) =
      pullback.snd A (Spec.algebraMap F E) := by
  simp only [tensorTest, Iso.trans_hom, Category.assoc, Spec.algebraMap, pullbackSpecIso_hom_fst',
    pullbackSymmetry_hom_comp_fst]

private def finiteTest (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : pullback (Spec.algebraMap F 𝔸[F]) (Spec.algebraMap F E) ≅
      Spec (CommRingCat.of 𝔸[E]) :=
  tensorTest F E ≪≫ Scheme.Spec.mapIso (numberFieldAdeleTensorEquiv F E).toRingEquiv.symm.toCommRingCatIso.op

private theorem finiteTest_snd (E : Type u) [Field E] [NumberField E] [Algebra F E] :
    (finiteTest F E).hom ≫ Spec.algebraMap E 𝔸[E] = pullback.snd A (Spec.algebraMap F E) := by
  change ((tensorTest F E).hom ≫ Spec.map
    (CommRingCat.ofHom (numberFieldAdeleTensorEquiv F E).symm.toRingHom)) ≫ _ = _
  rw [Category.assoc, ← tensorTest_snd]
  simp only [Spec.algebraMap, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  ext a
  exact (numberFieldAdeleTensorEquiv F E).symm.commutes a

omit [NumberField F] in
private theorem extend_test {E : Type u} [Field E] [NumberField E] [Algebra E Kbar]
    {T : Scheme.{u}} (a : T ⟶ Spec (CommRingCat.of Kbar)) (b : T ⟶ Spec (CommRingCat.of 𝔸[E]))
    (h : b ≫ Spec.algebraMap E 𝔸[E] = a ≫ Spec.algebraMap E Kbar) :
    ∃ j : T ⟶ (geomAdelicSpec E).left, j ≫ (scalarExtension E).left = b := by
  let e : AlgebraicClosure E →ₐ[E] Kbar := IsAlgClosed.lift
  let f := Spec.map (CommRingCat.ofHom e.toRingHom)
  have he : f ≫ Spec.algebraMap E (AlgebraicClosure E) = Spec.algebraMap E Kbar := by
    rw [show f = _ from rfl, Spec.algebraMap, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    ext x
    exact e.commutes x
  have hw : (a ≫ f) ≫ Spec.algebraMap E (AlgebraicClosure E) = b ≫ Spec.algebraMap E 𝔸[E] := by
    rw [Category.assoc, he, h]
  refine ⟨pullback.lift (a ≫ f) b hw ≫ (pullbackSpecIso E (AlgebraicClosure E) 𝔸[E]).hom, ?_⟩
  change (_ ≫ _) ≫ Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : 𝔸[E] →ₐ[E] GeomAdeles E).toRingHom) = _
  rw [Category.assoc, AlgHom.toRingHom_eq_coe, pullbackSpecIso_hom_snd, pullback.lift_snd]

private theorem finite_value [LocallyOfFinitePresentation Y.hom] (d : geomAdelicSpec F ⟶ Y) :
    ∃ E : FinIntermediateField F Kbar,
      ∃ g : pullback A (Spec.algebraMap F E.1) ⟶ Y.left,
        g ≫ Y.hom = pullback.snd _ _ ≫ Spec.algebraMap F E.1 ∧
        (baseChangeCone (Ω := Kbar) _ A).π.app (op E) ≫ g = (tensorTest F Kbar).hom ≫ d.left := by
  let D := baseChangeDiagram (Ω := Kbar) _ A
  let c := baseChangeCone (Ω := Kbar) _ A
  let t : D ⟶ (CategoryTheory.Functor.const _).obj (Spec (CommRingCat.of F)) :=
    { app E := pullback.fst _ _ ≫ A
      naturality E E' a := by simp [D, baseChangeDiagram] }
  let f : c.pt ⟶ Y.left := (tensorTest F Kbar).hom ≫ d.left
  have hw : f ≫ Y.hom = pullback.fst A (Spec.algebraMap F Kbar) ≫ A := by
    rw [show f = _ from rfl, Category.assoc, Over.w d, pullback.condition]
    have ht : (geomAdelicSpec F).hom =
        Spec.algebraMap Kbar (GeomAdeles F) ≫ Spec.algebraMap F Kbar := by
      change Spec.algebraMap F (GeomAdeles F) = _
      simp only [Spec.algebraMap, ← Spec.map_comp]
      congr 1
    rw [ht, ← Category.assoc, tensorTest_snd]
  have ha : c.π ≫ t = (CategoryTheory.Functor.const _).map (f ≫ Y.hom) := by
    rw [hw]
    ext E
    simp [c, t, baseChangeCone]
  obtain ⟨E, g, hg, hg'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    D t Y.hom c (isLimitBaseChangeCone _ A) f ha
  exact ⟨E.unop, g, by simpa [t, pullback.condition] using hg', hg⟩

section Lift
variable [IsAffineHom X.hom] [LocallyOfFiniteType X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (f : X ⟶ Y) [Smooth f.left] [Surjective f.left] [GeometricallyConnected f.left]

set_option maxHeartbeats 600000 in
private theorem lift_finite (E : Type u) [Field E] [Algebra F E] [NumberField E]
    (a : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ X)
    (g : pullback A (Spec.algebraMap F E) ⟶ Y.left)
    (hg : g ≫ Y.hom = pullback.snd _ _ ≫ Spec.algebraMap F E) :
    ∃ z : (geomAdelicSpec E).left ⟶ X.left,
      z ≫ f.left = (scalarExtension E).left ≫ (finiteTest F E).inv ≫ g := by
  let b := Spec.algebraMap F E
  let X' := (Over.pullback b).obj X
  let Y' := (Over.pullback b).obj Y
  let f' : X' ⟶ Y' := (Over.pullback b).map f
  have hs := RelativeIdentityComponent.overPullback_isPullback b f
  have : Smooth f'.left := MorphismProperty.of_isPullback hs.flip inferInstance
  have : Surjective f'.left := MorphismProperty.of_isPullback hs.flip inferInstance
  have : GeometricallyConnected f'.left :=
    MorphismProperty.of_isPullback hs.flip inferInstance
  have : IsAffineHom X'.hom := inferInstanceAs (IsAffineHom (pullback.snd X.hom b))
  have : LocallyOfFiniteType X'.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom b))
  have : LocallyOfFiniteType Y'.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd Y.hom b))
  have : QuasiCompact Y'.hom := inferInstanceAs (QuasiCompact (pullback.snd Y.hom b))
  have : IsSeparated Y'.hom := inferInstanceAs (IsSeparated (pullback.snd Y.hom b))
  have : IsAffine X'.left := isAffine_of_isAffineHom X'.hom
  let c := Spec.algebraMap E 𝔸[E]
  have ha : (c ≫ b ≫ a.left) ≫ X.hom = c ≫ b := by
    rw [Category.assoc, Category.assoc, Over.w a]
    simp
  let a' : ringTest E 𝔸[E] ⟶ X' :=
    Over.homMk (pullback.lift (c ≫ b ≫ a.left) c ha) (pullback.lift_snd _ _ _)
  have hd : ((finiteTest F E).inv ≫ g) ≫ Y.hom = c ≫ b := by
    rw [Category.assoc, hg, ← Category.assoc, ← finiteTest_snd, Iso.inv_hom_id_assoc]
  let d' : ringTest E 𝔸[E] ⟶ Y' :=
    Over.homMk (pullback.lift ((finiteTest F E).inv ≫ g) c hd) (pullback.lift_snd _ _ _)
  obtain ⟨z, hz⟩ := GeometricLocalTensor.lift_adelic f' a' d'
  have he : z.left ≫ f'.left = (scalarExtension E).left ≫ d'.left :=
    congrArg CommaMorphism.left hz
  refine ⟨z.left ≫ pullback.fst _ _, ?_⟩
  rw [Category.assoc, ← hs.w, ← Category.assoc, he, Category.assoc]
  exact congrArg ((scalarExtension E).left ≫ ·) (pullback.lift_fst _ _ _)

set_option maxHeartbeats 600000 in
/-- Any point over the geometric adeles lifts if the source has a rational point. -/
theorem lift_geometric (a : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ X)
    (d : geomAdelicSpec F ⟶ Y) : ∃ x : geomAdelicSpec F ⟶ X, x ≫ f = d := by
  obtain ⟨E, g, hg, he⟩ := finite_value d
  let K := E.1
  let : FiniteDimensional F K := E.2
  let : NumberField K := NumberField.of_module_finite F K
  obtain ⟨z, hz⟩ := lift_finite f K a g hg
  let π := (baseChangeCone (Ω := Kbar) _ A).π.app (op E)
  let α := pullback.snd A (Spec.algebraMap F Kbar)
  have hu : (π ≫ (finiteTest F K).hom) ≫ Spec.algebraMap K 𝔸[K] =
      α ≫ Spec.algebraMap K Kbar := by
    rw [Category.assoc, finiteTest_snd]
    exact (isPullback_baseChangeCone_π_app _ A (op E)).w
  obtain ⟨j, hj⟩ := extend_test α _ hu
  let u := (tensorTest F Kbar).inv ≫ j ≫ z
  have hx : u ≫ f.left = d.left := by
    dsimp only [u]
    rw [Category.assoc, Category.assoc, hz, ← Category.assoc j, hj,
      Category.assoc π, Iso.hom_inv_id_assoc, he, Iso.inv_hom_id_assoc]
  have hu' : u ≫ X.hom = (geomAdelicSpec F).hom := by
    rw [← Over.w f, ← Category.assoc, hx, Over.w d]
  exact ⟨Over.homMk u hu', Over.OverMorphism.ext hx⟩

end Lift

open CategoryTheory.CartesianMonoidalCategory in
/-- Left cosets of a connected reductive subgroup admit a scheme quotient
whose geometric adelic points all have representatives. -/
theorem presentation_lift {I H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) (hI : IsConnectedReductive I)
    {i : I ⟶ H} (hi : IsClosedSubgroup i) :
    ∃ (Y : Over (Spec (CommRingCat.of F))) (s : H.X ⟶ Y), Presentation i s ∧
      ∀ d : geomAdelicSpec F ⟶ Y, ∃ x : WidePoints H, x ≫ s = d := by
  have := hH.smooth
  have := hH.isAffineHom
  have := hI.smooth
  have := hI.isAffineHom
  have := hI.connectedSpace
  have : GeometricallyConnected I.X.hom := I.geometricallyConnected_of_connected
  obtain ⟨Y, f, hsep, hft, hqc, hsm, hsu, _, hp⟩ :=
    smoothSubgroupQuotientExistence F H I i hi hI.smooth
  have : GeometricallyConnected f.left := by
    have : Mono i.hom.hom := hi.mono_overHom
    have hpb := (QuotientCell.multiplication_isPullback i (𝟙 H.X) f hp).map
      (Over.forget (Spec (CommRingCat.of F)))
    change IsPullback (QuotientCell.multiplication i (𝟙 H.X)).left
      (fst H.X I.X).left f.left ((𝟙 _) ≫ f).left at hpb
    simp only [Category.id_comp] at hpb
    have hfst : GeometricallyConnected (fst H.X I.X).left :=
      inferInstanceAs (GeometricallyConnected (pullback.fst H.X.hom I.X.hom))
    have : MorphismProperty.DescendsAlong
        (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
      GeometricallyConnected.descendsAlong_surjective
    exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @GeometricallyConnected) (Q := @Surjective) hpb.flip hsu hfst
  refine ⟨Y, (𝟙 H.X)⁻¹ ≫ f, ⟨?_, ?_⟩, ?_⟩
  · intro U x y
    rw [← Category.assoc, ← Category.assoc y, GrpObj.comp_inv, GrpObj.comp_inv,
      Category.comp_id, Category.comp_id, hp, inv_inv]
  · intro U d
    obtain ⟨V, a, x, hf, hs', hl, e⟩ := pull_cover d f inferInstance hsu inferInstance
    refine ⟨V, a, x⁻¹, hf, hs', hl, ?_⟩
    rw [← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv, e]
  · intro d
    obtain ⟨x, hx⟩ := lift_geometric f 1 d
    refine ⟨x⁻¹, ?_⟩
    rw [← Category.assoc, GrpObj.comp_inv, Category.comp_id, inv_inv, hx]

end CosetChart
end Langlands.Stabilization.TwistedElliptic
