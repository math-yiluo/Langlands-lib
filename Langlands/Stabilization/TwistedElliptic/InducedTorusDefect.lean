import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupScheme.Rational.CentralTensorDefectShapiro
import Langlands.GroupScheme.Rational.CentralWeilTorsionCocycleLift
import Langlands.GroupScheme.Reductive.AffineWeilChartCombination
import Langlands.GroupScheme.Torus.InducedWeilDecompositionProof

/-! # Triviality of the central lifting defect in an induced torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry groupCohomology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.HasseFinite

open GroupScheme ClassFieldTheory.Global.TensorUnitShapiro

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F]

section Coordinates

variable (F) {n : ℕ} (B : Fin n → Type u) [∀ i, Field (B i)] [∀ i, Algebra F (B i)]

private def tensorCoordinates (R : Type u) [CommRing R] [Algebra F R] :
    ((∀ i, B i) ⊗[F] R) ≃ₐ[F] (∀ i, B i ⊗[F] R) :=
  (Algebra.TensorProduct.comm F (∀ i, B i) R).trans
    ((Algebra.TensorProduct.piRight F F R B).trans
      (AlgEquiv.piCongrRight fun i => Algebra.TensorProduct.comm F R (B i)))

private def unitCoordinates (R : Type u) [CommRing R] [Algebra F R] :
    ((∀ i, B i) ⊗[F] R)ˣ ≃* (∀ i, (B i ⊗[F] R)ˣ) :=
  (Units.mapEquiv (tensorCoordinates F B R).toMulEquiv).trans MulEquiv.piUnits

private theorem tensorCoordinates_map {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra F R] [Algebra F R'] (f : R →ₐ[F] R') (x : (∀ i, B i) ⊗[F] R) (i : Fin n) :
    tensorCoordinates F B R' (Algebra.TensorProduct.lTensor (S := ∀ i, B i) (∀ i, B i) f x) i =
      Algebra.TensorProduct.lTensor (S := B i) (B i) f (tensorCoordinates F B R x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b r => rfl
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

variable [∀ i, FiniteDimensional F (B i)]

/-- Projection to a field factor of the Weil restriction for a product algebra. -/
private def factorNat (i : Fin n) :
    WeilGm.functor (CommRingCat.of F) (∀ j, B j) ⟶ WeilGm.functor (CommRingCat.of F) (B i) where
  app R := GrpCat.ofHom ((Pi.evalMonoidHom _ i).comp (unitCoordinates F B R).toMonoidHom)
  naturality := by
    intro R R' f
    apply ConcreteCategory.hom_ext
    intro x
    exact Units.ext (tensorCoordinates_map F B f.hom x.val i)

private def factorMap (i : Fin n) : WeilGm.groupScheme (CommRingCat.of F) (∀ j, B j) ⟶ WeilGm.groupScheme (CommRingCat.of F) (B i) :=
  Corepresented.groupSchemeMap (WeilGm.corepresentableBy _ _) (WeilGm.corepresentableBy _ _)
    (factorNat F B i)

variable {F} {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  (e : Z.toGrp ≅ WeilGm.groupScheme (CommRingCat.of F) (∀ i, B i))

private def coordinates (L : Type u) [Field L] [Algebra F L] :
    affinePoints Z.toGrp (CommAlgCat.of F L) ≃* (∀ i, (B i ⊗[F] L)ˣ) :=
  (AffineWeil.ChartCombination.affinePointsIsoEquiv e (CommAlgCat.of F L)).trans
    ((WeilGm.affineUnitsEquiv (CommRingCat.of F) (∀ i, B i) (CommAlgCat.of F L)).trans (unitCoordinates F B L))

variable {L : Type u} [Field L] [Algebra F L]

private theorem coordinates_apply (x : affinePoints Z.toGrp (CommAlgCat.of F L)) (i : Fin n) :
    coordinates B e L x i = WeilGm.affineUnitsEquiv (CommRingCat.of F) (B i)
      (CommAlgCat.of F L) (x ≫ (e.hom ≫ factorMap F B i).hom.hom) := by
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact (Corepresented.groupSchemeMap_affinePoints (WeilGm.corepresentableBy _ _)
    (WeilGm.corepresentableBy _ _) (factorNat F B i) (x ≫ e.hom.hom.hom)).symm

private theorem coordinates_action (σ : Gal(L/F))
    (x : affinePoints Z.toGrp (CommAlgCat.of F L)) (i : Fin n) :
    coordinates B e L (σ • x) i = tensorAction F (B i) L σ (coordinates B e L x i) := by
  rw [coordinates_apply, coordinates_apply]
  change WeilGm.affineUnitsEquiv (CommRingCat.of F) (B i) (CommAlgCat.of F L)
    (((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ x) ≫ _) = _
  rw [Category.assoc, WeilGm.affineUnitsEquiv_naturality]
  rfl

end Coordinates

section Defect

variable [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]
  {G A : GroupScheme (Spec (CommRingCat.of F))}
  {m : A ⟶ G} (hm : IsCentralIsogeny m) {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  (j : kernel m ⟶ Z.toGrp)
  {ξ : Cocycle G (GaloisCocycle.cover F L)} (d : hm.GaloisLift ξ)

/-- The Shapiro calculation for a field applies separately to every
factor. The primitives recombine because the tensor coordinates are bijective. -/
private theorem defect_in_product (hξ : ξ.LocallyTrivial)
    {n : ℕ} (B : Fin n → Type u) [∀ i, Field (B i)] [∀ i, Algebra F (B i)]
    [∀ i, FiniteDimensional F (B i)] [∀ i, NumberField (B i)]
    [∀ i, Algebra (B i) L] [∀ i, IsScalarTower F (B i) L]
    (e : Z.toGrp ≅ WeilGm.groupScheme (CommRingCat.of F) (∀ i, B i)) :
    IsMulCoboundary₂ (fun p => (d.defect p ≫ j.hom.hom :
      affinePoints Z.toGrp (CommAlgCat.of F L))) := by
  let q (i : Fin n) := j ≫ e.hom ≫ factorMap F B i
  have h (i : Fin n) := hm.exists_tensorPrimitive_of_obstruction_eq_zero (q i) d
    (hm.kernelTensorObstruction_eq_zero (q i) d hξ)
  choose a ha using h
  let b (σ : Gal(L/F)) := (coordinates B e L).symm (fun i => a i σ)
  have hb (σ : Gal(L/F)) : coordinates B e L (b σ) = fun i => a i σ :=
    MulEquiv.apply_symm_apply _ _
  refine ⟨b, fun σ τ => ?_⟩
  apply (coordinates B e L).injective
  funext i
  rw [map_mul, map_div, Pi.mul_apply, Pi.div_apply, coordinates_action, hb, hb, hb,
    coordinates_apply, Category.assoc]
  exact ha i σ τ

/-- If the finite Galois cover splits the induced torus, the image in that
torus of any central defect of a locally trivial cocycle is a coboundary. -/
theorem induced_defect (hξ : ξ.LocallyTrivial) (hZ : IsInducedTorus Z)
    (hs : IsSplitTorus (GaloisPointComparison.baseChanged F L Z.toGrp)) :
    IsMulCoboundary₂ (fun p => (d.defect p ≫ j.hom.hom :
      affinePoints Z.toGrp (CommAlgCat.of F L))) := by
  obtain ⟨n, M, ⟨e⟩⟩ := inducedTorusWeilDecomposition F L Z hs hZ
  let : ∀ i, NumberField (M i) := fun i => NumberField.of_module_finite F (M i)
  exact defect_in_product hm j d hξ (fun i => (M i : Type u)) (GroupScheme.CommGroupScheme.toGrpIso e)

end Defect

end Langlands.Stabilization.TwistedElliptic.HasseFinite
