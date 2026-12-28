import Langlands.Stabilization.TwistedElliptic.ClassVanishing
import Langlands.Stabilization.TwistedElliptic.IdeleClassEvaluation
import Langlands.Stabilization.TwistedElliptic.FundamentalTateProof

/-! # Adelic classes of a finite level as idele classes tensor cocharacters -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct NumberField.AdeleRing CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global
open Langlands.Tate (IntegralScalar)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A multiplicative equivalence onto the units of a commutative ring, as a linear equivalence
of the additive groups. -/
def unitsLinearEquiv {M A : Type u} [CommGroup M] [CommRing A] (f : M ≃* Aˣ) :
    Additive M ≃ₗ[ULift.{u} ℤ] Additive Aˣ :=
  f.toAdditive.toIntLinearEquiv.restrictScalars (ULift.{u} ℤ)

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))
  (E : IntermediateField F (AlgebraicClosure F)) [NumberField E]

section Maps

/-- The projection of ideles onto the idele class representation. -/
def classProj : Additive (Ideles E) →ₗ[ULift.{u} ℤ] relativeIdeleClassRepresentation F E where
  toFun b := Additive.ofMul (QuotientGroup.mk (Additive.toMul b) : IdeleClassGroup (𝓞 E) E)
  map_add' _ _ := rfl
  map_smul' r b :=
    map_zsmul (QuotientGroup.mk' (NumberField.IdeleGroup.principalSubgroup (𝓞 E) E)).toAdditive
      r.down b

omit [NumberField F] in
theorem classProj_apply (b : Ideles E) :
    classProj E (Additive.ofMul b) =
      (Additive.ofMul (QuotientGroup.mk b : IdeleClassGroup (𝓞 E) E) :
        relativeIdeleClassRepresentation F E) := rfl

omit [NumberField F] in
theorem classProj_surjective : Function.Surjective (classProj E) := by
  intro c
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) c)
  exact ⟨Additive.ofMul b, congrArg Additive.ofMul hb⟩

/-- The embedding of principal ideles. -/
def principalLinear : Additive Eˣ →ₗ[ULift.{u} ℤ] Additive (Ideles E) :=
  (NumberField.IdeleGroup.unitEmbedding (𝓞 E) E).toAdditive.toIntLinearMap.restrictScalars
    (ULift.{u} ℤ)

omit [NumberField F] in
theorem classProj_comp_principal : classProj E ∘ₗ principalLinear E = 0 := by
  refine LinearMap.ext fun e => ?_
  exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).mpr ⟨Additive.toMul e, rfl⟩)

end Maps

section Kernel

/-- Ideles tensor cocharacters, evaluated as points of `U` over `E ⊗_F 𝔸_F`. -/
def idelePoints
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp) :
    Additive (Ideles E) ⊗[ULift.{u} ℤ]
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U) ≃ₗ[ULift.{u} ℤ]
        Additive (Lie.AffinePoints U.toGrp (E ⊗[F] 𝔸[F])) :=
  (TensorProduct.congr (unitsLinearEquiv (Units.mapEquiv
      (numberFieldAdeleTensorEquiv F E).symm.toRingEquiv.toMulEquiv))
    (LinearEquiv.refl (ULift.{u} ℤ) _)).trans (Coordinates.evalEquiv F E U (E ⊗[F] 𝔸[F]) hs)

theorem idelePoints_tmul
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (b : Ideles E)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    idelePoints U E hs (Additive.ofMul b ⊗ₜ[ULift.{u} ℤ] x) =
      Additive.ofMul (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) (E ⊗[F] 𝔸[F])
        (Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b)) := rfl

omit [NumberField E] in
theorem ofId_restrictScalars :
    (Algebra.ofId E (E ⊗[F] 𝔸[F])).restrictScalars F =
      (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] 𝔸[F]) :=
  AlgHom.ext fun _ => rfl

/-- Principal ideles tensor cocharacters evaluate to points over `E`. -/
theorem idelePoints_principal
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (z : Additive Eˣ ⊗[ULift.{u} ℤ]
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    idelePoints U E hs (LinearMap.rTensor _ (principalLinear E) z) =
      Additive.ofMul (Lie.affineMap U.toGrp
        (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] 𝔸[F])
        (Additive.toMul (Coordinates.evalEquiv F E U E hs z))) := by
  induction z using TensorProduct.inductionOn with
  | tmul e x =>
    obtain ⟨e, rfl⟩ : ∃ e' : Eˣ, Additive.ofMul e' = e := ⟨Additive.toMul e, rfl⟩
    have hu : Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom
        (IdeleGroup.unitEmbedding (𝓞 E) E e) =
        Units.map (Algebra.ofId E (E ⊗[F] 𝔸[F])).toMonoidHom e := by
      apply Units.ext
      exact (numberFieldAdeleTensorEquiv F E).symm.commutes (e : E)
    rw [LinearMap.rTensor_tmul]
    refine (idelePoints_tmul U E hs _ x).trans ?_
    rw [Coordinates.evalEquiv_tmul, toMul_ofMul]
    refine congrArg Additive.ofMul ?_
    refine (congrArg (WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x)
      (E ⊗[F] 𝔸[F])) hu).trans ?_
    rw [WeilGm.cocharacterValue_naturality, ofId_restrictScalars]
  | add z z' hz hz' =>
    rw [map_add (LinearMap.rTensor _ (principalLinear E)), map_add (idelePoints U E hs), hz, hz',
      map_add (Coordinates.evalEquiv F E U E hs), toMul_add, map_mul, ofMul_mul]

/-- On ideles, the evaluation map is the adelic class of the evaluated points. -/
theorem tensorValue_rTensor
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (w : Additive (Ideles E) ⊗[ULift.{u} ℤ]
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) :
    tensorValue U E hs (LinearMap.rTensor _ (classProj E) w) =
      Additive.ofMul (levelClass U E (Additive.toMul (idelePoints U E hs w))) := by
  induction w using TensorProduct.inductionOn with
  | tmul b x =>
    obtain ⟨b, rfl⟩ : ∃ b' : Ideles E, Additive.ofMul b' = b := ⟨Additive.toMul b, rfl⟩
    rw [LinearMap.rTensor_tmul, classProj_apply]
    refine (tensorValue_tmul U E hs b x).trans ?_
    rw [idelePoints_tmul, toMul_ofMul]
    rfl
  | add w w' hw hw' =>
    rw [map_add (LinearMap.rTensor _ (classProj E)), map_add (tensorValue U E hs), hw, hw',
      map_add (idelePoints U E hs), toMul_add, map_mul, ofMul_mul]

/-- For a torus split by `E`, the evaluation map `C_E ⊗ X_*(U_E) → Classes U` is injective. -/
theorem tensorValue_injective [IsAffine U.toGrp.X.left]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp) :
    Function.Injective (tensorValue U E hs) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  obtain ⟨w, rfl⟩ := LinearMap.rTensor_surjective _ (classProj_surjective E) v
  rw [tensorValue_rTensor] at hv
  obtain ⟨q, hq⟩ := (levelClass_eq_one_iff U E _).mp (congrArg Additive.toMul hv)
  obtain ⟨z, hz⟩ := (Coordinates.evalEquiv F E U E hs).surjective (Additive.ofMul q)
  have hw : w = LinearMap.rTensor _ (principalLinear E) z := by
    apply (idelePoints U E hs).injective
    rw [idelePoints_principal, hz, toMul_ofMul, hq, ofMul_toMul]
  have h0 : ∀ y, LinearMap.rTensor
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U)) (classProj E)
        (LinearMap.rTensor _ (principalLinear E) y) = 0 := fun y => by
    rw [← LinearMap.rTensor_comp_apply, classProj_comp_principal, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  rw [hw]
  exact h0 z

/-- Every adelic class of level `E` is a value of the evaluation map. -/
theorem levelClass_mem_range_tensorValue
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (p : Points U (E ⊗[F] 𝔸[F])) :
    Additive.ofMul (levelClass U E p) ∈ (tensorValue U E hs).range := by
  obtain ⟨w, hw⟩ := (idelePoints U E hs).surjective (Additive.ofMul p)
  refine ⟨LinearMap.rTensor _ (classProj E) w, ?_⟩
  rw [tensorValue_rTensor, hw, toMul_ofMul]

end Kernel

section Vanishing

/-- At a finite Galois level `L` splitting an anisotropic torus `U`, the classes of level `L` lie
in the image of an injective equivariant map from a representation of `Gal(L/F)` with vanishing
second cohomology, namely `C_L ⊗ X_*(U_L)`. -/
theorem exists_levelRepresentation [IsAffine U.toGrp.X.left] (hU : IsTorus U.toGrp)
    (ha : IsAnisotropic U.toGrp) (L : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp) :
    ∃ (V : Rep.{u} IntegralScalar.{u} (L ≃ₐ[F] L)) (Φ : V.V →+ Additive (Classes U)),
      Subsingleton (groupCohomology V 2) ∧ Function.Injective Φ ∧
      (∀ (σ : Gal F) (v : V.V), Φ (V.ρ (AlgEquiv.restrictNormalHom L σ) v) =
        Additive.ofMul (σ • (Φ v).toMul)) ∧
      ∀ p, Additive.ofMul (levelClass U L p) ∈ Φ.range := by
  have : NumberField L := NumberField.of_module_finite F L
  let : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
  have := TorusPointsTensorGalois.latticeRepresentation_free F L U hs
  refine ⟨relativeIdeleClassRepresentation F L ⊗
      TorusPointsTensorGalois.latticeRepresentation F L U,
    tensorValue U L hs, ?_, tensorValue_injective U L.toIntermediateField hs, fun σ v => ?_,
    fun p => levelClass_mem_range_tensorValue U L.toIntermediateField hs p⟩
  · exact tensor_h2_subsingleton _ _ _ (fundamentalTate F L)
      (latticeRepresentation_eq_zero_of_fixed U hU ha L.toIntermediateField hs)
  · exact tensorValue_rho U L hs _ σ (fun a => (AlgEquiv.restrictNormal_commutes σ L a).symm) v

/-- For an anisotropic torus over a number field, the adelic classes have vanishing second
continuous cohomology. -/
theorem vanishesTwo_classes (hU : IsTorus U.toGrp) (ha : IsAnisotropic U.toGrp) :
    CoeffComplex.VanishesTwo (Gal F) (Classes U) := by
  have := GroupScheme.SplittingAssembly.isAffine_of_isTorus U.toGrp hU
  have := locallyOfFiniteType_of_isTorus hU
  obtain ⟨L₀, hL₀⟩ := exists_finiteGalois_isSplitTorus U hU
  exact vanishesTwo_of_reps U L₀ fun L hL => exists_levelRepresentation U hU ha L (hL₀ L hL)

end Vanishing

end Langlands.Stabilization.TwistedElliptic.Adelic
