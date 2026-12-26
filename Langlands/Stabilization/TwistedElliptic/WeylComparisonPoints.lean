import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceSteps
import Langlands.Endoscopy.TransferFactor.TorusIsoTransport
import Langlands.Endoscopy.Weighted.TorusGaloisTransport
import Langlands.Geometry.Building.RootPointLieFieldExtension
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace GeometricRoot

variable {F : Type u} [Field F] {S U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "F̄" => AlgebraicClosure F

theorem ev_mul (χ : Ch S) (a b : Adelic.Points S F̄) : GeometricRoot.value χ (a * b) = GeometricRoot.value χ a * GeometricRoot.value χ b := by
  unfold GeometricRoot.value
  rw [map_mul]
  exact CocharacterDatum.characterValue_mul χ _ _

/-- Evaluation of a character as a homomorphism on geometric points. -/
def evHom (χ : Ch S) : Adelic.Points S F̄ →* F̄ˣ := MonoidHom.mk' (GeometricRoot.value χ) (ev_mul χ)

theorem ev_div (χ : Ch S) (a b : Adelic.Points S F̄) : GeometricRoot.value χ (a / b) = GeometricRoot.value χ a / GeometricRoot.value χ b :=
  map_div (evHom χ) a b

theorem ev_add (χ ψ : Ch S) (a : Adelic.Points S F̄) : GeometricRoot.value (χ + ψ) a = GeometricRoot.value χ a * GeometricRoot.value ψ a :=
  IndependentWeightProduct.characterValue_add χ ψ _

/-- Evaluation at a point as an additive map on the character lattice. -/
def evAdd (a : Adelic.Points S F̄) : Ch S →+ Additive F̄ˣ :=
  AddMonoidHom.mk' (fun χ => Additive.ofMul (GeometricRoot.value χ a)) (fun χ ψ => by rw [ev_add]; rfl)

theorem ev_zsmul (n : ℤ) (χ : Ch S) (a : Adelic.Points S F̄) : GeometricRoot.value (n • χ) a = GeometricRoot.value χ a ^ n :=
  congrArg Additive.toMul (map_zsmul (evAdd a) n χ)

theorem ev_sub (χ ψ : Ch S) (a : Adelic.Points S F̄) : GeometricRoot.value (χ - ψ) a = GeometricRoot.value χ a / GeometricRoot.value ψ a :=
  congrArg Additive.toMul (map_sub (evAdd a) χ ψ)

theorem ev_galois (σ : Gal F) (χ : Ch S) (a : Adelic.Points S F̄) :
    (GeometricRoot.value (characterLattice.galoisRepresentation F F̄ S σ χ) (σ • a) : F̄) = σ (GeometricRoot.value χ a : F̄) := by
  let f : F̄ →ₐ[F̄] Lie.GaloisTestAlgebra σ F̄ :=
    { toRingHom := σ.toAlgHom.toRingHom
      commutes' _ := rfl }
  have hp : Lie.galoisTestPoint F F̄ σ F̄ S.toGrp
      ((Lie.affineBaseChangeEquiv F F̄ S.toGrp F̄).symm (σ • a)) =
      Lie.affineMap (geometric S).toGrp f ((Lie.affineBaseChangeEquiv F F̄ S.toGrp F̄).symm a) := by
    apply (Lie.affineBaseChangeEquiv F F̄ S.toGrp (Lie.GaloisTestAlgebra σ F̄)).injective
    refine (Lie.affineBaseChangeEquiv_galoisTestPoint F F̄ σ F̄ S.toGrp _).trans ?_
    refine Eq.trans ?_ (Lie.affineBaseChangeEquiv_naturality F F̄ S.toGrp f _).symm
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl
  rw [GeometricRoot.value, Lie.characterValue_galoisRepresentation, hp, CoordinateWeights.characterValue_affineMap]
  rfl

theorem symm_geomEquiv (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : rationalPoints (overClosure G)) :
    (Lie.affineBaseChangeEquiv F F̄ G F̄).symm (geomEquiv G x) =
      GaloisPointComparison.rationalCoeffEquiv F̄ (overClosure G) x := by
  rw [MulEquiv.symm_apply_eq]
  exact (GaloisPointComparison.affineBaseChangeEquiv_rationalCoeffEquiv x).symm

theorem ev_atGeom (f : geometric S ⟶ geometric U) (χ : Ch U) (a : Adelic.Points S F̄) :
    GeometricRoot.value χ (TorusResolution.atGeom (CommGroupScheme.groupHom f) a) = GeometricRoot.value (f ≫ χ) a := by
  obtain ⟨y, rfl⟩ := (geomEquiv S.toGrp).surjective a
  unfold GeometricRoot.value TorusResolution.atGeom
  rw [MulEquiv.symm_apply_apply, symm_geomEquiv, symm_geomEquiv,
    GaloisPointComparison.rationalCoeffEquiv_map, affinePointsTarget_apply,
    Lie.characterValue_comp]

/-- A reflection formula: composing a character with `α ≫ ν` multiplies `α` by the pairing. -/
theorem comp_comp_eq_smul (α χ : Ch S) (ν : Adelic.X S) :
    (α ≫ ν) ≫ χ = latticePairing (geometric S) χ ν • α := by
  rw [Category.assoc, eq_gmEndEquiv_zsmul _ (ν ≫ χ), Preadditive.comp_zsmul, Category.comp_id]
  rfl

/-- Characters of a torus are determined by their values at geometric points. -/
theorem ev_injective (hS : IsTorus S.toGrp) {χ ψ : Ch S} (h : ∀ a, GeometricRoot.value χ a = GeometricRoot.value ψ a) :
    χ = ψ := by
  have : Smooth S.toGrp.X.hom := hS.smooth
  have : Smooth (geometric S).toGrp.X.hom := by
    change Smooth (CategoryTheory.Limits.pullback.snd S.toGrp.X.hom (toAlgebraicClosure F))
    infer_instance
  have : IsReduced (geometric S).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F̄ _
      (geometric S).toGrp.X.hom
  have : IsSeparated (Gm (Spec (CommRingCat.of F̄))).X.hom := by
    have : IsSeparated Gm.overSpecZ.{u}.hom := by
      change IsSeparated (Spec.map _)
      infer_instance
    change IsSeparated (Limits.pullback.snd _ (Gm.toSpecZ _))
    infer_instance
  change CommGroupScheme.groupHom χ = CommGroupScheme.groupHom ψ
  apply Grp.hom_ext
  apply Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed F̄
      (geometric S).toGrp.X)
  intro p
  have hp := h (geomEquiv S.toGrp p)
  unfold GeometricRoot.value at hp
  rw [symm_geomEquiv, Lie.characterValue_eq_globalUnits, Lie.characterValue_eq_globalUnits] at hp
  have h2 := (Gm.pointsEquiv _ _).injective (Units.map_injective
    (Scheme.ΓSpecIso (CommRingCat.of F̄)).commRingCatIsoToRingEquiv.injective hp)
  apply Over.OverMorphism.ext
  simpa using congrArg Over.Hom.left h2

theorem ev_smul (τ : Gal F) (ψ : Ch S) (x : Adelic.Points S F̄) :
    (GeometricRoot.value ψ (τ • x) : F̄) =
      τ (GeometricRoot.value (characterLattice.galoisRepresentation F F̄ S τ⁻¹ ψ) x : F̄) := by
  have h := ev_galois τ (characterLattice.galoisRepresentation F F̄ S τ⁻¹ ψ) x
  rwa [Representation.self_inv_apply] at h

/-- The automorphisms of the geometric points of `U` that act on characters through an
element of a group `W` of automorphisms of the character lattice. -/
def weylPoints (W : Subgroup (Ch U ≃ₗ[ℤ] Ch U)) :
    Subgroup (MulAut (Adelic.Points U F̄)) where
  carrier := {r | ∃ ω ∈ W, ∀ χ b, GeometricRoot.value χ (r b) = GeometricRoot.value (ω χ) b}
  one_mem' := ⟨1, W.one_mem, fun _ _ => rfl⟩
  mul_mem' := by
    rintro r₁ r₂ ⟨ω₁, h₁, e₁⟩ ⟨ω₂, h₂, e₂⟩
    refine ⟨ω₂ * ω₁, W.mul_mem h₂ h₁, fun χ b => ?_⟩
    change GeometricRoot.value χ (r₁ (r₂ b)) = GeometricRoot.value (ω₂ (ω₁ χ)) b
    rw [e₁, e₂]
  inv_mem' := by
    rintro r ⟨ω, h, e⟩
    refine ⟨ω⁻¹, W.inv_mem h, fun χ b => ?_⟩
    have h' := e (ω⁻¹ χ) (r⁻¹ b)
    rw [MulAut.apply_inv_self] at h'
    rw [h']
    exact congrArg (fun ψ => GeometricRoot.value ψ (r⁻¹ b)) (ω.apply_symm_apply χ).symm

/-- The reflection of a root-coroot pair of a root datum acts on characters through the
reflection of the datum. -/
theorem reflects_mem_weylPoints {J : Type*} (P : RootDatum J (Ch U) (Adelic.X U))
    (hP : P.toLinearMap = latticePairing (geometric U)) (c : J)
    {r : MulAut (Adelic.Points U F̄)} (hr : Reflects (P.root c, P.coroot c) r) :
    r ∈ weylPoints (P.weylGroup.map (RootPairing.Equiv.weightHom P)) := by
  refine ⟨P.reflection c, ⟨RootPairing.Equiv.reflection P c, P.reflection_mem_weylGroup c,
    RootPairing.Equiv.reflection_weightEquiv P c⟩, fun χ b => ?_⟩
  rw [hr, ev_div, ev_atGeom, comp_comp_eq_smul, ev_zsmul, RootPairing.reflection_apply, ev_sub,
    ev_zsmul]
  change _ = _ / _ ^ (P.toLinearMap χ (P.coroot c))
  rw [hP]

/-- If every pair of `R` is a root-coroot pair of the datum `P`, the Weyl group of `R` acts on
characters through the Weyl group of `P`. -/
theorem weyl_le_weylPoints {J : Type*} (P : RootDatum J (Ch U) (Adelic.X U))
    (hP : P.toLinearMap = latticePairing (geometric U)) (R : Pairs U)
    (hR : ∀ p ∈ R, ∃ c, (P.root c, P.coroot c) = p) :
    weyl R ≤ weylPoints (P.weylGroup.map (RootPairing.Equiv.weightHom P)) := by
  refine (Subgroup.closure_le _).2 ?_
  rintro r ⟨p, hp, hr⟩
  obtain ⟨c, rfl⟩ := hR p hp
  exact reflects_mem_weylPoints P hP c hr

/-- The Galois discrepancy of `w`, evaluated on characters. -/
theorem ev_discrepancy (w : Adelic.Points S F̄ ≃* Adelic.Points U F̄)
    (e : geometric S ≅ geometric U)
    (hw : ∀ a, TorusResolution.atGeom (CommGroupScheme.groupHom e.hom) a = w a) (σ : Gal F)
    (χ : Ch U) (b : Adelic.Points U F̄) :
    GeometricRoot.value χ (discrepancy w σ b) = GeometricRoot.value (characterLattice.galoisRepresentation F F̄ U σ
      (e.inv ≫ characterLattice.galoisRepresentation F F̄ S σ⁻¹ (e.hom ≫ χ))) b := by
  have hw' : ∀ ψ x, GeometricRoot.value ψ (w x) = GeometricRoot.value (e.hom ≫ ψ) x := fun ψ x => by rw [← hw, ev_atGeom]
  have hws : ∀ ψ z, GeometricRoot.value ψ (w.symm z) = GeometricRoot.value (e.inv ≫ ψ) z := fun ψ z => by
    obtain ⟨x, rfl⟩ := w.surjective z
    rw [w.symm_apply_apply, hw', e.hom_inv_id_assoc]
  have hd : discrepancy w σ b = w (σ • w.symm (σ⁻¹ • b)) := by
    simp [discrepancy]
  apply Units.ext
  rw [hd, hw', ev_smul, hws, ev_smul, inv_inv, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

end GeometricRoot

end Langlands.Stabilization.TwistedElliptic
