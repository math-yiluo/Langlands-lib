import Langlands.Stabilization.TwistedElliptic.ApproximationScalars
import Langlands.Stabilization.TwistedElliptic.SpecialObstructionInputs
import Langlands.Stabilization.TwistedElliptic.ClassLevels
import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Global.HeckeNormPowerGaloisInvariance
import Langlands.GroupScheme.Torus.RealTorusPoints
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.GroupScheme.Torus.CentralRigidityReduction

/-! # Character coordinates for the relative adelic complex at a splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite NumberField
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Approximation

open GroupScheme Adelic Global Arch

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]
  (U : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "bc" => CommGroupScheme.baseChange (algebraBaseMap F E)

abbrev Split := IsSplitTorus ((bc).obj U).toGrp

def lattice : Coeff (E ≃ₐ[F] E) where
  V := Multiplicative (characterLattice ((bc).obj U))
  act := {
    toFun s := (characterLattice.galoisRepresentation F E U s).toAddMonoidHom.toMultiplicative
    map_one' := by apply MonoidHom.ext; intro χ; simp; rfl
    map_mul' := by intros; apply MonoidHom.ext; intro χ; simp; rfl }

theorem lattice_free (hu : Split E U) : Module.Free ℤ (Additive (lattice E U).V) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite hu).1

variable {U} {V : CommGroupScheme (Spec (CommRingCat.of F))}

def restrict (f : U.toGrp ⟶ V.toGrp) : Arrow (lattice E V) (lattice E U) where
  toMonoidHom := (characterLattice.pullback
    ((bc).map (show U ⟶ V from Additive.ofMul f))).toAddMonoidHom.toMultiplicative
  comm s χ := congrArg Multiplicative.ofAdd
    (characterLattice.galoisRepresentation_naturality F E (show U ⟶ V from Additive.ofMul f)
      s χ.toAdd).symm

theorem restrict_inj (f : U.toGrp ⟶ V.toGrp) (h : Surjective f.hom.hom.left) (hv : Split E V) :
    Function.Injective (restrict E f).toMonoidHom := by
  let q : U ⟶ V := Additive.ofMul f
  have : IsIntegral ((bc).obj V).X.left := hv.isIntegral
  have : Surjective (CommGroupScheme.hom ((bc).map q)) :=
    MorphismProperty.overPullbackMap (P := @Surjective) (algebraBaseMap F E) f.hom.hom h
  intro x y e
  exact Multiplicative.toAdd.injective
    (TorusSurjectionIsogenySection.pullback_injective_of_surjective ((bc).map q)
      (Multiplicative.ofAdd.injective e))

section Coordinates

variable (U) (B : Type u) [CommRing B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]

/-- Character evaluations on a test algebra over the splitting field. -/
def coord : Points U B →* ((lattice E U).V →* Bˣ) where
  toFun x := SplitCharacterPoint.valueHom ((Lie.affineBaseChangeEquiv F E U.toGrp B).symm x)
  map_one' := by
    rw [map_one]
    apply MonoidHom.ext
    intro χ
    exact CocharacterDatum.characterValue_one χ.toAdd
  map_mul' x y := by
    rw [map_mul]
    apply MonoidHom.ext
    intro χ
    exact CocharacterDatum.characterValue_mul χ.toAdd _ _

theorem coord_apply (x : Points U B) (χ : (lattice E U).V) :
    coord E U B x χ = Lie.characterValue χ.toAdd ((Lie.affineBaseChangeEquiv F E U.toGrp B).symm x) :=
  rfl

theorem coord_bijective (hu : Split E U) : Function.Bijective (coord E U B) := by
  constructor
  · intro x y h
    apply (Lie.affineBaseChangeEquiv F E U.toGrp B).symm.injective
    exact SplitCharacterPoint.ext_of_isSplitTorus hu fun χ =>
      DFunLike.congr_fun h (Multiplicative.ofAdd χ)
  intro p
  let A := (algSpec (CommRingCat.of E)).obj (op (CommAlgCat.of E B))
  let g := (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
  let pΓ : Multiplicative (characterLattice ((bc).obj U)) →* (Γ(A.left, ⊤))ˣ :=
    (Units.map g.toMonoidHom).comp p
  let q : Points ((bc).obj U) B := (characterLattice.pointCharactersEquiv ((bc).obj U) hu A).symm pΓ
  refine ⟨Lie.affineBaseChangeEquiv F E U.toGrp B q, ?_⟩
  apply MonoidHom.ext
  intro χ
  rw [coord_apply, MulEquiv.symm_apply_apply, Lie.characterValue_eq_globalUnits]
  change Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toMonoidHom
    (characterLattice.pointCharactersEquiv ((bc).obj U) hu A q χ) = p χ
  rw [show characterLattice.pointCharactersEquiv ((bc).obj U) hu A q = pΓ from MulEquiv.apply_symm_apply _ _]
  apply Units.ext
  change ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom).hom (p χ : B) = (p χ : B)
  rw [Iso.inv_hom_id]; rfl

variable {B}

theorem coord_natural {C : Type u} [CommRing C] [Algebra F C] [Algebra E C] [IsScalarTower F E C]
    (f : B →ₐ[E] C) (x : Points U B) (χ : (lattice E U).V) :
    coord E U C (Lie.affineMap U.toGrp (f.restrictScalars F) x) χ =
      Units.map f.toMonoidHom (coord E U B x χ) := by
  obtain ⟨p, rfl⟩ := (Lie.affineBaseChangeEquiv F E U.toGrp B).surjective x
  rw [← Lie.affineBaseChangeEquiv_naturality, coord_apply, coord_apply,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact CocharacterDatum.characterValue_affineMap (Z := (bc).obj U) χ.toAdd f p

variable {U}

theorem coord_map (f : U.toGrp ⟶ V.toGrp) (x : Points U B) (χ : (lattice E V).V) :
    coord E V B (x ≫ f.hom.hom) χ = coord E U B x ((restrict E f).toMonoidHom χ) := by
  let q : U ⟶ V := Additive.ofMul f
  rw [coord_apply, coord_apply]
  change _ = Lie.characterValue ((bc).map q ≫ χ.toAdd) _
  rw [Lie.characterValue_comp]
  congr 1
  apply (Lie.affineBaseChangeEquiv F E V.toGrp B).injective
  rw [MulEquiv.apply_symm_apply]
  rw [show CommGroupScheme.groupHom ((bc).map q) = (GroupScheme.baseChange (algebraBaseMap F E)).map f
    from rfl, affineBaseChangeEquiv_comp_baseChange, MulEquiv.apply_symm_apply]

variable (U)

/-- Evaluation after a semilinear change of coordinates twists the character
by the inverse field automorphism. -/
theorem coord_semilinear (s : E ≃ₐ[F] E) (f : Lie.GaloisTestAlgebra s⁻¹ B →ₐ[E] B)
    (x : Points U B) (χ : (lattice E U).V) :
    (coord E U B (Lie.affineMap U.toGrp (f.restrictScalars F) x) χ : B) =
      f (coord E U B x ((lattice E U).act s⁻¹ χ) : B) := by
  let p := (Lie.affineBaseChangeEquiv F E U.toGrp B).symm x
  let q := Lie.galoisTestPoint F E s⁻¹ B U.toGrp p
  have e : (Lie.affineBaseChangeEquiv F E U.toGrp B).symm
      (Lie.affineMap U.toGrp (f.restrictScalars F) x) = Lie.affineMap
        ((GroupScheme.baseChange (algebraBaseMap F E)).obj U.toGrp) f q := by
    apply (Lie.affineBaseChangeEquiv F E U.toGrp B).injective
    unfold q p
    rw [MulEquiv.apply_symm_apply, Lie.affineBaseChangeEquiv_naturality,
      Lie.affineBaseChangeEquiv_galoisTestPoint, MulEquiv.apply_symm_apply]
  rw [coord_apply, coord_apply, e]
  erw [CocharacterDatum.characterValue_affineMap (Z := (bc).obj U) χ.toAdd f q]
  exact congrArg (fun z : (Lie.GaloisTestAlgebra s⁻¹ B)ˣ => f (z : Lie.GaloisTestAlgebra s⁻¹ B))
    (Lie.characterValue_galoisRepresentation F E s⁻¹ B U χ.toAdd p).symm

end Coordinates

section Adeles

variable [NumberField F] [NumberField E] (U)

local notation "R" => E ⊗[F] 𝔸[F]

def ideleCoord : Points U R →* Pt (lattice E U) (ideles F E) where
  toFun x := (Units.map (numberFieldAdeleTensorEquiv F E).toAlgHom.toMonoidHom).comp (coord E U R x)
  map_one' := by apply MonoidHom.ext; intro χ; simp; rfl
  map_mul' := by intros; apply MonoidHom.ext; intro χ; simp

theorem ideleCoord_bijective (hu : Split E U) : Function.Bijective (ideleCoord E U) := by
  let e := numberFieldAdeleTensorEquiv F E
  let g := Units.map e.symm.toAlgHom.toMonoidHom
  have h (x : Points U R) : g.comp (ideleCoord E U x) = coord E U R x := by
    apply MonoidHom.ext
    intro χ
    exact Units.ext (e.symm_apply_apply _)
  constructor
  · intro x y he
    apply (coord_bijective E U R hu).1
    rw [← h, ← h, he]
  · intro p
    obtain ⟨x,hx⟩ := (coord_bijective E U R hu).2 (g.comp p)
    refine ⟨x, ?_⟩
    apply MonoidHom.ext
    intro χ
    unfold ideleCoord
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, hx]
    exact Units.ext (e.apply_symm_apply _)

private def twist (s : E ≃ₐ[F] E) : Lie.GaloisTestAlgebra s⁻¹ R →ₐ[E] R where
  toRingHom := (TensorGaloisPoint.coefficientConjugate F E 𝔸[F] s).toRingHom
  commutes' x := by
    change TensorGaloisPoint.coefficientConjugate F E 𝔸[F] s (algebraMap E R (s⁻¹ x)) = _
    simp [TensorGaloisPoint.coefficientConjugate, Algebra.TensorProduct.algebraMap_apply]

theorem ideleCoord_action (s : E ≃ₐ[F] E) (x : Points U R) :
    ideleCoord E U (TensorGaloisPoint.conjugate F E 𝔸[F] U.toGrp s x) =
      ((lattice E U).points (ideles F E)).act s (ideleCoord E U x) := by
  apply MonoidHom.ext
  intro χ
  apply Units.ext
  let e := numberFieldAdeleTensorEquiv F E
  change e (coord E U R (Lie.affineMap U.toGrp ((twist E s).restrictScalars F) x) χ : R) =
    AdelicFunctoriality.adeleEquiv s.toRingEquiv
      (e (coord E U R x ((lattice E U).act s⁻¹ χ) : R))
  rw [coord_semilinear E U s (twist E s), ← AdeleGalois.ringEquiv_eq_adeleEquiv]
  generalize (coord E U R x ((lattice E U).act s⁻¹ χ) : R) = t
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact (AdeleGalois.ringEquiv_tensor s a b).symm
  | add a b ha hb => simp only [map_add, ha, hb]

theorem ideleCoord_diag (x : Points U E) :
    ideleCoord E U (Lie.affineMap U.toGrp (Algebra.TensorProduct.includeLeft : E →ₐ[F] R) x) =
      (principal F E).toMonoidHom.comp (coord E U E x) := by
  apply MonoidHom.ext
  intro χ
  let f := Algebra.ofId E R
  change Units.map (numberFieldAdeleTensorEquiv F E).toAlgHom.toMonoidHom
    (coord E U R (Lie.affineMap U.toGrp (f.restrictScalars F) x) χ) = _
  rw [coord_natural]
  exact Units.ext ((numberFieldAdeleTensorEquiv F E).commutes _)

variable {U}

theorem ideleCoord_map (f : U.toGrp ⟶ V.toGrp) (x : Points U R) :
    ideleCoord E V (x ≫ f.hom.hom) =
    ((restrict E f).pull (ideles F E)).toMonoidHom (ideleCoord E U x) := by
  apply MonoidHom.ext
  intro χ
  exact congrArg (Units.map (numberFieldAdeleTensorEquiv F E).toAlgHom.toMonoidHom)
    (coord_map E f x χ)

end Adeles

section Resolution

variable {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i)

structure Splits : Prop where
  A : Split E R.Ssc
  B : Split E R.Tsc
  C : Split E R.V
  T : Split E R.T

def diagram (h : Splits E R) : Diagram (E ≃ₐ[F] E) where
  A := lattice E R.Ssc
  B := lattice E R.Tsc
  C := lattice E R.V
  T := lattice E R.T
  f := restrict E R.f
  g := restrict E (R.r ≫ R.v)
  v := restrict E R.v
  inj := restrict_inj E R.v R.quotient.2.1 h.C
  zero χ := by
    let a : R.Ssc ⟶ R.Tsc := Additive.ofMul R.f
    let b : R.Tsc ⟶ R.V := Additive.ofMul (R.r ≫ R.v)
    have he : R.f ≫ R.r ≫ R.v = 0 := by
      apply (CentralRigidity.hom_eq_one_iff_eq_zero _).mp
      have eq := R.complex _ (𝟙 _)
      simp only [Category.id_comp] at eq
      exact eq
    have hz : (bc).map (a ≫ b) = 0 := congrArg Additive.ofMul
      ((congrArg (GroupScheme.baseChange (algebraBaseMap F E)).map he).trans
        (CentralRigidity.baseChange_map_zero _))
    change Multiplicative.ofAdd ((bc).map a ≫ (bc).map b ≫ χ.toAdd) = _
    rw [← Category.assoc, ← Functor.map_comp, hz, Limits.zero_comp]
    rfl

theorem diagram_free (h : Splits E R) : (diagram E R h).Free :=
  ⟨lattice_free E R.Ssc h.A, lattice_free E R.Tsc h.B, lattice_free E R.V h.C⟩

end Resolution
end Langlands.Stabilization.TwistedElliptic.Approximation
