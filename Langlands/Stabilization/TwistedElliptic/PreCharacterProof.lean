import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.PreCharacter
import Langlands.Stabilization.TwistedElliptic.LevelTensor
import Langlands.Stabilization.TwistedElliptic.TateImageMap
import Langlands.Stabilization.TwistedElliptic.TateCochainEnlargeProof
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.Endoscopy.Cover.FiniteFieldChange
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary

/-! # Vanishing in degree two and naturality of the normalized adelic Tate map -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Adelic

open NumberField Global ClassFieldTheory.Global

variable {F : Type u} [Field F] [NumberField F]

/-- A witness of `TateImage U ν c` at a finite Galois splitting field `E` of `U` gives a
witness of the same data at every finite Galois extension `E'` of `F` containing `E`. -/
theorem tateImage_witness_enlarge {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hU : IsTorus U.toGrp) {ν : X U} {c : First U}
    (E : Type u) [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
    [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E] [Fintype Gal(E/F)]
    (E' : Type u) [Field E'] [NumberField E'] [Algebra F E'] [Algebra E' (AlgebraicClosure F)]
    [IsScalarTower F E' (AlgebraicClosure F)] [IsGalois F E'] [Fintype Gal(E'/F)]
    [Algebra E E'] [IsScalarTower F E E'] [IsScalarTower E E' (AlgebraicClosure F)]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (a : RelativeIdeleCocycle F E) (b : Gal(E/F) × Gal(E/F) → Ideles E)
    (hx : cocharacterLattice.towerExtension F E (AlgebraicClosure F) U x = ν)
    (hnorm : (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E U g x) = 0)
    (ha : a.cohomologyClass = fundamentalClasses F E)
    (hb : ∀ p, QuotientGroup.mk (b p) = a p)
    (z : Cocycle (Gal F) (Classes U)) (hz : IsLocallyConstant z.val) (hzc : lcClass z hz = c)
    (hzv : ∀ σ, z.val σ = tateCochain U E x b (σ.restrictNormal E)) :
    ∃ (x' : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E')).obj U))
      (a' : RelativeIdeleCocycle F E') (b' : Gal(E'/F) × Gal(E'/F) → Ideles E'),
      cocharacterLattice.towerExtension F E' (AlgebraicClosure F) U x' = ν ∧
      (∑ g : Gal(E'/F), cocharacterLattice.galoisRepresentation F E' U g x') = 0 ∧
      a'.cohomologyClass = fundamentalClasses F E' ∧ (∀ p, QuotientGroup.mk (b' p) = a' p) ∧
      ∃ (z' : Cocycle (Gal F) (Classes U)) (hz' : IsLocallyConstant z'.val),
        lcClass z' hz' = c ∧ ∀ σ, z'.val σ = tateCochain U E' x' b' (σ.restrictNormal E') := by
  obtain ⟨a', ha'⟩ :=
    RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := E') (fundamentalClasses F E')
  choose b' hb' using fun p => QuotientGroup.mk_surjective (a' p)
  obtain ⟨m, hm⟩ := tateCochainEnlarge U E E' hs x a b a' b' hnorm ha hb ha' hb'
  let z' : Cocycle (Gal F) (Classes U) := ⟨fun σ => m⁻¹ * z.val σ * σ • m, fun σ τ => by
    simp only [z.property, smul_mul', smul_inv', mul_smul]
    group⟩
  have hz' : IsLocallyConstant z'.val :=
    ((IsLocallyConstant.const m⁻¹).mul hz).mul (AdelicCoefficient.isLocallyConstant_classes U hU m)
  refine ⟨cocharacterLattice.towerExtension F E E' U x, a', b', ?_, ?_, ha', hb', z', hz', ?_,
    fun σ => ?_⟩
  · rw [Langlands.Endoscopy.Cover.towerExtension_towerExtension, hx]
  · have hsplit : ∀ g : Gal(E'/F), cocharacterLattice.galoisRepresentation F E' U g
          (cocharacterLattice.towerExtension F E E' U x) =
        cocharacterLattice.towerExtension F E E' U
          (cocharacterLattice.galoisRepresentation F E U (AlgEquiv.restrictNormalHom E g) x) :=
      fun g => (cocharacterLattice.towerExtension_galois F E E' U hs _ g
        (fun y => (AlgEquiv.restrictNormal_commutes g E y).symm) x).symm
    classical
    have h0 := Tate.NormZeroInflation.sum_comp_fibre (AlgEquiv.restrictNormalHom E)
      (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := E) (E := E'))
      (fun h => cocharacterLattice.galoisRepresentation F E U h x)
    rw [Finset.sum_congr rfl fun g _ => hsplit g, ← map_sum, h0, hnorm, smul_zero, map_zero]
  · rw [← hzc]
    exact Subtype.ext (Quotient.sound (s := TwistedConjugacy.cohomologySetoid (Gal F) (Classes U))
      (a := z) (b := z') ⟨m, fun σ => rfl⟩).symm
  · change m⁻¹ * z.val σ * σ • m = _
    rw [hzv, hm]

end Adelic

/-- For anisotropic tori over number fields, the adelic classes have vanishing second
continuous cohomology, and the normalized adelic Tate map is natural in homomorphisms of
anisotropic tori. -/
theorem preCharacter : PreCharacterStatement.{u} := by
  intro F _ _ U hU ha
  refine ⟨Adelic.vanishesTwo_classes U hU ha, fun V f hV _ ν c hc => ?_⟩
  obtain ⟨E, _, _, _, _, _, _, _, hs, x, a, b, hx, hnorm, hab, hb, z, hz, hzc, hzv⟩ := hc
  obtain ⟨L₀, hL₀⟩ := exists_finiteGalois_isSplitTorus V hV
  let φ : E →ₐ[F] AlgebraicClosure F := IsScalarTower.toAlgHom F E (AlgebraicClosure F)
  have : FiniteDimensional F φ.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField φ).toLinearEquiv
  have : IsGalois F φ.fieldRange := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField φ)
  let L : FiniteGaloisIntermediateField F (AlgebraicClosure F) := L₀ ⊔ ⟨φ.fieldRange⟩
  have hle : φ.fieldRange ≤ L.toIntermediateField :=
    (le_sup_right : (⟨φ.fieldRange⟩ : FiniteGaloisIntermediateField F (AlgebraicClosure F)) ≤ L)
  let ψ : E →ₐ[F] L := (IntermediateField.inclusion hle).comp
    (AlgEquiv.ofInjectiveField φ).toAlgHom
  have : NumberField L := NumberField.of_module_finite F L
  let : Fintype Gal(L/F) := Fintype.ofFinite _
  let : Algebra E L := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun r => (ψ.commutes r).symm
  have : IsScalarTower E L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨x', a', b', hx', hnorm', ha', hb', z', hz', hzc', hzv'⟩ :=
    Adelic.tateImage_witness_enlarge hU E L hs x a b hx hnorm hab hb z hz hzc hzv
  exact Adelic.tateImage_map_of_isSplitTorus f L (hL₀ L le_sup_left) x' a' b' hx' hnorm' ha' hb'
    z' hz' hzc' hzv'

end Langlands.Stabilization.TwistedElliptic
