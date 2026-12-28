import Langlands.Stabilization.TwistedElliptic.TateImageExists
import Langlands.Stabilization.TwistedElliptic.TateCochainEnlargeProof
import Langlands.Endoscopy.Cover.FiniteFieldChange

/-! # The Tate–Nakayama image of a cocharacter is unique -/

noncomputable section

open _root_.CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global StarActionFiniteStage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

variable {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Two `TateImage` witnesses for the same cocharacter give the same class. -/
theorem tateImage_unique (ν : X U) (c c' : First U) (h : TateImage U ν c)
    (h' : TateImage U ν c') : c = c' := by
  classical
  obtain ⟨E₁, _, _, _, _, _, _, _, hs₁, x₁, a₁, b₁, hx₁ν, hx₁, ha₁, hb₁, z₁, hz₁, rfl, hz₁e⟩ := h
  obtain ⟨E₂, _, _, _, _, _, _, _, hs₂, x₂, a₂, b₂, hx₂ν, hx₂, ha₂, hb₂, z₂, hz₂, rfl, hz₂e⟩ := h'
  let φ₁ := IsScalarTower.toAlgHom F E₁ (AlgebraicClosure F)
  let φ₂ := IsScalarTower.toAlgHom F E₂ (AlgebraicClosure F)
  let L : IntermediateField F (AlgebraicClosure F) := φ₁.fieldRange ⊔ φ₂.fieldRange
  have : IsGalois F φ₁.fieldRange := IsGalois.of_algEquiv φ₁.equivFieldRange
  have : IsGalois F φ₂.fieldRange := IsGalois.of_algEquiv φ₂.equivFieldRange
  have : FiniteDimensional F φ₁.fieldRange := Module.Finite.equiv φ₁.equivFieldRange.toLinearEquiv
  have : FiniteDimensional F φ₂.fieldRange := Module.Finite.equiv φ₂.equivFieldRange.toLinearEquiv
  have : FiniteDimensional F L := inferInstance
  have : IsGalois F L := inferInstance
  have : NumberField L := NumberField.of_module_finite F L
  let ψ₁ : E₁ →ₐ[F] L := φ₁.codRestrict L.toSubalgebra
    (fun e => (le_sup_left : φ₁.fieldRange ≤ L) ⟨e, rfl⟩)
  let ψ₂ : E₂ →ₐ[F] L := φ₂.codRestrict L.toSubalgebra
    (fun e => (le_sup_right : φ₂.fieldRange ≤ L) ⟨e, rfl⟩)
  let : Algebra E₁ L := ψ₁.toRingHom.toAlgebra
  let : Algebra E₂ L := ψ₂.toRingHom.toAlgebra
  have : IsScalarTower F E₁ L := IsScalarTower.of_algebraMap_eq (fun r => (ψ₁.commutes r).symm)
  have : IsScalarTower F E₂ L := IsScalarTower.of_algebraMap_eq (fun r => (ψ₂.commutes r).symm)
  have : IsScalarTower E₁ L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq (fun e => rfl)
  have : IsScalarTower E₂ L (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq (fun e => rfl)
  have hsL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj U).toGrp :=
    IsSplitTorus.of_iso (groupTowerIsoOf (algebraBaseMap F E₁) (algebraBaseMap E₁ L)
      (algebraBaseMap F L) (Lie.algebraBaseMap_tower (k := F) (K := E₁) (L := L)) U.toGrp)
      (hs₁.baseChange (algebraBaseMap E₁ L))
  obtain ⟨aL, haL⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (K := F) (E := L)
    (fundamentalClasses F L)
  choose bL hbL using fun p => QuotientGroup.mk_surjective (aL p)
  obtain ⟨m₁, hm₁⟩ := tateCochainEnlarge U E₁ L hs₁ x₁ a₁ b₁ aL bL hx₁ ha₁ hb₁ haL hbL
  obtain ⟨m₂, hm₂⟩ := tateCochainEnlarge U E₂ L hs₂ x₂ a₂ b₂ aL bL hx₂ ha₂ hb₂ haL hbL
  have hxx : cocharacterLattice.towerExtension F E₁ L U x₁ =
      cocharacterLattice.towerExtension F E₂ L U x₂ := by
    apply (cocharacterLattice.towerExtension_bijective F L (AlgebraicClosure F) U hsL).1
    rw [Endoscopy.Cover.towerExtension_towerExtension F E₁ L (AlgebraicClosure F) U x₁,
      Endoscopy.Cover.towerExtension_towerExtension F E₂ L (AlgebraicClosure F) U x₂, hx₁ν, hx₂ν]
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨m₁ * m₂⁻¹, fun σ => ?_⟩
  have e := (hm₁ σ).symm.trans ((congrArg (fun y => tateCochain U L y bL (σ.restrictNormal L))
    hxx).trans (hm₂ σ))
  rw [hz₁e σ, hz₂e σ]
  set t₁ := tateCochain U E₁ x₁ b₁ (σ.restrictNormal E₁)
  set t₂ := tateCochain U E₂ x₂ b₂ (σ.restrictNormal E₂)
  have e' : -(Additive.ofMul m₁) + Additive.ofMul t₁ + Additive.ofMul (σ • m₁) =
      -(Additive.ofMul m₂) + Additive.ofMul t₂ + Additive.ofMul (σ • m₂) := by
    have := congrArg Additive.ofMul e
    simp only [ofMul_mul, ofMul_inv] at this
    exact this
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, smul_mul', smul_inv']
  rw [show Additive.ofMul t₂ = (-(Additive.ofMul m₂) + Additive.ofMul t₂ +
      Additive.ofMul (σ • m₂)) + Additive.ofMul m₂ - Additive.ofMul (σ • m₂) by abel, ← e']
  abel

end Langlands.Stabilization.TwistedElliptic.Adelic
