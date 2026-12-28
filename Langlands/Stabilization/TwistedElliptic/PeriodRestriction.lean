import Langlands.Stabilization.TwistedElliptic.PeriodKernel
import Langlands.Stabilization.TwistedElliptic.PeriodElliptic

/-! # Restriction to rational characters of the fixed subgroup of the marked torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic GeometricRoot MarkedCharacters Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

local notation "K" => AlgebraicClosure F

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- The character obtained by restricting a form with Galois-translated
argument is the inverse translate of the restricted character. -/
theorem geometricRestriction_galois (σ : K ≃ₐ[F] K) (φ : Module.Dual ℤ (Adelic.X T.R.T)) :
    T.geometricRestriction (φ.comp (geometricAction F T.R.T σ)) =
      characterLattice.galoisRepresentation F K T.fixedPart σ⁻¹ (T.geometricRestriction φ) := by
  let e := characterFormEquiv T.R.maxT.1
  let c := e.symm φ
  have he : e.symm (φ.comp (geometricAction F T.R.T σ)) =
      characterLattice.galoisRepresentation F K T.R.T σ⁻¹ c := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    have h := latticePairing_galoisRepresentation_right F K T.R.T σ c x
    exact (DFunLike.congr_fun (e.apply_symm_apply φ).symm _).trans h
  let i := (CommGroupScheme.baseChange (algebraBaseMap F K)).map T.fixedPartι
  change i ≫ e.symm (φ.comp (geometricAction F T.R.T σ)) =
    characterLattice.galoisRepresentation F K T.fixedPart σ⁻¹ (i ≫ c)
  rw [he]
  exact (characterLattice.galoisRepresentation_precompose F K T.fixedPartι σ⁻¹ c).symm

theorem geometricRestriction_invariant (φ : Module.Dual ℤ (Adelic.X T.R.T)) :
    T.geometricRestriction φ ∈ (characterLattice.galoisRepresentation F K T.fixedPart).invariants ↔
      T.integralClass φ ∈ T.fixedPeriods := by
  rw [T.integralClass_fixed]
  have h (σ : K ≃ₐ[F] K) :
      characterLattice.galoisRepresentation F K T.fixedPart σ⁻¹ (T.geometricRestriction φ) =
        T.geometricRestriction φ ↔
      ∃ ψ : Module.Dual ℤ (Adelic.X T.R.V), ψ.comp (cocharacterMap T.R.v).toLinearMap =
        φ.comp (geometricAction F T.R.T σ) - φ := by
    rw [← T.geometricRestriction_galois, ← sub_eq_zero, ← map_sub,
      T.geometricRestriction_zero, T.integralClass_zero]
  constructor
  · exact fun hf σ => (h σ).mp (hf σ⁻¹)
  · intro hf σ
    simpa only [inv_inv] using (h σ⁻¹).mpr (hf σ⁻¹)

/-- Galois descent of characters of the affine scheme kernel. -/
def fixedPartCharacters : rationalCharacters T.fixedPart.toGrp ≃+
    (characterLattice.galoisRepresentation F K T.fixedPart).invariants :=
  let _ := T.fixedPart_affine
  (rationalCharacters.equivCharacterLattice T.fixedPart).trans
    (LinearEquiv.ofBijective (characterLattice.baseChangeToInvariants F K T.fixedPart)
      (galoisInvariantLattices F K T.fixedPart).1).toAddEquiv

theorem fixedPartCharacters_val (χ : rationalCharacters T.fixedPart.toGrp) :
    (T.fixedPartCharacters χ).val = absolute T.fixedPart χ := rfl

end EndoscopicTorus

namespace MatrixPairing

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {G H : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {T : EndoscopicTorus L} (P : MatrixPairing T H U)

/-- Restrict each form to the full kernel and descend the resulting character. -/
def restrictFixedForm : P.characterForms →+ rationalCharacters T.fixedPart.toGrp :=
  T.fixedPartCharacters.symm.toAddMonoidHom.comp
    ((T.geometricRestriction.comp P.characterForms.subtype).codRestrict
      (characterLattice.galoisRepresentation F K T.fixedPart).invariants.toAddSubgroup
      fun φ => (T.geometricRestriction_invariant φ.val).mpr φ.property.1)

theorem restrictFixedForm_val (φ : P.characterForms) :
    (T.fixedPartCharacters (P.restrictFixedForm φ)).val = T.geometricRestriction φ.val := by
  exact congrArg Subtype.val (T.fixedPartCharacters.apply_symm_apply
    ⟨_, (T.geometricRestriction_invariant φ.val).mpr φ.property.1⟩)

theorem restrictFixedForm_zero (φ : P.characterForms) :
    P.restrictFixedForm φ = 0 ↔ ∃ ψ : Module.Dual ℤ (Adelic.X T.R.V),
      ψ.comp (cocharacterMap T.R.v).toLinearMap = φ.val := by
  rw [← T.fixedPartCharacters.injective.eq_iff, map_zero, ← Subtype.val_injective.eq_iff,
    P.restrictFixedForm_val]
  exact (T.geometricRestriction_zero φ.val).trans (T.integralClass_zero φ.val)

variable (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G)

/-- Restrict a split form by first transporting the ambient character to
the quasi-split group, then pulling back along the two inclusions. -/
theorem restrictFixedForm_split (hx : Extends L.quasiSplit.isConnectedReductive T.R.t)
    (χ : rationalCharacters G) :
    P.restrictFixedForm (P.splitForm ((P.pairing D hG hx).lattice χ)) =
      characterRestrict (CommGroupScheme.groupHom T.fixedPartι ≫ T.R.t) (innerEquiv D hG χ) := by
  apply T.fixedPartCharacters.injective
  apply Subtype.ext
  rw [P.restrictFixedForm_val, T.fixedPartCharacters_val, characterRestrict_comp,
    AddMonoidHom.comp_apply, absolute_restrict]
  let c := absolute T.R.T (characterRestrict T.R.t (innerEquiv D hG χ))
  let e := characterFormEquiv T.R.maxT.1
  change geomTorusMap (CommGroupScheme.groupHom T.fixedPartι) ≫ e.symm (e c) = _
  rw [LinearEquiv.symm_apply_apply]

variable {A : EllipticEndoscopy L} (Q : MatrixPairing A.E.torus A.M.group U)
  (hx : Extends L.quasiSplit.isConnectedReductive A.E.torus.R.t)

include D hG hx in
theorem restrictFixedForm_surjective : Function.Surjective Q.restrictFixedForm := by
  intro χ
  obtain ⟨φ,hφ⟩ := A.E.torus.geometricRestriction_surjective (A.E.torus.fixedPartCharacters χ).val
  have hm : φ ∈ Q.characterForms := by
    rw [Q.mem_characterForms_iff_fixed D hG hx, ← A.E.torus.geometricRestriction_invariant, hφ]
    exact (A.E.torus.fixedPartCharacters χ).property
  exact ⟨⟨φ,hm⟩, A.E.torus.fixedPartCharacters.injective
    (Subtype.ext ((Q.restrictFixedForm_val ⟨φ,hm⟩).trans hφ))⟩

/-- Construct the restriction input for the period diagrams from a compatible
identification of the rational characters of the two subgroups. -/
def formRestrictionOfEquiv (p : EllipticPoint hG θ)
    (e : rationalCharacters A.E.torus.fixedPart.toGrp ≃+ rationalCharacters (stable hG θ p.val))
    (he : ∀ χ, e (characterRestrict (CommGroupScheme.groupHom A.E.torus.fixedPartι ≫
      A.E.torus.R.t) (innerEquiv D hG χ)) = characterRestrict (stableι hG θ p.val) χ) :
    Q.FormRestriction (Q.pairing D hG hx) p where
  r := e.toAddMonoidHom.comp Q.restrictFixedForm
  onto := e.surjective.comp (Q.restrictFixedForm_surjective D hG hx)
  kernel φ := by
    change e (Q.restrictFixedForm φ) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective, Q.restrictFixedForm_zero]
  split χ := by
    change e (Q.restrictFixedForm _) = _
    rw [Q.restrictFixedForm_split, he]

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
