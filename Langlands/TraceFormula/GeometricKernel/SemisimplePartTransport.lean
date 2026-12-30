import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Transport of quasi-semisimple parts -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Endoscopy.SimultaneousTransfer

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Twisted semisimplicity is carried along an automorphism that intertwines the two twisted
adjoint actions. -/
theorem twistedSemisimple_of_adjointAt_square {θ : G ≅ G} {p q : rationalPoints G}
    (hp : TwistedSemisimple θ p) (e : G ≅ G)
    (he : e.hom ≫ (adjointAt θ q).hom = (adjointAt θ p).hom ≫ e.hom) :
    TwistedSemisimple θ q := by
  have h : ((bc).mapIso e).hom ≫ (bc).map (adjointAt θ q).hom =
      (bc).map (adjointAt θ p).hom ≫ ((bc).mapIso e).hom := by
    rw [Functor.mapIso_hom, ← Functor.map_comp, he, Functor.map_comp]
  obtain ⟨B, T, b, j, ⟨hb, hj, f, hf⟩, a, c, hba, hjc⟩ := hp
  refine ⟨B, T, b ≫ ((bc).mapIso e).hom, j ≫ ((bc).mapIso e).hom,
    ⟨hb.comp_iso ((bc).mapIso e), hj.comp_iso ((bc).mapIso e), f, by rw [← Category.assoc, hf]⟩,
    a, c, ?_, ?_⟩
  · rw [Functor.mapIso_hom (bc) (adjointAt θ q), Category.assoc, h, ← Category.assoc,
      ← Functor.mapIso_hom, hba, Category.assoc]
  · rw [Functor.mapIso_hom (bc) (adjointAt θ q), Category.assoc, h, ← Category.assoc,
      ← Functor.mapIso_hom, hjc, Category.assoc]

/-- Twisted semisimplicity is invariant under twisted conjugation by rational points. -/
theorem TwistedSemisimple.twistedConj {θ : G ≅ G} {p : rationalPoints G}
    (hp : TwistedSemisimple θ p) (x : rationalPoints G) :
    TwistedSemisimple θ (x⁻¹ * p * rationalPoints.mapEquiv θ x) := by
  refine twistedSemisimple_of_adjointAt_square hp (G.innerIso x).symm ?_
  have h : (adjointAt θ (x⁻¹ * p * rationalPoints.mapEquiv θ x)).hom ≫ (G.innerIso x).hom =
      (G.innerIso x).hom ≫ (adjointAt θ p).hom := adjointAt_conj θ x p
  rw [Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- Twisted semisimplicity is carried along an automorphism commuting with the twist. -/
theorem TwistedSemisimple.map_of_comm {θ : G ≅ G} {p : rationalPoints G}
    (hp : TwistedSemisimple θ p) (e : G ≅ G) (he : e.hom ≫ θ.hom = θ.hom ≫ e.hom) :
    TwistedSemisimple θ (rationalPoints.map e.hom p) := by
  refine twistedSemisimple_of_adjointAt_square hp e ?_
  rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    innerIso_hom_comp e.hom p, ← Category.assoc, ← Category.assoc, he]
  rfl

/-- A conjugate of a nilpotent element by a unit is nilpotent. -/
theorem isNilpotent_units_conj {R : Type*} [Ring R] {a : R} (h : IsNilpotent a) (u : Rˣ) :
    IsNilpotent ((u⁻¹ : Rˣ) * a * u) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  have hpow : ∀ k : ℕ, ((u⁻¹ : Rˣ) * a * u) ^ k = (u⁻¹ : Rˣ) * a ^ k * u := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, Units.mul_inv_cancel_left]
  rw [hpow, hn, mul_zero, zero_mul]

/-- Unipotence is invariant under conjugation by rational points. -/
theorem IsUnipotentSection.conj {u : rationalPoints G} (hu : IsUnipotentSection u)
    (x : rationalPoints G) : IsUnipotentSection (x⁻¹ * u * x) := by
  intro r ρ
  have h := isNilpotent_units_conj (hu r ρ) (ρ.rationalMatrix x)
  have e : ((ρ.rationalMatrix (x⁻¹ * u * x) : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) - 1 =
      ((ρ.rationalMatrix x)⁻¹ : GL (Fin r) F) *
        ((ρ.rationalMatrix u : Matrix (Fin r) (Fin r) F) - 1) * (ρ.rationalMatrix x) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one,
      Units.inv_mul]
  rw [e]
  exact h

/-- Unipotence is carried along homomorphisms of group schemes. -/
theorem IsUnipotentSection.map {H : GroupScheme (Spec (CommRingCat.of F))} {u : rationalPoints H}
    (hu : IsUnipotentSection u) (f : H ⟶ G) : IsUnipotentSection (rationalPoints.map f u) := by
  intro r ρ
  have h := hu r (ρ.restrict f)
  rwa [MatrixRepresentation.rationalMatrix_restrict] at h

/-- Quasi-semisimple parts are carried along twisted conjugation by rational points. -/
theorem IsSemisimplePart.twistedConj {θ : G ≅ G} {d s : rationalPoints G}
    (h : IsSemisimplePart θ d s) (x : rationalPoints G) :
    IsSemisimplePart θ (x⁻¹ * d * rationalPoints.mapEquiv θ x)
      (x⁻¹ * s * rationalPoints.mapEquiv θ x) := by
  obtain ⟨hs, u, hu, hus, hsu⟩ := h
  refine ⟨TwistedSemisimple.twistedConj hs x, x⁻¹ * u * x, hu.conj x, ?_, ?_⟩
  · rw [hus]
    group
  · rw [hsu, map_mul, map_mul, map_inv]
    group

/-- Quasi-semisimple parts are carried along automorphisms commuting with the twist. -/
theorem IsSemisimplePart.map_of_comm {θ : G ≅ G} {d s : rationalPoints G}
    (h : IsSemisimplePart θ d s) (e : G ≅ G) (he : e.hom ≫ θ.hom = θ.hom ≫ e.hom) :
    IsSemisimplePart θ (rationalPoints.map e.hom d) (rationalPoints.map e.hom s) := by
  obtain ⟨hs, u, hu, hus, hsu⟩ := h
  refine ⟨TwistedSemisimple.map_of_comm hs e he, rationalPoints.map e.hom u, hu.map e.hom, ?_, ?_⟩
  · rw [hus, map_mul]
  · have hθ : rationalPoints.mapEquiv θ (rationalPoints.map e.hom u) =
        rationalPoints.map e.hom (rationalPoints.mapEquiv θ u) := by
      change u ≫ e.hom.hom.hom ≫ θ.hom.hom.hom = u ≫ θ.hom.hom.hom ≫ e.hom.hom.hom
      rw [← Grp.comp_hom_hom, he, Grp.comp_hom_hom]
    rw [hsu, map_mul, hθ]

end Langlands.TraceFormula.GeometricKernel
