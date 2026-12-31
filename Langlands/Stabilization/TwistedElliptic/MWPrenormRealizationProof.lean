import Langlands.Stabilization.TwistedElliptic.MWPrenormRealization
import Langlands.Stabilization.TwistedElliptic.MWLiftingProof
import Langlands.Stabilization.TwistedElliptic.PrenormExistenceProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormReduction

/-! # Rational realization and bijectivity via ordinary prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme MW

universe u

set_option backward.isDefEq.respectTransparency false

/-- Ordinary prenorms suffice to descend the parameter map to stable classes,
compare with special pairs, and deduce bijectivity from rational realization. -/
theorem mwPrenormRealization : MWPrenormRealizationStatement.{u} := by
  refine ⟨prenorm, prenormExistence, mwAssociation, fun {_} _ _ L => ⟨(mwParameters L).1, ?_⟩⟩
  intro G hG θ D A
  have he (r : Semisimple θ) : ∃ X : LPair D, X.IsPrenorm r.val :=
    prenormExistence hG θ L D r.val r.property
  let f := fun r : Semisimple θ => parameter mwAssociation A (he r).choose
  have hf (r s : Semisimple θ) : f r = f s ↔ StablyConjugate hG θ r.val s.val :=
    (parameter_eq _ _ _ _).trans (((prenorm L).2 hG θ D).2 r.val s.val _ _
      (he r).choose_spec (he s).choose_spec).symm
  let χ : StableClasses hG θ → Stab A D := Quot.lift f (fun r s h => (hf r s).mpr h)
  have hx (r : Semisimple θ) (X : LPair D) (hX : X.IsPrenorm r.val) :
      χ (cls hG r) = parameter mwAssociation A X := by
    apply (parameter_eq _ _ _ _).mpr
    exact (((prenorm L).2 hG θ D).2 r.val r.val _ X (he r).choose_spec hX).mp ((hf r r).mp rfl)
  have hu (φ : StableClasses hG θ → Stab A D)
      (hφ : ∀ (r : Semisimple θ) (X : LPair D), X.IsPrenorm r.val →
        φ (cls hG r) = parameter mwAssociation A X) : φ = χ := by
    funext c
    induction c using Quot.inductionOn with
    | h r => exact hφ r _ (he r).choose_spec
  have hi : Function.Injective χ := by
    intro c d
    induction c using Quot.inductionOn with | h r =>
    induction d using Quot.inductionOn with | h s =>
    exact fun h => Quot.sound ((hf r s).mp h)
  refine ⟨χ, hx, hu, fun H => (hu _ (chi_prenorm hG H A D)).symm, hi, ?_, ?_⟩
  · intro r Y hy
    obtain ⟨X, hq, hs, hp⟩ := hy
    rw [hx r X hp]
    exact (parameter_eq _ _ _ _).mpr (LPair.equivalent_of_special specialCentre X _ hs
      Y.base.special.choose_spec.2 (hq.trans Y.base.special.choose_spec.1.symm))
  · intro hq ht
    have hr := mwRationalRealization A D hq ht
    refine ⟨hr, hi, ?_⟩
    intro c
    induction c using Quotient.inductionOn with
    | _ p =>
      obtain ⟨r, h⟩ := hr p
      obtain ⟨X, hX⟩ := he r
      exact ⟨cls hG r, (hx r X hX).trans (parameter_of_associated mwAssociation (h.associated hX))⟩

end Langlands.Stabilization.TwistedElliptic
