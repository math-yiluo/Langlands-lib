import Langlands.Stabilization.TwistedElliptic.SplitAdjoint
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # A simultaneous choice of Hasse pairings for all tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped Classical

namespace Langlands.Stabilization.TwistedElliptic.HasseCharacters

open GroupScheme Elliptic AdelicLocalization
open Singular (DualCentreSha)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)

local notation "hR" => hT.isConnectedReductive_of_fieldSplitting

theorem finite_torus : Finite (HasseCharacters hR) := by
  let := finite_dualCentreSha hR
  let := Fintype.ofFinite (DualCentreSha hR)
  obtain ⟨e, _⟩ := torusHasseCharacters hT
  let := Finite.of_equiv _ e.symm
  refine Finite.of_injective
    (fun P : HasseCharacters hR => (P.equiv : NumberFieldHasseKernel F T.toGrp →
      AddChar (DualCentreSha hR) ℂ)) ?_
  rintro ⟨P, hp⟩ ⟨Q, hq⟩ h
  have he : P = Q := Equiv.ext (congrFun h)
  cases he
  rfl

namespace Splitting

/-- Splitting of a torus over a finite Galois subfield of the fixed closure. -/
abbrev Splits (T : CommGroupScheme (Spec (CommRingCat.of F))) (E : Level F) : Prop :=
  IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E.toIntermediateField)).obj T).toGrp

/-- Use the number field structure inherited from the base. -/
def atLevel (hT : IsTorus T.toGrp) (E : Level F) (s : Splits T E) :
    HasseCharacters hT.isConnectedReductive_of_fieldSplitting := by
  letI := NumberField.of_module_finite F E.toIntermediateField
  exact pairing E.toIntermediateField hT s

theorem atLevel_adjoint (p : T ⟶ U) (E : Level F) (s : Splits T E) (t : Splits U E) :
    (atLevel hT E s).Adjoint (atLevel hU E t) (CommGroupScheme.groupHom p) := by
  let := NumberField.of_module_finite F E.toIntermediateField
  exact adjoint E.toIntermediateField hT s hU t p

include hT in
theorem eventually_splits : ∀ᶠ E : Level F in atTop, Splits T E := by
  obtain ⟨D, _, hs⟩ := split_larger F T hT ⊥
  filter_upwards [eventually_ge_atTop D] with E h
  exact WeilProductRestriction.isSplitTorus_of_le
    (show D.toIntermediateField ≤ E.toIntermediateField from h) hs

/-- Use the same ultrafilter for every torus over the field. -/
def levels (F : Type) [Field F] : Ultrafilter (Level F) :=
  Ultrafilter.of atTop

theorem exists_pairing :
    ∃ P : HasseCharacters hR, ∀ᶠ E in levels F, ∃ s : Splits T E, P = atLevel hT E s := by
  let := finite_torus hT
  apply Ultrafilter.eventually_exists_iff.mp
  have hs : ∀ᶠ E in levels F, Splits T E :=
    (eventually_splits hT).filter_mono (Ultrafilter.of_le _)
  exact hs.mono fun E s => ⟨atLevel hT E s, s, rfl⟩

end Splitting

/-- A single pointed Hasse pairing per torus, chosen simultaneously. -/
def torus (hT : IsTorus T.toGrp) : HasseCharacters hT.isConnectedReductive_of_fieldSplitting :=
  (Splitting.exists_pairing hT).choose

/-- On any finite family the chosen pairings occur together at a common
level containing any prescribed finite Galois subfield. -/
theorem torus_realization {ι : Type*} [Finite ι]
    (A : ι → CommGroupScheme (Spec (CommRingCat.of F))) (h : ∀ i, IsTorus (A i).toGrp)
    (D : Level F) :
    ∃ E : Level F, D ≤ E ∧
      ∀ i, ∃ s : Splitting.Splits (A i) E, torus (h i) = Splitting.atLevel (h i) E s := by
  have hD : ∀ᶠ E in Splitting.levels F, D ≤ E :=
    (eventually_ge_atTop D).filter_mono (Ultrafilter.of_le _)
  exact (hD.and (eventually_all.mpr fun i => (Splitting.exists_pairing (h i)).choose_spec)).exists

theorem torus_natural (p : T ⟶ U) :
    (torus hT).Adjoint (torus hU) (CommGroupScheme.groupHom p) := by
  obtain ⟨E, ⟨s, hs⟩, ⟨t, ht⟩⟩ :=
    ((Splitting.exists_pairing hT).choose_spec.and (Splitting.exists_pairing hU).choose_spec).exists
  unfold torus
  rw [hs, ht]
  exact Splitting.atLevel_adjoint hT hU p E s t

end Langlands.Stabilization.TwistedElliptic.HasseCharacters
