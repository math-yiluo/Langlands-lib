import Langlands.Stabilization.TwistedElliptic.CocenterDuality
import Langlands.GroupScheme.ZExtensionMorphismDominationProof

/-! # Hasse characters for a morphism of connected reductive groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Langlands.Stabilization.TwistedElliptic.HasseCharacters

open GroupScheme Elliptic Singular

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))}
  (hI : IsConnectedReductive I) (hG : IsConnectedReductive G) (i : I ⟶ G)

/-- Choose pointed pairings compatible with a specified reductive group morphism. -/
theorem exists_adjoint :
    ∃ (P : HasseCharacters hI) (Q : HasseCharacters hG), P.Adjoint Q i := by
  obtain ⟨z⟩ := zExtensionExistence F I hI
  obtain ⟨t⟩ := zExtensionExistence F G hG
  obtain ⟨w, _, j, _, hj⟩ := zExtensionMorphismDomination F I G hI hG z t i
  obtain ⟨P, Q, h⟩ := adjoint_of_simplyConnectedDerived
    t.isZExtension.source_reductive w.isZExtension.source_reductive j
    t.isZExtension.derived_simplyConnected
  have h' := h.comp (adjoint_zExtension t Q)
  rw [hj] at h'
  exact ⟨ofZExtension w P, ofZExtension t Q,
    h'.cancel_left (adjoint_zExtension w P) (bijective_hasse_zExtension w).surjective⟩

local notation "R" => NumberFieldHasseKernel.Relative (F := F) i
local notation "C" => DualCentreSha hI ⧸ AddMonoidHom.range (dualCentreShaMap hI hG i)

namespace Adjoint

variable {hI hG i} {P : HasseCharacters hI} {Q : HasseCharacters hG}
  (h : P.Adjoint Q i)

include h in
theorem relative_iff (a : NumberFieldHasseKernel F I) :
    NumberFieldHasseKernel.map i a = NumberFieldHasseKernel.trivial ↔
      ∀ b, P.equiv a (dualCentreShaMap hI hG i b) = 1 := by
  constructor
  · intro ha b
    rw [← h, ha, Q.neutral]
    rfl
  · intro ha
    apply Q.equiv.injective
    rw [Q.neutral]
    exact DFunLike.ext _ _ fun b => (h a b).trans (ha b)

/-- Restrict the source pairing to the relative kernel and descend its
characters to the cokernel of the contravariant map. -/
def relative (h : P.Adjoint Q i) : R ≃ AddChar C ℂ :=
  (P.equiv.subtypeEquiv h.relative_iff).trans
    (charactersTrivialOnRange (dualCentreShaMap hI hG i))

theorem relative_apply (a : R) (b : DualCentreSha hI) :
    h.relative a (QuotientAddGroup.mk' (dualCentreShaMap hI hG i).range b) =
      P.equiv a.val b := rfl

theorem relative_trivial :
    h.relative ⟨NumberFieldHasseKernel.trivial, NumberFieldHasseKernel.map_trivial i⟩ = 1 := by
  apply DFunLike.ext
  intro x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (dualCentreShaMap hI hG i).range x
  rw [h.relative_apply, P.neutral]
  rfl

end Adjoint

theorem relative_duality :
    ∃ e : R ≃ AddChar C ℂ,
      e ⟨NumberFieldHasseKernel.trivial, NumberFieldHasseKernel.map_trivial i⟩ = 1 := by
  obtain ⟨_, _, h⟩ := exists_adjoint hI hG i
  exact ⟨h.relative, h.relative_trivial⟩

theorem relative_order : Finite R ∧ Nat.card R = Nat.card C := by
  obtain ⟨e, _⟩ := relative_duality hI hG i
  let := finite_dualCentreSha hI
  let := Fintype.ofFinite C
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

theorem relative_sha_order : Finite (ShaOne.Relative i) ∧ Nat.card (ShaOne.Relative i) = Nat.card C := by
  let := hI.isAffineHom
  let := hG.isAffineHom
  let := hI.smooth
  let := hG.smooth
  let := hI.connectedSpace
  obtain ⟨hf, hc⟩ := relative_order hI hG i
  exact ⟨Finite.of_equiv _ (ShaOne.relativeHasseEquiv i).symm,
    (ShaOne.card_relative i).trans hc⟩

end Langlands.Stabilization.TwistedElliptic.HasseCharacters
