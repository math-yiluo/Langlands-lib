import Langlands.Stabilization.TwistedElliptic.ShaOrder
import Langlands.Stabilization.TwistedElliptic.ShaTorsor
import Langlands.Stabilization.Singular.EllipticMultiplicity
import Langlands.GroupScheme.Derived.CocenterQuotientProof

/-! # Localization orders from the ordinary Hasse duality data -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F]
  {G I D : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G)

theorem finite_dualCentreSha : Finite (DualCentreSha hG) := by
  let a := chosenChoice F G hG
  let : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  exact (kerOneFacts (centreAction a) (centreAction_open a)).1

/-- The character parametrization on adelically trivial classes induced by a
parametrization on torsors. -/
def ShaOne.dualCharacters
    (e : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ) :
    ShaOne G ≃ AddChar (DualCentreSha hG) ℂ :=
  letI := hG.smooth
  letI := hG.isAffineHom
  letI := hG.connectedSpace
  ShaOne.hasseEquiv.trans e

theorem shaOrder_iff_hasseOrder :
    HasShaOrder hG ↔ Nat.card (NumberFieldHasseKernel F G) = Nat.card (DualCentreSha hG) := by
  let := hG.smooth
  let := hG.isAffineHom
  let := hG.connectedSpace
  rw [HasShaOrder, ShaOne.card_eq_hasse]

theorem shaOrder_iff_hasse_of_cyclic
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G (AlgebraicClosure F) hG).ker)) :
    HasShaOrder hG ↔ Subsingleton (NumberFieldHasseKernel F G) := by
  let a := chosenChoice F G hG
  let : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  have h : Subsingleton (DualCentreSha hG) :=
    (kerOneFacts (centreAction a) (centreAction_open a)).2 hc
  have hone : Nat.card (DualCentreSha hG) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨0⟩⟩
  rw [shaOrder_iff_hasseOrder, hone, Nat.card_eq_one_iff_unique]
  exact ⟨And.left, fun hs => ⟨hs, ⟨NumberFieldHasseKernel.trivial⟩⟩⟩

theorem shaOrder_iff_hasCharacters :
    HasShaOrder hG ↔ Nonempty (NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ) := by
  classical
  let := finite_dualCentreSha hG
  let := Fintype.ofFinite (DualCentreSha hG)
  have hc : Nat.card (AddChar (DualCentreSha hG) ℂ) = Nat.card (DualCentreSha hG) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [shaOrder_iff_hasseOrder, ← hc]
  constructor
  · intro he
    have hp : 0 < Nat.card (NumberFieldHasseKernel F G) := he.symm ▸ Nat.card_pos
    let : Finite (NumberFieldHasseKernel F G) := Nat.finite_of_card_ne_zero hp.ne'
    exact Finite.card_eq.mp he
  · rintro ⟨e⟩
    exact Nat.card_congr e

variable {hG} {hI : IsConnectedReductive I} {i : I ⟶ G}

theorem shaOrders_of_torusTarget {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {hT : IsTorus T.toGrp} {q : G ⟶ T.toGrp}
    {eG : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ}
    {eI : NumberFieldHasseKernel F I ≃ AddChar (DualCentreSha hI) ℂ}
    {eT : NumberFieldHasseKernel F T.toGrp ≃
      AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ}
    (_ : TorusTargetHasseDuality hG hI hT i q eG eI eT) :
    HasShaOrder hG ∧ HasShaOrder hI ∧ HasShaOrder hT.isConnectedReductive_of_fieldSplitting :=
  ⟨(shaOrder_iff_hasCharacters hG).2 ⟨eG⟩, (shaOrder_iff_hasCharacters hI).2 ⟨eI⟩,
    (shaOrder_iff_hasCharacters _).2 ⟨eT⟩⟩

theorem shaOrders_of_cocenter {d : D ⟶ G} (hd : IsDerivedSubgroup d)
    (h : CocenterHasseDuality hG hI i d) : HasShaOrder hG ∧ HasShaOrder hI := by
  obtain ⟨T, q, -, hq, hT, -⟩ := cocenterQuotientExistence F G D d hG hd
  obtain ⟨eG, eI, eT, hdual⟩ := h T q hT hq
  exact ⟨(shaOrders_of_torusTarget hdual).1, (shaOrders_of_torusTarget hdual).2.1⟩

end Langlands.Stabilization.TwistedElliptic
