import Langlands.Stabilization.TwistedElliptic.RegularPrenorm
import Langlands.Stabilization.TwistedElliptic.RegularPrenormQuasiSplit
import Langlands.Endoscopy.SimultaneousTransfer.InvariantBorelExistenceProof
import Langlands.Stabilization.TwistedElliptic.QuasiSplitTorusTransferProof

/-! # Special prenorms at strongly regular points

Labesse, *Stable twisted trace formula: elliptic terms* (2004), Theorem III.4.9 in the
strongly regular case. The two inputs are an invariant regular cocharacter for a preserved
Borel pair and the transfer of maximal tori to the quasi-split inner form via
Steinberg rationality on the simply connected cover of the derived group
(Kottwitz 1982, Corollary 2.2, as in the method of Labesse, Lemma III.3.1).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

namespace RegularPrenormProof

open RegularPrenormPair RegularPrenormQuasiSplit

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}

/-- Transferring the maximal torus of a preserved enclosing torus to the quasi-split
inner form gives a point `x` whose translated cochain takes values in the transported
torus. -/
theorem exists_translatedCochain_mem (hP2 : QuasiSplitTorusTransferStatement.{u})
    (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) {p : rationalPoints G}
    (E : RegularModel.PreservedEnclosingTorus θ p) :
    ∃ x : Geom L.group, ∀ σ, D.translatedCochain x σ ∈
      L.pairTorus (D.translate x (geometricPoint p)) (transportPair D x E) := by
  obtain ⟨x, hx⟩ := hP2 hG L.quasiSplit D.groupIso D.u D.group_descent E.t E.maximal
  refine ⟨x, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := hx σ
  rw [TwistedInnerForm.translatedCochain, hs]
  exact mem_pairTorus D x E s

end RegularPrenormProof

open RegularPrenormProof RegularPrenormPair RegularPrenormQuasiSplit SpecialPrenormInner in
/-- Labesse III.4.9 at strongly regular points, given an invariant regular cocharacter
for each preserved Borel pair and transfer of maximal tori to the quasi-split inner form. -/
theorem regularPrenorm_of (hP1 : InvariantBorelExistenceStatement.{u})
    (hP2 : QuasiSplitTorusTransferStatement.{u}) : RegularPrenormStatement.{u} := by
  intro F _ _ G hG θ L D p ⟨m⟩
  obtain ⟨E⟩ := RegularModel.exists_preservedEnclosingTorus m hP1 hG
  obtain ⟨x, hx⟩ := exists_translatedCochain_mem hP2 hG D E
  refine ⟨⟨(regularPair hG D x E hx).point,
    ⟨regularPair hG D x E hx, rfl, regularPair_special hG D x E hx,
      regularPair_isPrenorm hG D x E hx⟩,
    quasiSplitI hG D m rfl (descendsI hG p D _ (regularPair_special hG D x E hx)
      (regularPair_isPrenorm hG D x E hx))⟩, ?_⟩
  exact fun A hA hp => D.special_descends_identifies hG p A hA hp

/-- Labesse III.4.9 for strongly regular points, using Steinberg rationality
to transfer the torus of a preserved Borel pair. -/
theorem regularPrenorm : RegularPrenormStatement.{u} :=
  regularPrenorm_of invariantBorelExistence quasiSplitTorusTransfer

end Langlands.Stabilization.TwistedElliptic
