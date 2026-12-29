import Langlands.Stabilization.TwistedElliptic.TorusOrder
import Langlands.Endoscopy.LocalDuality.CocenterClassesProof
import Langlands.GroupScheme.Derived.SplitTorusTransport

/-! # Cocenter Hasse duality when the ambient localization kernel vanishes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {G I D : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : D ⟶ G} {i : I ⟶ G} {q : G ⟶ T.toGrp}
  {hG : IsConnectedReductive G} {hI : IsConnectedReductive I}

local notation "K" => AlgebraicClosure F

/-- The localization kernel of the dual of the cocenter torus in the
coordinates of the original group, for simply connected derived group. -/
def cocenterDualCentreEquiv (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d)
    (hsc : IsSimplyConnected D) (hT : IsTorus T.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q) :
    DualCentreSha hT.isConnectedReductive_of_fieldSplitting ≃+ DualCentreSha hG := by
  let hR := hT.isConnectedReductive_of_fieldSplitting
  let a := chosenChoice F G hG
  let t := chosenChoice F T.toGrp hR
  have hb := (Endoscopy.LocalDuality.cocenterClasses Endoscopy.LocalDuality.torusFundamental
    F K G D hG d hd hsc T hT q hq).1
  let e := LinearEquiv.ofBijective (fundamentalGroupMap F K G T.toGrp hG hR q) hb
  let L : (centreAction a).Equiv (centreAction t) :=
    Representation.Equiv.mk e (fun σ => LinearMap.ext fun x =>
      (algebraicFundamentalGroupMap F K G T.toGrp hG hR a t q).2.2.1 σ x)
  exact (centreTransport F _ _ (centreAction a) (centreAction t)
    (centreAction_open a) (centreAction_open t) L).2.1.choose_spec.choose

theorem HasShaOrder.pointed (h : HasShaOrder hG) :
    ∃ e : NumberFieldHasseKernel F G ≃ AddChar (DualCentreSha hG) ℂ,
      e NumberFieldHasseKernel.trivial = 1 := by
  classical
  obtain ⟨e⟩ := (shaOrder_iff_hasCharacters hG).mp h
  exact ⟨e.trans (Equiv.swap (e NumberFieldHasseKernel.trivial) 1), Equiv.swap_apply_left _ _⟩

theorem hasse_subsingleton (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D)
    (h : Subsingleton (DualCentreSha hG)) : Subsingleton (NumberFieldHasseKernel F G) := by
  let a := chosenChoice F G hG
  have hs := IsSimplyConnected.of_iso (a.isCover.isDerivedSubgroup.iso hd) hsc
  have he := (shaOrder_iff_hasseOrder hG).mp (shaOrder_of_subsingleton_dualCentre hG hs h)
  exact (Nat.card_eq_one_iff_unique.mp (he.trans
    (Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨0⟩⟩))).1

theorem cocenterHasseDuality_iff (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D)
    (h : Subsingleton (DualCentreSha hG)) :
    CocenterHasseDuality hG hI i d ↔ HasShaOrder hI := by
  refine ⟨fun H => (shaOrders_of_cocenter hd H).2, ?_⟩
  intro horder T q hT hq
  let a := chosenChoice F G hG
  have hs := IsSimplyConnected.of_iso (a.isCover.isDerivedSubgroup.iso hd) hsc
  obtain ⟨eG,hG1⟩ := (shaOrder_of_subsingleton_dualCentre hG hs h).pointed
  obtain ⟨eI,hI1⟩ := horder.pointed
  obtain ⟨eT,hT1⟩ := torusHasseCharacters hT
  let e := cocenterDualCentreEquiv hG hd hsc hT hq
  have : Subsingleton (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) :=
    ⟨fun x y => e.injective (Subsingleton.elim _ _)⟩
  refine ⟨eG, eI, eT, finite_dualCentreSha hG, finite_dualCentreSha hI,
    finite_dualCentreSha _, hG1, hI1, hT1, ?_, ?_⟩
  all_goals
    intro x b
    rw [Subsingleton.elim b 0]
    simp

theorem cocenterHasseDuality_iff_of_cyclic (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D)
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker)) :
    CocenterHasseDuality hG hI i d ↔ HasShaOrder hI := by
  let a := chosenChoice F G hG
  let : Module.Finite ℤ (a.atChoice K) := a.atChoice_finite _
  exact cocenterHasseDuality_iff hd hsc
    ((kerOneFacts (centreAction a) (centreAction_open a)).2 hc)

theorem cocenterHasseDuality_torus (hd : IsDerivedSubgroup d) (hsc : IsSimplyConnected D)
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G K hG).ker))
    (hT : IsTorus T.toGrp) (j : T.toGrp ⟶ G) :
    CocenterHasseDuality hG hT.isConnectedReductive_of_fieldSplitting j d :=
  (cocenterHasseDuality_iff_of_cyclic hd hsc hc).mpr (shaOrder_torus hT)

end Langlands.Stabilization.TwistedElliptic
