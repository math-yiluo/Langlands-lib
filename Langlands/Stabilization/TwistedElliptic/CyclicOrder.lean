import Langlands.Stabilization.TwistedElliptic.ZCocenter
import Langlands.Stabilization.TwistedElliptic.CyclicSplitting
import Langlands.Stabilization.TwistedElliptic.FourOrder

/-! # Cyclic Galois action and the Hasse principle for reductive groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G)

local notation "K" => AlgebraicClosure F
local notation "Γ₀" => (Gal F ⧸ MonoidHom.ker (fundamentalGroupGalois F G (AlgebraicClosure F) hG))

/-- Transfer the vanishing hypothesis to a group with simply connected derived group. -/
theorem shaOrder_of_trivial_dualCentre (h : Subsingleton (DualCentreSha hG)) : HasShaOrder hG := by
  obtain ⟨z⟩ := zExtensionExistence F G hG
  apply (shaOrder_iff_zExtension z hG).mpr
  let a := chosenChoice F z.H z.isZExtension.source_reductive
  obtain ⟨D,d,hd,hsc⟩ := z.isZExtension.derived_simplyConnected
  exact shaOrder_of_subsingleton_dualCentre z.isZExtension.source_reductive
    (IsSimplyConnected.of_iso (a.isCover.isDerivedSubgroup.iso hd) hsc)
    ⟨fun x y => (zExtensionCentreEquiv z).symm.injective (h.elim _ _)⟩

theorem hasse_of_trivial_dualCentre (h : Subsingleton (DualCentreSha hG)) :
    Subsingleton (NumberFieldHasseKernel F G) := by
  have he := (shaOrder_iff_hasseOrder hG).mp (shaOrder_of_trivial_dualCentre hG h)
  exact (Nat.card_eq_one_iff_unique.mp (he.trans
    (Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨0⟩⟩))).1

theorem shaOrder_of_cyclic_action (hc : IsCyclic Γ₀) : HasShaOrder hG := by
  let a := chosenChoice F G hG
  let : Module.Finite ℤ (a.atChoice K) := a.atChoice_finite _
  exact shaOrder_of_trivial_dualCentre hG ((kerOneFacts (centreAction a) (centreAction_open a)).2 hc)

theorem hasse_of_cyclic_action (hc : IsCyclic Γ₀) : Subsingleton (NumberFieldHasseKernel F G) :=
  (shaOrder_iff_hasse_of_cyclic hG hc).mp (shaOrder_of_cyclic_action hG hc)

/-- Under cyclicity both sides are singletons. -/
def ShaOne.cyclicCharacters (hc : IsCyclic Γ₀) : ShaOne G ≃ AddChar (DualCentreSha hG) ℂ :=
  ShaOne.dualCharacters hG (shaOrder_of_cyclic_action hG hc).pointed.choose

theorem ShaOne.cyclicCharacters_apply (hc : IsCyclic Γ₀) (x : ShaOne G) :
    ShaOne.cyclicCharacters hG hc x = 1 := by
  let := hG.smooth
  let := hG.isAffineHom
  let := hG.connectedSpace
  change (shaOrder_of_cyclic_action hG hc).pointed.choose (ShaOne.hasseEquiv x) = 1
  rw [(hasse_of_cyclic_action hG hc).elim (ShaOne.hasseEquiv x) NumberFieldHasseKernel.trivial]
  exact (shaOrder_of_cyclic_action hG hc).pointed.choose_spec

theorem shaOrder_of_torus_splitting {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} (hi : IsMaximalTorus i) (E : Type) [Field E] [Algebra F E]
    [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)] [Normal F E]
    [IsCyclic (E ≃ₐ[F] E)]
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) :=
  ⟨shaOrder_of_cyclic_action hG (cyclic_of_torus_splitting hG hi E hs),
    hasse_of_cyclic_action hG (cyclic_of_torus_splitting hG hi E hs)⟩

theorem shaOrder_of_trivial_action (h : (fundamentalGroupGalois F G K hG).ker = ⊤) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) := by
  have : Subsingleton Γ₀ := by
    rw [h]
    exact QuotientGroup.subsingleton_quotient_top
  exact ⟨shaOrder_of_cyclic_action hG isCyclic_of_subsingleton,
    hasse_of_cyclic_action hG isCyclic_of_subsingleton⟩

variable {l : Type} [Fintype l] [DecidableEq l]

open OddOrthogonalMatrix in
theorem shaOrder_of_geometricOddOrthogonal (φ : overClosure G ≅ groupScheme l K) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) := by
  cases subsingleton_or_nontrivial l with
  | inl hl =>
    have hc := cyclic_of_smallOddOrthogonal hG φ
    exact ⟨shaOrder_of_cyclic_action hG hc, hasse_of_cyclic_action hG hc⟩
  | inr hl => exact shaOrder_of_trivial_action hG (trivial_of_oddOrthogonal hG φ)

open OrthogonalMatrix in
theorem shaOrder_of_geometricEvenOrthogonal
    (φ : overClosure G ≅ identityComponent (groupScheme l (CommRingCat.of K))) :
    HasShaOrder hG ∧ Subsingleton (NumberFieldHasseKernel F G) := by
  cases subsingleton_or_nontrivial l with
  | inl hl =>
    let a := chosenChoice F G hG
    let T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus
    have hu := Choice.isMaximalSplitTorus_baseChange (E := K) hG a
    obtain ⟨_, e, -⟩ := smoothMaximalSplitTorusConjugacy K _ T
      (splitTorus.commGroupScheme (Spec (CommRingCat.of K)) (ULift l)) _ _
      (hu.comp_iso φ) ((isMaximalTorus_identityTorus l K).isMaximalSplitTorus
        (isSplitSubtorus_identityTorus l K).1)
    have hc := cyclic_of_smallTorus hG (l := l) e.hom (IsClosedSubgroup.of_iso e)
    exact ⟨shaOrder_of_cyclic_action hG hc, hasse_of_cyclic_action hG hc⟩
  | inr hl => exact shaOrder_of_trivial_action hG (trivial_of_evenOrthogonalForm hG φ)

end Langlands.Stabilization.TwistedElliptic
