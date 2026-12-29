import Langlands.Stabilization.TwistedElliptic.HasseOrder
import Langlands.Stabilization.TwistedElliptic.ShaRelative
import Langlands.Stabilization.Elliptic.TorusShaDualityProof
import Langlands.Stabilization.Elliptic.RegularTorusQuotientProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof

/-! # Localization orders for tori and groups with simply connected derived group -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme AlgebraicFundamentalGroup Singular Elliptic Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]

section Torus

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp)

local notation "K" => AlgebraicClosure F

theorem torusHasseCharacters :
    ∃ e : NumberFieldHasseKernel F T.toGrp ≃
        AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ,
      e NumberFieldHasseKernel.trivial = 1 := by
  let hR := hT.isConnectedReductive_of_fieldSplitting
  let a := chosenChoice F T.toGrp hR
  let t := Endoscopy.LocalDuality.wholeTorusChoice F T hT
  let b := Endoscopy.LocalDuality.torusToFundamental F K T hT
  let e : TorusLattice F T ≃ₗ[ℤ] a.atChoice K :=
    LinearEquiv.ofBijective b.toLinearMap (Endoscopy.LocalDuality.torusFundamental F K T hT).1
  let L : (torusAction t).Equiv (centreAction a) :=
    Representation.Equiv.mk e b.isIntertwining'
  obtain ⟨c, _, hc, -⟩ := (centreTransport F _ _ (torusAction t) (centreAction a)
    (torusAction_open t) (centreAction_open a) L).2.1
  have he (σ : Gal F) (x : a.atChoice K) :
      e.symm (centreAction a σ x) =
        cocharacterLattice.galoisRepresentation F K T σ (e.symm x) := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg (centreAction a σ) (e.apply_symm_apply x).symm).trans
      (DFunLike.congr_fun (b.isIntertwining' σ) (e.symm x)).symm
  have hf (χ : a.atChoice K →ₗ[ℤ] Additive ℂˣ) (x : TorusLattice F T) :
      let y : TorusLattice F T →ₗ[ℤ] Additive ℂˣ := c.hom.hom χ
      y x = χ (e.symm.symm (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 T))) := by
    dsimp only
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact congrArg (fun z : TorusLattice F T →ₗ[ℤ] Additive ℂˣ => z x) (hc χ)
  obtain ⟨-, -, _, v, -, hv, -⟩ := torusShaDuality F T T (𝟙 T) hT hT (a.atChoice K)
    (centreAction a) e.symm he (centreAction_open a) (torusAction_open t) c.hom hf
  exact ⟨v, hv⟩

/-- Character duality for adelically trivial classes of a torus, in the
coordinates of its own algebraic fundamental group. -/
def ShaOne.torusCharacters :
    ShaOne T.toGrp ≃ AddChar (DualCentreSha hT.isConnectedReductive_of_fieldSplitting) ℂ :=
  ShaOne.dualCharacters _ (torusHasseCharacters hT).choose

theorem ShaOne.torusCharacters_neutral :
    torusCharacters hT (neutral T.toGrp) = 1 := by
  let := hT.isConnectedReductive_of_fieldSplitting.smooth
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  change (torusHasseCharacters hT).choose (toHasse (neutral T.toGrp)) = 1
  rw [toHasse_neutral]
  exact (torusHasseCharacters hT).choose_spec

theorem shaOrder_torus : HasShaOrder hT.isConnectedReductive_of_fieldSplitting :=
  (shaOrder_iff_hasCharacters _).2 ⟨(torusHasseCharacters hT).choose⟩

end Torus

section Derived

variable {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (hsc : IsSimplyConnected (chosenChoice F G hG).derived)

include hsc in
theorem exists_cocenterCharacter :
    ∃ v : NumberFieldHasseKernel F G → AddChar (DualCentreSha hG) ℂ,
      ∀ x, v x = 1 ↔ x = NumberFieldHasseKernel.trivial := by
  let a := chosenChoice F G hG
  obtain ⟨D, q, p, hD, -, -, ⟨e, he, hep⟩, hfib⟩ := regularTorusQuotient a hG hsc
  have hf (χ : a.atChoice (AlgebraicClosure F) →ₗ[ℤ] Additive ℂˣ) (x : TorusLattice F a.torus) :
      let y : TorusLattice F a.torus →ₗ[ℤ] Additive ℂˣ := (centreToTorusRep a).hom χ
      y x = χ (e.symm (x ≫ (CommGroupScheme.baseChange
        (algebraBaseMap F (AlgebraicClosure F))).map p)) := by
    rw [← hep x, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨-, -, _, v, -, hv, -⟩ := torusShaDuality F a.torus D p a.isMaximal.1 hD
    (a.atChoice (AlgebraicClosure F)) (centreAction a) e he (centreAction_open a)
    (torusAction_open a) (centreToTorusRep a) hf
  refine ⟨v ∘ NumberFieldHasseKernel.map q, fun x => ?_⟩
  rw [Function.comp_apply, ← hv, v.injective.eq_iff]
  exact ⟨hfib x, fun h => by rw [h, NumberFieldHasseKernel.map_trivial]⟩

include hsc in
theorem shaOrder_of_subsingleton_dualCentre (h : Subsingleton (DualCentreSha hG)) :
    HasShaOrder hG := by
  obtain ⟨v,hv⟩ := exists_cocenterCharacter hG hsc
  have hcard : Nat.card (DualCentreSha hG) = 1 := Nat.card_eq_one_iff_unique.mpr ⟨h, ⟨0⟩⟩
  rw [shaOrder_iff_hasseOrder, hcard, Nat.card_eq_one_iff_unique]
  have htriv (x : NumberFieldHasseKernel F G) : x = NumberFieldHasseKernel.trivial := by
    apply (hv x).mp
    ext b
    rw [Subsingleton.elim b 0]
    simp
  exact ⟨⟨fun x y => (htriv x).trans (htriv y).symm⟩, ⟨NumberFieldHasseKernel.trivial⟩⟩

include hsc in
theorem shaOrder_of_cyclic
    (hc : IsCyclic (Gal F ⧸ (fundamentalGroupGalois F G (AlgebraicClosure F) hG).ker)) :
    HasShaOrder hG := by
  let a := chosenChoice F G hG
  let : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  exact shaOrder_of_subsingleton_dualCentre hG hsc
    ((kerOneFacts (centreAction a) (centreAction_open a)).2 hc)

end Derived

end Langlands.Stabilization.TwistedElliptic
