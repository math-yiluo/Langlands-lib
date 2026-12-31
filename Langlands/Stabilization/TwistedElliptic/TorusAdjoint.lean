import Langlands.Stabilization.TwistedElliptic.HasseCharacters
import Langlands.Stabilization.TwistedElliptic.TorusOrder

/-! # Adjunction for tori in dual-centre coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.HasseCharacters

open GroupScheme AlgebraicFundamentalGroup Elliptic Coefficient ProfiniteCohomology
open Singular (DualCentreSha dualCentreMap dualCentreShaMap centreTransport)
open Endoscopy.LocalDuality (torusToFundamental torusFundamental wholeTorusChoice)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type} [Field F] [NumberField F]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}
  (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)

local notation "K" => AlgebraicClosure F
local notation "t" => wholeTorusChoice F T hT
local notation "s" => wholeTorusChoice F U hU
local notation "hR" => hT.isConnectedReductive_of_fieldSplitting
local notation "hS" => hU.isConnectedReductive_of_fieldSplitting
local notation "aT" => chosenChoice F T.toGrp hR
local notation "aU" => chosenChoice F U.toGrp hS

/-- The full cocharacter lattice of a torus in its chosen fundamental group coordinates. -/
def torusLatticeEquiv (hT : IsTorus T.toGrp) :
    TorusLattice F T ≃ₗ[ℤ] (chosenChoice F T.toGrp hT.isConnectedReductive_of_fieldSplitting).atChoice K :=
  LinearEquiv.ofBijective (torusToFundamental F K T hT).toLinearMap (torusFundamental F K T hT).1

theorem torusLatticeEquiv_natural (p : T ⟶ U) (x : TorusLattice F T) :
    fundamentalGroupMap F K T.toGrp U.toGrp hR hS (CommGroupScheme.groupHom p)
      (torusLatticeEquiv hT x) =
    torusLatticeEquiv hU (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map p) := by
  have h := (torusFundamental F K T hT).2.2 U.toGrp hS s p x
  have hp : CommGroupScheme.groupHom p ≫ (s).inclusion = CommGroupScheme.groupHom p :=
    Category.comp_id _
  exact (congrArg (fun q : T.toGrp ⟶ U.toGrp =>
    fundamentalGroupMap F K T.toGrp U.toGrp hR hS q (torusLatticeEquiv hT x)) hp.symm).trans h

theorem torusLatticeEquiv_galois (σ : Gal(AlgebraicClosure F/F)) (x : (aT).atChoice K) :
    (torusLatticeEquiv hT).symm (centreAction aT σ x) =
      cocharacterLattice.galoisRepresentation F K T σ ((torusLatticeEquiv hT).symm x) := by
  let e := torusLatticeEquiv hT
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (congrArg (centreAction aT σ) (e.apply_symm_apply x).symm).trans
    (DFunLike.congr_fun ((torusToFundamental F K T hT).isIntertwining' σ) (e.symm x)).symm

/-- For a specified map of tori the two pointed character bijections can be
chosen to intertwine its Hasse map with its actual dual-centre pullback. -/
theorem torus_adjoint (p : T ⟶ U) :
    ∃ (P : HasseCharacters hR) (Q : HasseCharacters hS), P.Adjoint Q (CommGroupScheme.groupHom p) := by
  let L : (torusAction t).Equiv (centreAction aT) :=
    Representation.Equiv.mk (torusLatticeEquiv hT) (torusToFundamental F K T hT).isIntertwining'
  obtain ⟨c, e, hc, he⟩ := (centreTransport F _ _ (torusAction t) (centreAction aT)
    (torusAction_open t) (centreAction_open aT) L).2.1
  let d := dualCentreMap hR hS (CommGroupScheme.groupHom p)
  have hf (χ : (aU).atChoice K →ₗ[ℤ] Additive ℂˣ) (x : TorusLattice F T) :
      let y : TorusLattice F T →ₗ[ℤ] Additive ℂˣ := (d ≫ c.hom).hom χ
      y x = χ ((torusLatticeEquiv hU).symm.symm
        (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map p)) := by
    exact (congrArg (fun z : TorusLattice F T →ₗ[ℤ] Additive ℂˣ => z x) (hc (d.hom χ))).trans
      (congrArg χ (torusLatticeEquiv_natural hT hU p x))
  obtain ⟨-, -, u, v, hu, hv, hadj⟩ := torusShaDuality F T U p hT hU ((aU).atChoice K)
    (centreAction aU) (torusLatticeEquiv hU).symm (torusLatticeEquiv_galois hU)
    (centreAction_open aU) (torusAction_open t) (d ≫ c.hom) hf
  refine ⟨⟨u.trans (precompose e), ?_⟩, ⟨v, hv⟩, ?_⟩
  · rw [Equiv.trans_apply, hu]
    rfl
  intro x b
  apply hadj x b (e (dualCentreShaMap hR hS (CommGroupScheme.groupHom p) b))
  let := centreRep_smooth (centreAction aU) (centreAction_open aU)
  let := centreRep_smooth (centreAction aT) (centreAction_open aT)
  let := centreRep_smooth (cocharacterLattice.galoisRepresentation F K T) (torusAction_open t)
  rw [he, coeffMap_comp, ModuleCat.comp_apply]
  rfl

end Langlands.Stabilization.TwistedElliptic.HasseCharacters
