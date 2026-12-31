import Langlands.Stabilization.TwistedElliptic.MWRealization
import Langlands.Stabilization.TwistedElliptic.MWChambers
import Langlands.Stabilization.TwistedElliptic.WeylLiftOfFixed
import Langlands.Stabilization.TwistedElliptic.FixedWeylProof
import Langlands.Stabilization.TwistedElliptic.RegularWeylOfLift
import Langlands.Stabilization.TwistedElliptic.RegularWeylReduction

/-! # Fixed cosets for the Weyl cocycle of an MW frame -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MW
open GroupScheme GaloisH1 GeometricRoot TorusResolution FixedTate WeylPoints EndoscopicTorus

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open private carries_of_lift same_action from Langlands.Stabilization.TwistedElliptic.WeylLiftCocycle
open private difference_commutes from Langlands.Stabilization.TwistedElliptic.RegularWeylReduction

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : Frame L)
  {D : GroupScheme (Spec (CommRingCat.of F))} {C : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The individual lifts give a twist of the covering torus. Only the Weyl elements
are required to vary locally constantly. -/
private theorem twist_cover {i : C.toGrp ⟶ D} {p : Geom D →* Geom L.group}
    (hi : IsMaximalTorus i) (hpre : ∀ t, p t ∈ A.T.incl.range ↔ t ∈ (onPoints i).range)
    (hgal : ∀ (σ : Gal F) g, p (σ • g) = σ • p g)
    (w : Gal F → MulAut A.T.Target) (hw : IsLocallyConstant w)
    (hcoc : ∀ σ τ, w (σ * τ) = w σ * A.T.gal σ * w τ * (A.T.gal σ)⁻¹)
    (n : Gal F → Geom D) (hn : ∀ σ, A.T.Carries A.T (p (n σ)) (w σ)) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus T.toGrp)
      (f : geometric T ≅ geometric C), ∀ (σ : Gal F) t,
      n σ * (σ • onPoints i (geomIso (CommGroupScheme.groupIso f) t)) * (n σ)⁻¹ =
        onPoints i (geomIso (CommGroupScheme.groupIso f) (σ • t)) := by
  have h1 : w 1 = 1 := by
    have h := hcoc 1 1
    rw [one_mul, map_one, mul_one, inv_one, mul_one] at h
    exact mul_left_cancel (show w 1 * w 1 = w 1 * 1 by rw [← h, mul_one])
  let H : Subgroup (Gal F) := {
    carrier := {σ | w σ = 1}
    one_mem' := h1
    mul_mem' := by
      intro σ τ (hσ : w σ = 1) (hτ : w τ = 1)
      change w (σ * τ) = 1
      rw [hcoc, hσ, hτ, one_mul, mul_one, mul_inv_cancel]
    inv_mem' := by
      intro σ (hσ : w σ = 1)
      have h := hcoc σ⁻¹ σ
      rw [inv_mul_cancel, h1, hσ, mul_one, mul_inv_cancel_right] at h
      exact h.symm }
  have hc := Elliptic.DualRealization.isSplitTorus_algebraicClosure _ hi.1
  have : Mono i.hom.hom := hi.2.1.mono_overHom
  have hinj := StableIndexCount.onPoints_injective i
  choose d hd using fun σ => carries_of_lift hi hpre (hn σ)
  have htriv (σ : Gal F) (hσ : σ ∈ H) : (d σ).hom = 𝟙 _ := by
    have h := hn σ
    rw [show w σ = 1 from hσ] at h
    have h' : A.T.Carries A.T (p 1) 1 := by rw [map_one]; exact A.T.carries_one
    apply hom_ext_atGeom hc hc
    intro a
    rw [GeometricRoot.atGeom_id]
    apply hinj
    change onPoints i (torusMulAut (d σ) a) = _
    rw [← hd, same_action A.faithful hpre h h', one_mul, inv_one, mul_one]
  have hm (σ τ : Gal F) : (d (σ * τ)).hom = conjugate σ (d τ).hom ≫ (d σ).hom := by
    have h : A.T.Carries A.T (p (n σ * σ • n τ)) (w (σ * τ)) := by
      rw [map_mul, hgal, hcoc, mul_assoc (w σ), mul_assoc (w σ)]
      exact ((hn τ).galois_conj σ).trans (hn σ)
    apply hom_ext_atGeom hc hc
    intro a
    obtain ⟨a,rfl⟩ := MulAction.surjective σ a
    rw [at_comp, conjugate_at]
    apply hinj
    change onPoints i (torusMulAut (d (σ * τ)) (σ • a)) =
      onPoints i (torusMulAut (d σ) (σ • torusMulAut (d τ) a))
    rw [← hd, ← hd, same_action A.faithful hpre (hn (σ * τ)) h, onPoints_smul, onPoints_smul,
      ← hd, smul_mul', smul_mul', smul_inv', mul_inv_rev]
    group
  obtain ⟨T,hT,f,hf⟩ := WeylLift.exists_twist d (htriv 1 H.one_mem) hm hi.1 H
    (hw.isOpen_fiber 1) htriv
  refine ⟨T,hT,f,fun σ t => ?_⟩
  rw [← onPoints_smul, hd, hf]

/-- The coset equation holds for arbitrary representatives of the given Weyl cocycle. -/
theorem fixedCosets : FixedCosets A := by
  intro w hw hm hc m hm'
  obtain ⟨D,p,hsc,hqs,hgal,_,C,i,hi,hpre,hlift⟩ := weylLiftOfFixed fixedWeyl A.T A.geometric
  choose n hn using fun σ => hlift _ (hm σ)
  obtain ⟨T,hT,f,hf⟩ := twist_cover A hi hpre hgal w hw hc n hn
  have hD := hqs.isConnectedReductive
  have := hD.smooth
  have := hD.isAffineHom
  have hiK := (maximalTorusBaseChange F (AlgebraicClosure F) D C i hi.1 hi.2.1).mp hi
  obtain ⟨t,ht,hcent⟩ := WeylLift.regular_point hD hi hT f
  let z := onPoints i (geomIso (CommGroupScheme.groupIso f) t)
  have hz (σ : Gal F) : n σ * (σ • z) * (n σ)⁻¹ = z := (hf σ t).trans (by rw [ht])
  obtain ⟨g,hg⟩ := WeylSteinberg.fixed_conjugate hsc hqs (geometric C).toGrp _ hiK.1
    hiK.2.1 z hcent (fun σ => ⟨n σ,hz σ⟩)
  refine ⟨p g,fun σ => Frame.diff_mem_torus (hm' σ) ?_⟩
  have h := hg σ
  rw [smul_mul', smul_mul', smul_inv'] at h
  have he := difference_commutes g (σ • g) (n σ) (σ • z) z h (hz σ)
  have ht' := (A.faithful.2 _).mpr ((hpre _).mpr (WeylLift.mem_torus hcent he))
  have hcarry := (hn σ).trans ht'
  rw [← map_mul, inv_mul_cancel_right, map_mul, map_inv, hgal] at hcarry
  exact hcarry

end Langlands.Stabilization.TwistedElliptic.MW
