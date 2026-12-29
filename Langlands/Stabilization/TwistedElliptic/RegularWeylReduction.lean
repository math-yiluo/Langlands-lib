import Langlands.Stabilization.TwistedElliptic.RegularWeylTwist
import Langlands.Stabilization.TwistedElliptic.WeylSteinberg
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof

/-! # Realizing Weyl twists using the Steinberg quotient -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open scoped CategoryTheory.MonObj
open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem difference_commutes {A : Type*} [Group A] (a b c d z : A)
    (h : b * d * b⁻¹ = a * z * a⁻¹) (k : c * d * c⁻¹ = z) :
    (a⁻¹ * b * c⁻¹) * z = z * (a⁻¹ * b * c⁻¹) := by
  calc
    _ = (a⁻¹ * b * c⁻¹) * (c * d * c⁻¹) := by rw [k]
    _ = a⁻¹ * (b * d * b⁻¹) * b * c⁻¹ := by group
    _ = _ := by rw [h]; group

/-- A rational conjugate converts representatives of the prescribed Weyl elements
into the discrepancies of one twist-fixed conjugator. -/
theorem regularWeylReduction : RegularWeylReductionStatement.{u} := by
  intro hr F _ _ L S hS U hU u w hw
  obtain ⟨D,p,hsc,hqs,hgal,hfix,C,j,z,hC,hj,hcent,hker,hstable⟩ := hr S hS U hU u hw
  obtain ⟨g,hg⟩ := WeylSteinberg.fixed_conjugate hsc hqs C j hC hj z hcent (by
    intro σ
    obtain ⟨n,hn,_⟩ := hstable σ
    exact ⟨n,hn⟩)
  refine ⟨p g,hfix g,fun σ => ?_⟩
  obtain ⟨n,hn,r,hrn,e⟩ := hstable σ
  have h := hg σ
  rw [smul_mul', smul_mul', smul_inv'] at h
  have hm := hker _ (difference_commutes g (σ • g) n (σ • z) z h hn)
  have ht := ((S.weylProperties hS (endoscopicRoots S).1).2 _).mpr hm
  have hc := hrn.trans ht
  rw [← map_mul, inv_mul_cancel_right, map_mul, map_inv, hgal] at hc
  exact ⟨r,hc,e⟩

end Langlands.Stabilization.TwistedElliptic
