import Langlands.Stabilization.TwistedElliptic.ToralObstruction
import Langlands.Stabilization.TwistedElliptic.ToralIdentificationCriterionProof
import Langlands.Stabilization.Geometric.Descent.InducedFrameCocycle

/-! # Simultaneous correction of toral discrepancies -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme PrenormTransport

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace ToralObstruction

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q d : Geom L.group} (Y : EndoscopicTorus L)

omit [NumberField F] in
/-- Toral discrepancies make the conjugated embedding equivariant. -/
theorem conj_smul (hd : ∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range)
    (σ : Gal F) (t : Y.Points) :
    d * Y.incl (σ • t) * d⁻¹ = σ • (d * Y.incl t * d⁻¹) := by
  obtain ⟨u,hu⟩ := hd σ
  have he : σ • d = d * Y.incl u := by rw [hu, mul_inv_cancel_left]
  have hc : Y.incl u * Y.incl (σ • t) = Y.incl (σ • t) * Y.incl u := by
    rw [← map_mul, mul_comm, map_mul]
  rw [smul_mul', smul_mul', smul_inv', he, ← Y.incl_smul,
    mul_assoc d (Y.incl u), hc]
  group

theorem center_iff (hr : (geomChart L.twist).conj d q ∈ Y.incl.range) (t : Y.Points) :
    Y.incl t ∈ L.centerJ ((geomChart L.twist).conj d q) ↔
      ∀ z ∈ L.I q, d * Y.incl t * d⁻¹ * z = z * (d * Y.incl t * d⁻¹) := by
  let r := (geomChart L.twist).conj d q
  obtain ⟨P,_⟩ := Y.exists_preserved_pair hr
  have hi := specialCentre L r ⟨P⟩
  constructor
  · intro h z hz
    have hm : d⁻¹ * z * d ∈ L.I r := (I_conj L q d _).mpr (by
      rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]
      exact hz)
    have he : d⁻¹ * z * d * Y.incl t = Y.incl t * (d⁻¹ * z * d) :=
      h.2 _ (hi.1 hm)
    calc
      _ = d * (Y.incl t * (d⁻¹ * z * d)) * d⁻¹ := by group
      _ = _ := by rw [← he]; group
  · intro h
    apply hi.2.2.1
    · rw [Y.J_eq_sup hr]
      exact Subgroup.mem_sup_right (show Y.incl t ∈ Y.incl.range from ⟨t,rfl⟩)
    intro z hz
    have he := h _ ((I_conj L q d _).mp hz)
    calc
      _ = d⁻¹ * (d * Y.incl t * d⁻¹ * (d * z * d⁻¹)) * d := by group
      _ = _ := by rw [he]; group

private theorem stable (M : StableModel L q)
    (hr : (geomChart L.twist).conj d q ∈ Y.incl.range)
    (hd : ∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) (σ : Gal F) (t : Y.Points) :
    let r := (geomChart L.twist).conj d q
    (σ • t ∈ (L.I r).comap Y.incl ↔ t ∈ (L.I r).comap Y.incl) ∧
      (σ • t ∈ (L.centerJ r).comap Y.incl ↔ t ∈ (L.centerJ r).comap Y.incl) := by
  intro r
  simp only [Subgroup.mem_comap, r, I_conj, center_iff Y hr, conj_smul Y hd]
  constructor
  · exact ⟨fun h => by simpa only [inv_smul_smul] using M.smul_mem σ⁻¹ h, M.smul_mem σ⟩
  constructor
  · intro h z hz
    have he := congrArg (fun x => σ⁻¹ • x) (h _ (M.smul_mem σ hz))
    simpa only [smul_mul', inv_smul_smul] using he
  · intro h z hz
    have he := congrArg (fun x => σ • x) (h _ (M.smul_mem σ⁻¹ hz))
    simpa only [smul_mul', smul_inv_smul] using he

omit [NumberField F] in
theorem lift (hd : ∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) :
    ∃ u : Gal F → Y.Points, IsLocallyConstant u ∧
      (∀ σ, Y.incl (u σ) = d⁻¹ * (σ • d)) ∧ ∀ σ τ, u (σ * τ) = u σ * (σ • u τ) := by
  choose u hu using hd
  have hi := (endoscopicTorusGeometric L Y).1
  refine ⟨u,?_,hu,fun σ τ => hi ?_⟩
  · have he : (fun σ : Gal F => Function.invFun Y.incl (d⁻¹ * (σ • d))) = u := by
      funext σ
      rw [← hu]
      exact Function.leftInverse_invFun hi _
    rw [← he]
    exact (L.lc_conjugator d).comp (fun x => Function.invFun Y.incl (d⁻¹ * x))
  · rw [map_mul, Y.incl_smul, hu, hu, hu, smul_mul', smul_inv', mul_smul]
    group

private theorem mem_sup (r : Geom L.group) (x : Y.Points) :
    x ∈ (L.I r).comap Y.incl ⊔ (L.centerJ r).comap Y.incl ↔
      ∃ c ∈ L.I r, c ∈ Y.incl.range ∧ c⁻¹ * Y.incl x ∈ L.centerJ r := by
  rw [Subgroup.mem_sup]
  constructor
  · rintro ⟨s,hs,b,hb,rfl⟩
    refine ⟨Y.incl s,hs,⟨s,rfl⟩,?_⟩
    rwa [map_mul, inv_mul_cancel_left]
  · rintro ⟨_,hs,⟨s,rfl⟩,hb⟩
    exact ⟨s,hs,s⁻¹ * x,by rwa [Subgroup.mem_comap, map_mul, map_inv], mul_inv_cancel_left _ _⟩

private theorem correct (u : Gal F → Y.Points) (hl : IsLocallyConstant u)
    (hu : ∀ σ τ, u (σ * τ) = u σ * (σ • u τ)) (H : Subgroup Y.Points)
    (Z : CommGroupScheme (Spec (CommRingCat.of F))) (hZ : IsInducedTorus Z)
    (p : Y.Points →* Geom Z.toGrp) (hp : Function.Surjective p)
    (he : ∀ (σ : Gal F) x, p (σ • x) = σ • p x) (hk : p.ker ≤ H) :
    ∃ t : Y.Points, ∀ σ, u σ * (σ • t) * t⁻¹ ∈ H := by
  have hc (σ τ : Gal F) : p (u (σ * τ)) = p (u σ) * (σ • p (u τ)) := by
    rw [hu, map_mul, he]
  obtain ⟨z,hz⟩ := Geometric.Descent.induced_coboundary hZ (fun σ => p (u σ)) (hl.comp p) hc
  obtain ⟨t,rfl⟩ := hp z
  refine ⟨t, fun σ => hk ?_⟩
  have ht : p (u σ) = p t * (σ • p t)⁻¹ := hz σ
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, he, ht, inv_mul_cancel_right, mul_inv_cancel]

end ToralObstruction

open ToralObstruction

theorem toralObstruction : ToralObstructionStatement.{u} := by
  intro F _ _ L G θ D X Y d r S C hr hd
  obtain ⟨u,hl,hu,hm⟩ := ToralObstruction.lift Y hd
  have hiff (t : Y.Points) :
      D.Identifies X.point ((geomChart L.twist).conj (d * Y.incl t) X.point) (d * Y.incl t) ↔
        ∀ σ, u σ * (σ • t) * t⁻¹ ∈ S ⊔ C := by
    rw [toralIdentificationCriterion X Y d hr hd _ ⟨t,rfl⟩]
    apply forall_congr'
    intro σ
    rw [ToralObstruction.mem_sup, map_mul, map_mul, map_inv, Y.incl_smul, hu]
  refine ⟨ToralObstruction.stable Y X.model hr hd,u,hl,hu,hm,hiff,?_⟩
  intro Z hZ p hp he hk
  obtain ⟨t,ht⟩ := ToralObstruction.correct Y u hl hm _ Z hZ p hp he hk
  exact ⟨t,(hiff t).mpr ht⟩

end Langlands.Stabilization.TwistedElliptic
