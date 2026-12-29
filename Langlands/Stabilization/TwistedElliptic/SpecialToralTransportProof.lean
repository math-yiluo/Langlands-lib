import Langlands.Stabilization.TwistedElliptic.SpecialToralTransport
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormInner
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof
import Langlands.Stabilization.TwistedElliptic.StableIndexCount

/-! # The special cochain after transport into an admissible torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer GaloisH1 PrenormTransport InnerFormTransport

universe u

namespace EndoscopicTorus

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  (Y : EndoscopicTorus L) {r : Geom L.group}

omit [NumberField F] in
private theorem pairTorus_eq (P : L.PreservedPair r)
    (hP : SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map Y.R.t) =
      SubgroupFunctor.range P.t) : L.pairTorus r P = Y.incl.range := by
  have h : (rationalPoints.map P.t).range =
      (rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map Y.R.t)).range := by
    ext x
    change x ∈ (SubgroupFunctor.range P.t).carrier (Over.mk (𝟙 _)) ↔
      x ∈ (SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map
        Y.R.t)).carrier (Over.mk (𝟙 _))
    rw [hP]
  unfold QuasiSplitChart.pairTorus
  rw [h]
  ext x
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨geomEquiv Y.R.T.toGrp z,
      (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) Y.R.t z).symm⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨a, rfl⟩ := (geomEquiv Y.R.T.toGrp).surjective z
    exact ⟨_, ⟨a, rfl⟩,
      GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) Y.R.t a⟩

theorem J_eq_sup (hr : r ∈ Y.incl.range) : L.J r = L.I r ⊔ Y.incl.range := by
  obtain ⟨P, hP⟩ := Y.exists_preserved_pair hr
  have hi := (specialCentre L r ⟨P⟩).1
  have hn : L.connectedPoints r ≤ L.I r := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (stableCentralizer L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm r)).2.2.2.2.2.1 hy, rfl⟩
  rw [L.J_eq r P, Y.pairTorus_eq P hP] at hi ⊢
  exact le_antisymm (sup_le_sup_right hn _) (sup_le hi le_sup_right)

private theorem semiSpecial_of_smul_mem (hr : r ∈ Y.incl.range)
    (hi : ∀ (σ : Gal F) (t : Geom L.group), t ∈ L.I r → σ • t ∈ L.I r) :
    L.SemiSpecial r := by
  obtain ⟨P, _⟩ := Y.exists_preserved_pair hr
  have hj : ∀ (σ : Gal F) (t : Geom L.group), t ∈ L.J r → σ • t ∈ L.J r := by
    intro σ
    rw [Y.J_eq_sup hr]
    suffices h : L.I r ⊔ Y.incl.range ≤ (L.I r ⊔ Y.incl.range).comap
        (MulDistribMulAction.toMonoidHom (Geom L.group) σ) from fun _ ht => h ht
    refine sup_le (fun t ht => (show L.I r ≤ L.I r ⊔ Y.incl.range from le_sup_left)
      (hi σ t ht)) ?_
    rintro _ ⟨x, rfl⟩
    exact (show Y.incl.range ≤ L.I r ⊔ Y.incl.range from le_sup_right)
      ⟨σ • x, Y.incl_smul σ x⟩
  refine ⟨⟨P⟩, fun σ t => ⟨fun ht => ?_, hj σ t⟩, ?_⟩
  · simpa only [inv_smul_smul] using hj σ⁻¹ _ ht
  · have hfix : ∀ t ∈ L.I r, r * geomAut L.twist t = t * r := by
      intro t ht
      have he := (specialCentre L r ⟨P⟩).2.1 t ht
      change t⁻¹ * r * geomAut L.twist t = r at he
      rwa [mul_assoc, inv_mul_eq_iff_eq_mul] at he
    intro σ
    have hc : ∀ t ∈ L.I r, r * (σ • r)⁻¹ * t = t * (r * (σ • r)⁻¹) := by
      intro t ht
      have he := congrArg (fun x => σ • x) (hfix _ (hi σ⁻¹ t ht))
      simp only [smul_mul', smul_geomAut, smul_inv_smul] at he
      calc
        _ = r * (σ • r)⁻¹ * (t * (σ • r)) * (σ • r)⁻¹ := by group
        _ = r * geomAut L.twist t * (σ • r)⁻¹ := by rw [← he]; group
        _ = _ := by rw [hfix t ht, mul_assoc]
    apply L.centerJ_of_commute_I r ⟨P⟩ _ _ hc
    rw [Y.J_eq_sup hr]
    exact (show Y.incl.range ≤ L.I r ⊔ Y.incl.range from le_sup_right)
      (Y.mem_range_of_centralizes_I hr hc)

end EndoscopicTorus

namespace LPair

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

private theorem translate_descent (A : LPair D) (y : Geom L.group) :
    D.Descent ((geomChart L.twist).conj y A.point)
      (fun σ => y⁻¹ * A.a σ * (σ • y)) := by
  intro σ
  have he := A.descent σ
  change σ • A.point = D.z σ * ((A.a σ)⁻¹ * A.point * geomAut L.twist (A.a σ)) at he
  change σ • (y⁻¹ * A.point * geomAut L.twist y) =
    D.z σ * ((y⁻¹ * A.a σ * (σ • y))⁻¹ * (y⁻¹ * A.point * geomAut L.twist y) *
      geomAut L.twist (y⁻¹ * A.a σ * (σ • y)))
  rw [smul_mul', smul_mul', smul_inv', smul_geomAut, he, ← mul_assoc,
    ← (commute_of_isCentralPoint (D.z_central σ) (σ • y)⁻¹).eq, map_mul, map_mul, map_inv]
  group

private theorem translated_inner {q r y : Geom L.group}
    (hy : (geomChart L.twist).conj y q = r)
    (σ : Gal F) (a c d : Geom L.group) (hc : c ∈ L.I q) (hd : d ∈ L.I q)
    (ha : ∀ t ∈ L.I q, a * t * a⁻¹ = c * t * c⁻¹)
    (he : ∀ t ∈ L.I q, ((σ • y) * y⁻¹) * t * ((σ • y) * y⁻¹)⁻¹ = d * t * d⁻¹) :
    ∃ b ∈ L.I r, ∀ t ∈ L.I r,
      (y⁻¹ * a * (σ • y)) * t * (y⁻¹ * a * (σ • y))⁻¹ = b * t * b⁻¹ := by
  refine ⟨y⁻¹ * (c * d) * y, ?_, ?_⟩
  · rw [← hy, I_conj]
    rw [show y * (y⁻¹ * (c * d) * y) * y⁻¹ = c * d by group]
    exact (L.I q).mul_mem hc hd
  intro t ht
  rw [← hy, I_conj] at ht
  have ht' := (L.I q).mul_mem ((L.I q).mul_mem hd ht) ((L.I q).inv_mem hd)
  calc
    _ = y⁻¹ * (a * (((σ • y) * y⁻¹) * (y * t * y⁻¹) * ((σ • y) * y⁻¹)⁻¹) * a⁻¹) * y := by
      group
    _ = _ := by rw [he _ ht, ha _ ht']; group

end LPair

theorem specialToralTransport : SpecialToralTransportStatement.{u} := by
  intro F _ _ L G θ D X Y r y hy hr hinner
  obtain ⟨A, hA, hsp⟩ := X.special
  let a : Gal F → Geom L.group := fun σ => y⁻¹ * A.a σ * (σ • y)
  have hin : ∀ σ : Gal F, ∃ b ∈ L.I r, ∀ t ∈ L.I r, a σ * t * (a σ)⁻¹ = b * t * b⁻¹ := by
    intro σ
    obtain ⟨c, hc, ha⟩ := hsp.2 σ
    rw [hA] at hc ha
    obtain ⟨d, hd, he⟩ := hinner σ
    exact LPair.translated_inner hy σ (A.a σ) c d hc hd ha he
  have hsemi : L.SemiSpecial r := by
    apply Y.semiSpecial_of_smul_mem hr
    intro σ t ht
    rw [← hy, I_conj] at ht ⊢
    obtain ⟨d, hd, he⟩ := hinner σ
    have h := SpecialPrenormInner.inv_conj_mem hd he (X.model.smul_mem σ ht)
    rw [smul_mul', smul_mul', smul_inv'] at h
    convert h using 1
    group
  have hmem : ∀ σ, a σ ∈ L.J r := by
    intro σ
    obtain ⟨b, hb, he⟩ := hin σ
    have hc : b⁻¹ * a σ ∈ Y.incl.range := by
      apply Y.mem_range_of_centralizes_I hr
      intro t ht
      calc
        _ = b⁻¹ * (a σ * t * (a σ)⁻¹) * a σ := by group
        _ = _ := by rw [he _ ht]; group
    rw [Y.J_eq_sup hr]
    have h := (L.I r ⊔ Y.incl.range).mul_mem
      ((show L.I r ≤ L.I r ⊔ Y.incl.range from le_sup_left) hb)
      ((show Y.incl.range ≤ L.I r ⊔ Y.incl.range from le_sup_right) hc)
    rwa [mul_inv_cancel_left] at h
  have hdef : ∀ σ τ, defect a σ τ = defect D.u σ τ := by
    intro σ τ
    calc
      _ = y⁻¹ * defect A.a σ τ * y := by
        simp only [defect, a, smul_mul', smul_inv', mul_smul]
        group
      _ = _ := by
        rw [A.defect_eq, ← (commute_of_isCentralPoint (D.defect_central σ τ) y⁻¹).eq]
        group
  have hcont : IsLocallyConstant a := by
    have := L.quasiSplit.isConnectedReductive.isAffineHom
    have := L.quasiSplit.isConnectedReductive.smooth
    exact A.continuous.comp₂ (StableIndexCount.smul_locallyConstant L.group y)
      (fun v s => y⁻¹ * v * s)
  have hdes : D.Descent r a := by
    have h := A.translate_descent y
    rw [hA, hy] at h
    exact h
  let B : LPair D := ⟨r, hsemi.1, a, hcont, hmem, hdef, hdes⟩
  refine ⟨hy, A, B, hA, rfl, hsp, ⟨hsemi, hin⟩, fun σ => ?_⟩
  change y * (y⁻¹ * A.a σ * (σ • y)) * (σ • y)⁻¹ * (A.a σ)⁻¹ ∈ L.I X.point
  rw [mul_assoc y⁻¹, mul_inv_cancel_left, mul_inv_cancel_right, mul_inv_cancel]
  exact (L.I X.point).one_mem

end Langlands.Stabilization.TwistedElliptic
