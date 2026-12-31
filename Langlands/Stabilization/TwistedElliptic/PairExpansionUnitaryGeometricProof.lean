import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryGeometric
import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryExampleProof
import Langlands.Stabilization.TwistedElliptic.GeometricSpecial

/-! # Geometric exclusion for the rational unitary example -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Matrix hiding J
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy Endoscopy.SimultaneousTransfer
open Centralizer InnerFormCochain
open SpecialPrenormRealization (model model_reductive coord coord_det coord_injective
  coord_surjective map_composite exists_duality upper_borel)

open PairExpansionUnitaryExample
open private P J det_P_ne split_form quasiSemisimple_duality rational_duality
  quasiSplit_alternating pointChart pointChart_iso pointChart_smul dual_unique dual_reverse
  inner_chart full_one trivial_positive from
  Langlands.Stabilization.TwistedElliptic.PairExpansionUnitaryExampleProof

local notation "Mat" => Matrix (Fin 4) (Fin 4) (AlgebraicClosure ℚ)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

/-- Retain the Galois involution and cochain value in the construction of the
rational chart to apply the full centralizer obstruction. -/
theorem pairExpansionUnitaryGeometric : PairExpansionUnitaryGeometricStatement := by
  obtain ⟨E, hE, hA, hQ, hS, j, B, B', i, σ, a, ε, hB, hB', hi, hσ, ha, hbar, hε, hs, hact⟩ :=
    pairExpansionUnitaryArithmetic
  have hne : i ≠ 0 := by
    intro h
    simp [h] at hi
  obtain ⟨G, hG, e, he⟩ := split_form E j B ε hact P 1 one_ne_zero (by rw [one_smul]; exact hB)
  obtain ⟨H, hH, f, hf⟩ := split_form E j B' ε hact J i hne hB'
  obtain ⟨φ, hφ⟩ := exists_duality P det_P_ne
  obtain ⟨θ, ht⟩ := rational_duality ε hG e he φ hφ
  have hθ := quasiSemisimple_duality θ (model_reductive (AlgebraicClosure ℚ)) e φ ht (by
    intro x
    apply coord_injective
    exact dual_unique det_P_ne (coord_det _) (hφ _) (dual_reverse (Or.inl (by simp [P])) (hφ x)))
  have hsplit := quasiSplit_alternating ε hH f hf
  let ρ : Geom G →* Mat := coord.comp (pointChart e).toMonoidHom
  have hinj : Function.Injective ρ := coord_injective.comp (pointChart e).injective
  have hsur (X : Mat) (hX : X.det = 1) : ∃ t, ρ t = X := by
    obtain ⟨x, hx⟩ := coord_surjective X hX
    obtain ⟨t, rfl⟩ := (pointChart e).surjective x
    exact ⟨t, hx⟩
  let d := e ≪≫ f.symm
  have hd (t : Geom G) : pointChart f (geomIso d t) = pointChart e t := by
    rw [pointChart_iso, show d ≪≫ f = e by simp [d]]
  have hP (τ : Gal ℚ) (h : ε τ) (t : Geom G) : ρ (τ • t) * P * ((ρ t).map τ)ᵀ = P := by
    change coord (pointChart e (τ • t)) * P * _ = _
    rw [pointChart_smul]
    exact (he τ _).2 h
  obtain ⟨L, D, hD⟩ := inner_chart hsplit θ d ε hε σ hs a ha ρ hinj hsur (by
    intro τ h t
    change coord (pointChart e (τ • t)) = coord (pointChart e _)
    rw [← hd ((geomIso d).symm _), MulEquiv.apply_symm_apply, pointChart_smul, pointChart_smul]
    refine ((he τ _).1 h).trans (Eq.trans ?_ ((hf τ _).1 h).symm)
    change (coord (pointChart e t)).map τ = (coord (pointChart f (geomIso d t))).map τ
    rw [hd]) hP (by
    intro τ h t
    change coord (pointChart e ((geomIso d).symm (τ • geomIso d t))) * J *
      ((coord (pointChart e t)).map τ)ᵀ = _
    rw [← hd, MulEquiv.apply_symm_apply, ← hd t, pointChart_smul]
    exact (hf τ _).2 h)
  have hdual : ∀ t, ρ (geomAut θ t) * P * (ρ t)ᵀ = P := by
    intro t
    change coord (pointChart e (geomIso _ t)) * P * _ = _
    rw [pointChart_iso, ht]
    have hc : pointChart (e ≪≫ φ) t = rationalPoints.map φ.hom (pointChart e t) :=
      map_composite e φ _
    rw [hc]
    exact hφ _
  have hfix := full_one hG θ ρ hinj hdual
  have hcomm := SpecialPrenormObstruction.unitary_commutant hG θ 1 ρ a ha hinj
    (fun _ => coord_det _) hsur hfix
  have hno := SpecialPrenormObstruction.unitary_geometric_obstruction hG 1 D σ hσ ρ
    σ.toRingEquiv.toRingHom a ha hbar hinj (fun _ => coord_det _) hsur (hP σ hs) hD hfix
  refine ⟨G, hG, θ, L, D, e, ρ, hθ, PairExpansion.splitRegular_of_commutant hG θ 1 hcomm,
    PairExpansion.elliptic_of_commutant hG θ 1 hθ hcomm, trivial_positive hG θ hcomm, ?_,
    fun _ => rfl, hinj, fun _ => coord_det _, hsur, hdual, hfix⟩
  intro q hq x hx
  exact hno ⟨x, hx.symm ▸ hq⟩

end Langlands.Stabilization.TwistedElliptic
