import Langlands.Stabilization.TwistedElliptic.PreservedPairTransport
import Langlands.Stabilization.TwistedElliptic.PreservedPairCentre
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Conjugating preserved pairs and comparing Galois translates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer PreservedPairCentre InnerFormTransport

universe u

namespace PreservedPairTransport

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {q : Geom L.group}

theorem center_mem [CharZero F] (P : L.PreservedPair q) {b : Geom L.group}
    (hb : b ∈ L.centerJ q) : b ∈ L.pairTorus q P := by
  let := L.quasiSplit.isConnectedReductive.isAffineHom
  let := L.reductiveClosure.isAffineHom
  obtain ⟨d, e, he⟩ := L.preservesSplitting
  refine ⟨(geomEquiv L.group).symm b, ?_, (geomEquiv L.group).apply_symm_apply b⟩
  have hex : e.groupIso = L.twistClosure := he
  have aux := mem_preserved_torus d.pinning e ((geomEquiv L.group).symm q) P.pair
  rw [hex] at aux
  apply aux P.preservesBorel P.preservesTorus
  intro a ha
  apply (geomEquiv L.group).injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
  exact (hb.2 _ ((show L.connectedPoints q ≤ L.J q from le_sup_left) ⟨_, ha, rfl⟩)).symm

private theorem mem_pair (P : L.PreservedPair q) (z : Geom L.group) :
    z ∈ L.pairTorus q P ↔
      (geomEquiv L.group).symm z ∈ (SubgroupFunctor.range P.t).carrier (Over.mk (𝟙 _)) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    change (geomEquiv L.group).symm (geomEquiv L.group a) ∈
      (SubgroupFunctor.range P.t).carrier (Over.mk (𝟙 _))
    rw [MulEquiv.symm_apply_apply]
    exact ha
  · exact fun h => ⟨_, h, (geomEquiv L.group).apply_symm_apply z⟩

set_option maxHeartbeats 800000 in
theorem conjugate (P : L.PreservedPair q) (Q : L.PreservedPair 1) :
    ∃ y : Geom L.group, y⁻¹ * q * geomAut L.twist y ∈ L.pairTorus 1 Q ∧
      ∀ z : Geom L.group, y * z * y⁻¹ ∈ L.pairTorus q P ↔ z ∈ L.pairTorus 1 Q := by
  let := L.reductiveClosure.isAffineHom
  let := L.reductiveClosure.smooth
  let := L.reductiveClosure.connectedSpace
  have hact : (L.actionAt 1).hom = L.twistClosure.hom := by
    rw [QuasiSplitChart.actionAt, adjointAt, map_one, Iso.trans_hom, innerIso_one_hom,
      Category.comp_id]
  obtain ⟨x, φ, ψ, hx, ht⟩ := borelPairConjugacy (AlgebraicClosure F) (overClosure L.group)
    _ _ _ _ Q.b Q.t P.b P.t Q.pair P.pair
  have hb' := conjugated_range L.twistClosure ((geomEquiv L.group).symm q) x φ hx
    (by rw [← hact]; exact Q.preservesBorel) P.preservesBorel
  have ht' := conjugated_range L.twistClosure ((geomEquiv L.group).symm q) x
    (CommGroupScheme.groupIso ψ) ht (by rw [← hact]; exact Q.preservesTorus) P.preservesTorus
  have hd := pair_centralizes L.reductiveClosure Q.pair _ _ hb' ht'
  refine ⟨geomEquiv L.group x, ?_, ?_⟩
  · have hr := (mem_torusCentralizer_base_iff Q.t _).mpr hd
    rw [maximalTorusCentralizer _ _ L.reductiveClosure _ Q.t Q.pair.2.1] at hr
    rw [mem_pair]
    simp only [geomAut, geomIso, MulEquiv.trans_apply, map_mul, map_inv,
      MulEquiv.symm_apply_apply, mul_assoc]
    exact hr
  · intro z
    change Q.t ≫ ((overClosure L.group).innerIso x).hom =
      (CommGroupScheme.groupIso ψ).hom ≫ P.t at ht
    rw [mem_pair, mem_pair, ← SubgroupFunctor.range_iso_comp (CommGroupScheme.groupIso ψ) P.t,
      ← ht, ← SubgroupFunctor.basePoint_smul_range, SubgroupFunctor.mem_basePoint_smul,
      constantPoint_self, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply,
      ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]

private theorem discrepancy {G Γ : Type*} [Group G] [Group Γ] [MulDistribMulAction Γ G]
    (θ : G ≃* G) (T U : Subgroup G) (q y : G) (σ : Γ)
    (hθ : σ • θ y = θ (σ • y))
    (hT : ∀ t : G, σ • t ∈ T ↔ t ∈ T) (hU : ∀ t : G, σ • t ∈ U ↔ t ∈ U)
    (hζ : q * (σ • q)⁻¹ ∈ T) (hr : y⁻¹ * q * θ y ∈ U)
    (hy : ∀ z : G, y * z * y⁻¹ ∈ T ↔ z ∈ U) :
    let n := y⁻¹ * (σ • y)
    (∀ z : G, n * z * n⁻¹ ∈ U ↔ z ∈ U) ∧ n⁻¹ * θ n ∈ U := by
  let n := y⁻¹ * (σ • y)
  have hn : ∀ z : G, n * z * n⁻¹ ∈ U ↔ z ∈ U := by
    intro z
    rw [← hy, show y * (n * z * n⁻¹) * y⁻¹ = σ • (y * (σ⁻¹ • z) * y⁻¹) by
      rw [smul_mul', smul_mul', smul_inv', smul_inv_smul]
      dsimp [n]
      group, hT, hy, ← hU (σ⁻¹ • z), smul_inv_smul]
  refine ⟨hn, ?_⟩
  have ht : y⁻¹ * (q * (σ • q)⁻¹) * y ∈ U := (hy _).mp (by
    rw [show y * (y⁻¹ * (q * (σ • q)⁻¹) * y) * y⁻¹ = q * (σ • q)⁻¹ by group]
    exact hζ)
  have hu := U.mul_mem (U.inv_mem ht) hr
  rw [show (y⁻¹ * (q * (σ • q)⁻¹) * y)⁻¹ * (y⁻¹ * q * θ y) =
    y⁻¹ * (σ • q) * θ y by group] at hu
  have hv : n⁻¹ * (y⁻¹ * (σ • q) * θ y) * n ∈ U := (hn _).mp (by
    rw [show n * (n⁻¹ * (y⁻¹ * (σ • q) * θ y) * n) * n⁻¹ = y⁻¹ * (σ • q) * θ y by group]
    exact hu)
  have hw := U.mul_mem (U.inv_mem hv) ((hU _).mpr hr)
  rw [smul_mul', smul_mul', smul_inv', hθ] at hw
  convert hw using 1
  dsimp [n]
  rw [map_mul, map_inv]
  group

end PreservedPairTransport

open PreservedPairTransport

theorem preservedPairTransport : PreservedPairTransportStatement.{u} := by
  intro F _ _ L q P Q hq hT hU
  obtain ⟨y, hr, hy⟩ := conjugate P Q
  refine ⟨y, hr, hy, fun σ => ?_⟩
  exact discrepancy (geomAut L.twist) _ _ q y σ (smul_geomAut L.twist σ y)
    (hT σ) (hU σ) (center_mem P (hq.2.2 σ)) hr hy

end Langlands.Stabilization.TwistedElliptic
