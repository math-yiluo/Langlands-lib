import Langlands.Stabilization.TwistedElliptic.MatrixComparison
import Langlands.Stabilization.Coefficient.AutomorphismsProof
import Langlands.Stabilization.Coefficient.DeltaProof

/-! # Transport of the restriction diagram by the central intersection -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic GroupScheme Global

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

section

variable {X Z Y : Type*} [AddCommGroup X] [AddCommGroup Z] [AddCommGroup Y]
  {b : X →+ Z} {r : Z →+ Y} {C C' T : Type*} [AddGroup C] [AddGroup C'] [AddGroup T]
  {D P P' : Type*}

/-- Change coordinates on the central components and the overlap, leaving
both character maps and the degree-one term unchanged. -/
def CoefficientIndices.transport (E : CoefficientIndices b r C T D P) (e : C ≃+ C') (f : P ≃ P') :
    CoefficientIndices b r C' T D P' := by
  let q := E.projection.comp e.symm.toAddMonoidHom
  have hq : q.range = E.projection.range := by
    ext y
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨e.symm c,rfl⟩
    · rintro ⟨c,rfl⟩
      exact ⟨e c, congrArg E.projection (e.symm_apply_apply c)⟩
  refine ⟨E.injective, e.toAddMonoidHom.comp E.boundary, e.injective.comp E.boundary_injective,
    q, ?_, (AddEquiv.addSubgroupCongr hq).toEquiv.trans E.degreeOne, E.overlap.trans f⟩
  ext c
  change (∃ y, e (E.boundary y) = c) ↔ E.projection (e.symm c) = 0
  rw [← AddMonoidHom.mem_ker, ← E.exactness]
  exact exists_congr fun _ => e.eq_symm_apply.symm

end

namespace CentralDifference

variable {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {b c : W → ComplexGL L.n} {D : EndoscopicDatum L b} {E : EndoscopicDatum L c}
  {F : Type} [Field F] [NumberField F] (A : GlobalData F D) (A' : GlobalData F E)
  (hL : L.toMatrixLGroup.IsReductiveModel) (hD : HasDiagonalCartan D.dual)
  (hE : HasDiagonalCartan E.dual)
  (h : ∀ z : center L.toMatrixLGroup, z.val ∈ D.dual ↔ z.val ∈ E.dual)

include A hL hD in
/-- Centrality makes the commutator independent of the choice of a lift of `w`. -/
theorem lift_iff_ambient (z : center L.toMatrixLGroup) :
    z.val ∈ centralLifts D ↔ ∀ x ∈ L.group, x.1 * z.val * x.1⁻¹ * z.val⁻¹ ∈ D.dual := by
  rw [(automorphismIndices A hL hD).1 _ z.property]
  refine ⟨fun hz x hx => ?_, fun hz x hx => hz x (D.le hx)⟩
  obtain ⟨s, _, hs⟩ := D.split
  let y := s x.2
  have hy : y ∈ D.group := (hs x.2).1
  have hyx : y.1⁻¹ * x.1 ∈ L.dual := by
    change (y.1⁻¹ * x.1, 1) ∈ L.group
    have he : (y.1⁻¹ * x.1, (1 : W)) = y⁻¹ * x := by
      refine Prod.ext rfl ?_
      change 1 = (s x.2).2⁻¹ * x.2
      rw [(hs x.2).2, inv_mul_cancel]
    rw [he]
    exact L.group.mul_mem (L.group.inv_mem (D.le hy)) hx
  have hc := Subgroup.mem_centralizer_iff.mp z.property.2 _ hyx
  have eq : x.1 * z.val * x.1⁻¹ = y.1 * z.val * y.1⁻¹ := by
    calc
      _ = y.1 * (y.1⁻¹ * x.1 * z.val) * x.1⁻¹ := by group
      _ = _ := by rw [hc]; group
  rw [eq]
  exact hz y hy

include A A' hL hD hE h in
theorem lifts_eq : centralLifts D = centralLifts E := by
  ext z
  by_cases hz : z ∈ center L.toMatrixLGroup
  · rw [lift_iff_ambient A hL hD ⟨z,hz⟩, lift_iff_ambient A' hL hE ⟨z,hz⟩]
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨y, hy, _⟩ := A.G.action x hx ⟨z,hz⟩
    exact h ⟨_, (center L.toMatrixLGroup).mul_mem (hy ▸ y.property)
      ((center L.toMatrixLGroup).inv_mem hz)⟩
  · exact iff_of_false (fun h => hz h.1) (fun h => hz h.1)

include h in
theorem overlap_eq : overlap D = overlap E := by
  ext z
  by_cases hz : z ∈ neutral (fixedG L)
  · have hc := Delta.fixedG_le_center L (Delta.neutral_le (fixedG L) hz)
    have hc' (U : Subgroup (ComplexGL L.n)) (hu : U ≤ L.dual) :
        z ∈ Subgroup.centralizer (U : Set _) := Subgroup.mem_centralizer_iff.mpr fun x hx =>
      Subgroup.mem_centralizer_iff.mp hc.2 x (hu hx)
    exact ⟨fun hd => ⟨hz, (h ⟨z,hc⟩).mp hd.2.1, hc' _ E.dual_le⟩,
      fun he => ⟨hz, (h ⟨z,hc⟩).mpr he.2.1, hc' _ D.dual_le⟩⟩
  · exact iff_of_false (fun h => hz h.1) (fun h => hz h.1)

attribute [local instance] connectedComponent_normal

private def componentsCongr {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H K : Subgroup G} (h : H = K) : CentralComponents H ≃+ CentralComponents K := by
  subst K
  exact AddEquiv.refl _

private def quotientCongr {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H H' : Subgroup G} {K : Subgroup H} {K' : Subgroup H'} [K.Normal] [K'.Normal]
    (h : H = H') (hk : ∀ x : H, ∀ y : H', x.val = y.val → (x ∈ K ↔ y ∈ K')) :
    CentralComponents (H ⧸ K) ≃+ CentralComponents (H' ⧸ K') := by
  subst H'
  have : K = K' := Subgroup.ext fun x => hk x x rfl
  subst K'
  exact AddEquiv.refl _

/-- Equal central intersections identify the components of the central quotients. -/
def componentEquiv : CentralComponents (centralQuotient D) ≃+ CentralComponents (centralQuotient E) :=
  quotientCongr (lifts_eq A A' hL hD hE h) fun x y he => by
    have hx : centralMap D x = 1 ↔ x.val ∈ D.dual :=
      QuotientGroup.eq_one_iff (⟨x.val, x.property.2⟩ : D.aut)
    have hy : centralMap E y = 1 ↔ y.val ∈ E.dual :=
      QuotientGroup.eq_one_iff (⟨y.val, y.property.2⟩ : E.aut)
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hx, hy, ← he]
    exact h ⟨x.val,x.property.1⟩

include A A' hL hD hE h in
theorem transportDiagram {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    {hG : IsConnectedReductive G} (hd : MatrixPairing.HasDiagram hG θ D) :
    MatrixPairing.HasDiagram hG θ E := by
  obtain ⟨p, R, T, t, ⟨J⟩⟩ := hd
  exact ⟨p, R, T, t, ⟨J.transport (componentEquiv A A' hL hD hE h)
    (componentsCongr (overlap_eq h)).toEquiv⟩⟩

end CentralDifference
end Langlands.Stabilization.TwistedElliptic
