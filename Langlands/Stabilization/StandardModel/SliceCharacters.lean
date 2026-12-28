import Langlands.Stabilization.StandardModel.SliceRestriction
import Langlands.Stabilization.StandardModel.SliceTranslation

/-! # Identification of the parity character on a regular slice -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.RegularSlice

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction WeylCoordinates
open WeylDisplacement (point covers)
open RootParity (Points chi)
open RootOrientations (Lattice)

variable {n : ℕ} {G A : Subgroup (ComplexGL n)} {s : ComplexGL n}
  (B : BasedTorus A) (Q : BasedTorus G) (hl : B.T ≤ Q.T)

theorem dual {d e : ℕ} (r : (Fin d → ℤ) →ₗ[ℤ] (Fin e → ℤ)) (v : Fin e → ℝ) :
    ∃ w : Fin d → ℝ, ∀ a, ∑ i, (a i : ℝ) * w i = ∑ j, (r a j : ℝ) * v j := by
  refine ⟨fun i => ∑ j, (r (Pi.single i 1) j : ℝ) * v j,fun a => ?_⟩
  have he : ∑ i, a i • (Pi.single i 1 : Fin d → ℤ) = a := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← he,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,
    Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

include hl in
theorem exists_ordered (hr : Reductive G)
    (hc : neutral G ⊓ Subgroup.centralizer (B.T : Set _) = Q.T) :
    ∃ Q' : BasedTorus G, Q'.T = Q.T ∧ ∃ hl' : B.T ≤ Q'.T, Ordered B Q' hl' := by
  obtain ⟨w,hw⟩ := dual (restriction B Q hl) (TorusChamber.chamber (neutral G) B.chart).choose
  have hf : Set.Finite {a | IsRoot (neutral G) Q.chart a} :=
    Set.finite_coe_iff.mp (TorusChamber.finite_roots _ _)
  let R := hf.toFinset.filter fun a => SliceSpectrum.positive G B (restriction B Q hl a)
  have hR (a) : a ∈ R ↔ IsRoot (neutral G) Q.chart a ∧
      SliceSpectrum.positive G B (restriction B Q hl a) := by
    rw [Finset.mem_filter,Set.Finite.mem_toFinset]; rfl
  have hreg (a) (ha : IsRoot (neutral G) Q.chart a) : (∑ i, (a i : ℝ) * w i) ≠ 0 := by
    rw [hw]
    exact (TorusChamber.chamber (neutral G) B.chart).choose_spec _
      (restrict_root B Q hl hr hc ha)
  exact ⟨⟨Q.T,Q.chart,Q.le,Q.maximal,R,⟨w,hreg,fun a => by rw [hw]; exact hR a⟩⟩,rfl,hl,hR⟩

theorem parity_prod (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (z) :
    RootParity.parity Q z = ∏ a ∈ Q.positive, chi a z := by
  have he : RootOrientations.pairs Q = Q.positive := by
    apply Finset.filter_true_of_mem
    obtain ⟨_,_,hp⟩ := Q.chamber
    intro a ha
    exact (MatrixRootLine.line hm hw (TorusCentralizer.neutral_reductive hr)
      (neutral_idem _) Q.chart Q.le Q.maximal ((hp a).mp ha).1).1
  rw [RootParity.parity,he,MonoidHom.finsetProd_apply]

theorem parity_restrict (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (hB : B.T = P.T) (ho : Ordered B Q hl)
    (z : Points B.chart.rank) :
    RootParity.parity Q (embedding B Q hl z) = SliceSpectrum.parity G B s hf z := by
  let M := SliceSpectrum.pairs G B s hf
  let r := restriction B Q hl
  let S := Q.positive.image r ∪ M.image Prod.fst
  have hS (a) (ha : a ∈ S) : SliceSpectrum.positive G B a := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
      exact ((ho b).mp hb).2
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (SliceSpectrum.mem.mp hp).2.2
  have hi : ∀ i ∈ Q.positive, r i ∈ S :=
    fun _ h => Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have hj : ∀ p ∈ M, p.1 ∈ S :=
    fun _ h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  rw [parity_prod Q hm hw hr,SliceSpectrum.parity,MonoidHom.finsetProd_apply]
  have he (a) : chi a (embedding B Q hl z) = chi (r a) z := (restrict_eval B Q hl a z).symm
  simp_rw [he]
  rw [← Finset.prod_fiberwise_of_maps_to' hi (fun a => chi a z),
    ← Finset.prod_fiberwise_of_maps_to' hj (fun a => chi a z)]
  refine Finset.prod_congr rfl fun a ha => ?_
  rw [Finset.prod_const,Finset.prod_const,ambient_card B Q hl hm hw hr ho a (hS a ha),
    SliceSpectrum.joint_card hm hw hr hs hf P B hB a (hS a ha)]

theorem restrict_fixed (hc : B.T ≤ Subgroup.centralizer {s})
    (F : Change Q.chart Q.chart s) (a : Lattice Q) :
    restriction B Q hl (F.lattice a) = restriction B Q hl a := by
  apply character_inj
  intro z
  have he : F.points (embedding B Q hl z) = embedding B Q hl z := by
    apply WeylDisplacement.injective Q
    have h : point Q (F.points (embedding B Q hl z)) =
        s * point Q (embedding B Q hl z) * s⁻¹ := F.conjugate _
    have h' : point B z * s = s * point B z :=
      Subgroup.mem_centralizer_singleton_iff.mp (hc (B.chart.coord z).property)
    rw [h,embed_point,← h',mul_inv_cancel_right]
  rw [restrict_eval,restrict_eval]
  exact (congrArg (torusCharacter (F.lattice a)) he.symm).trans (F.pairing _ _)

theorem fixed_positive (hs : s ∈ G) (hc : B.T ≤ Subgroup.centralizer {s})
    (ho : Ordered B Q hl) (F : Change Q.chart Q.chart s) (a : Lattice Q) :
    F.lattice a ∈ Q.positive ↔ a ∈ Q.positive := by
  rw [ho,ho,restrict_fixed B Q hl hc F]
  exact and_congr (WeylIndependence.rootMap (P := Q) (Q := Q) hs F |>.roots a).symm Iff.rfl

theorem parity_invariant (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hc : B.T ≤ Subgroup.centralizer {s})
    (ho : Ordered B Q hl) (F : Change Q.chart Q.chart s) (z) :
    RootParity.parity Q (F.points z) = RootParity.parity Q z := by
  rw [parity_prod Q hm hw hr,parity_prod Q hm hw hr]
  symm
  refine Finset.prod_bij (fun a _ => F.lattice a)
    (fun a ha => (fixed_positive B Q hl hs hc ho F a).mpr ha)
    (fun _ _ _ _ h => F.lattice.injective h) ?_ (fun _ _ => (F.pairing _ _).symm)
  intro b hb
  obtain ⟨a,rfl⟩ := F.lattice.surjective b
  exact ⟨a,(fixed_positive B Q hl hs hc ho F a).mp hb,rfl⟩

theorem matches_of_ordered (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (P : BasedTorus (cent G s)) (hB : B.T = P.T) (ho : Ordered B Q hl)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) : Matches G Q B hf hn := by
  constructor
  · intro u v he
    have h := WeylDisplacement.injective Q (he.trans (embed_point B Q hl v).symm)
    rw [h,parity_restrict B Q hl hm hw hr hs hf P hB ho]
  · rintro u ⟨x,hx⟩
    have hi : s⁻¹ ∈ Subgroup.normalizer (Q.T : Set _) := Subgroup.inv_mem _ hn
    obtain ⟨F⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp hi)
    have hc : B.T ≤ Subgroup.centralizer {s⁻¹} := by
      intro y hy
      have h := (neutral_le_self _ (P.le (hB.le hy))).2
      have h' : Commute y s := Subgroup.mem_centralizer_singleton_iff.mp h
      exact Subgroup.mem_centralizer_singleton_iff.mpr h'.inv_right.eq
    obtain ⟨z,hz⟩ := covers Q x.property
    have he : u = F.points z * z⁻¹ := by
      apply WeylDisplacement.injective Q
      have e : point Q (F.points z) = s⁻¹ * point Q z * s⁻¹⁻¹ := F.conjugate _
      rw [map_mul,map_inv,e,hz,inv_inv,← hx]
      rfl
    rw [he,map_mul,map_inv,parity_invariant B Q hl hm hw hr (G.inv_mem hs) hc ho F]
    rw [mul_inv_cancel₀]
    rw [parity_prod Q hm hw hr]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => RootParity.ne _ _

end Langlands.Stabilization.StandardModel.RegularSlice
