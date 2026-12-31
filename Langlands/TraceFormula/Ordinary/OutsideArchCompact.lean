import Langlands.Global.InfiniteAdelicMaximalCompactConjugacy
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.TraceFormula.Ordinary.OutsideKernelTwist
import Langlands.TraceFormula.Ordinary.OutsideSplitBorel

/-! # Archimedean compact subgroups in the projected Levi -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj

universe u
namespace Langlands.Global.InfinitePlaceGroupPoints
open private exists_conj_maximalCompact_to_unitary map_conj_map_conj from
  Langlands.Global.InfinitePlaceMaximalCompactConjugacy

/-- The compact subgroup on the source side need not be maximal. -/
theorem compact_conj_le_maximal (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (v : NumberField.InfinitePlace F)
    (K L : Subgroup (InfinitePlaceGroupPoints F G v))
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set (InfinitePlaceGroupPoints F G v))) (hL : IsMaximalCompact L) :
    ∃ a : InfinitePlaceGroupPoints F G v, K.map (MulAut.conj a).toMonoidHom ≤ L := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsTopologicalGroup (InfinitePlaceGroupPoints F G v) :=
    G.affinePointsIsTopologicalGroup (CommAlgCat.of F v.Completion)
  let Gv := completionBaseChange F G v
  have hGv : IsConnectedReductive Gv := isConnectedReductive_completionBaseChange F G hG v
  let : IsAffineHom Gv.X.hom := hGv.isAffineHom
  let : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  let : IsRCLikeNormedField v.Completion := v.completion_isRCLikeNormedField
  let : RCLike v.Completion := IsRCLikeNormedField.rclike v.Completion
  let e := completionBaseChangeHomeomorph F G v
  obtain ⟨d, ρ, hclosed, hstar⟩ :=
    SelfAdjointRealization.connectedReductiveSelfAdjointRealizationStatement v.Completion Gv hGv
  let : IsClosedImmersion ρ.hom.hom.left := hclosed
  let S := CommAlgCat.of v.Completion v.Completion
  let : TopologicalSpace (Gv.affinePoints S) := Gv.affinePointsTopologicalSpace S
  let ρ' := (ρ.affineMatrix S).comp e.toMonoidHom
  have hρ : Topology.IsClosedEmbedding ρ' :=
    (ρ.isClosedEmbedding_affineMatrix S hclosed).comp e.toHomeomorph.isClosedEmbedding
  have hrange : ρ'.range = (ρ.affineMatrix S).range := by
    ext g
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, congrArg (ρ.affineMatrix S) (e.apply_symm_apply x)⟩
  have hpoly : Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined ρ'.range :=
    hrange.symm ▸ ρ.affineMatrix_range_isPolynomiallyDefined v.Completion
  have hstar' : ∀ g ∈ ρ'.range, star g ∈ ρ'.range := hrange.symm ▸ hstar
  have hk : IsCompact (K.map ρ' : Set (Matrix.GeneralLinearGroup (Fin d) v.Completion)) := hK.image hρ.continuous
  obtain ⟨_, ⟨a, rfl⟩, hm⟩ := Langlands.Group.PolynomialStarCompactConjugacy.exists_conj_unitary
    ρ'.range (K.map ρ') hρ.isClosed_range hpoly hstar' hk (by
      rintro _ ⟨g, _, rfl⟩
      exact ⟨g, rfl⟩)
  have ha : K.map (MulAut.conj a⁻¹).toMonoidHom ≤
      Langlands.Group.MatrixPolarCompact.unitarySubgroup ρ' := by
    rintro _ ⟨g, hg, rfl⟩
    apply (Langlands.Group.MatrixPolarCompact.mem_unitarySubgroup ρ' _).mpr
    change (ρ' (a⁻¹ * g * (a⁻¹)⁻¹)).val ∈ Matrix.unitaryGroup (Fin d) v.Completion
    simpa only [map_mul, map_inv, inv_inv] using hm (ρ' g) ⟨g, hg, rfl⟩
  obtain ⟨b, hb⟩ := exists_conj_maximalCompact_to_unitary ρ' hρ hpoly hstar' L hL
  rw [← hb] at ha
  have h := Subgroup.map_mono (f := (MulAut.conj b).toMonoidHom) ha
  have hone : (MulAut.conj (1 : InfinitePlaceGroupPoints F G v)).toMonoidHom =
      MonoidHom.id _ := by ext; simp
  rw [map_conj_map_conj, map_conj_map_conj, mul_inv_cancel, hone, Subgroup.map_id] at h
  exact ⟨_, h⟩

end Langlands.Global.InfinitePlaceGroupPoints

namespace Langlands.Global.InfiniteAdelicGroupPoints

theorem compact_conj_le_maximal (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (K L : Subgroup (InfiniteAdelicGroupPoints F G)) (hG : IsConnectedReductive G)
    (hK : IsCompact (K : Set (InfiniteAdelicGroupPoints F G))) (hL : IsMaximalCompact L) :
    ∃ a : InfiniteAdelicGroupPoints F G, ∀ k ∈ K, a * k * a⁻¹ ∈ L := by
  let e := completions F G
  let H := K.map e.toMonoidHom
  let I := L.map e.toMonoidHom
  have hH : IsCompact (H : Set (∀ w, InfinitePlaceGroupPoints F G w)) := hK.image e.continuous
  have hI : IsMaximalCompact I := hL.map e
  choose t ht using fun w => InfinitePlaceGroupPoints.compact_conj_le_maximal F G w
    (H.map (Pi.evalMonoidHom _ w)) _ hG (hH.image (continuous_apply w)) (hI.map_eval w)
  refine ⟨e.symm t, fun k hk => ?_⟩
  have hs : t * e k * t⁻¹ ∈ I := by
    rw [hI.eq_pi_map_eval, Subgroup.mem_pi]
    intro w _
    exact ht w ⟨_, ⟨e k, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨y, hy, hey⟩ := hs
  have : y = e.symm t * k * (e.symm t)⁻¹ := by
    apply e.injective
    change e y = t * e k * t⁻¹ at hey
    simpa only [map_mul, map_inv, e.apply_symm_apply] using hey
  exact this ▸ hy

end Langlands.Global.InfiniteAdelicGroupPoints

open Langlands.Global Langlands.Global.AdelicGroupPoints
namespace Langlands.TraceFormula.Ordinary.OutsideRatios
namespace InducingKernel
open Local.ConstantTerm

/-- A central Levi element conjugate into the compact lies in its projection. -/
theorem mem_compactLevi_of_conj {G M : Type} [Group G] [TopologicalSpace G] [Group M]
    [TopologicalSpace M] (I : IwasawaChart G M) (m : M) (hm : ∀ n, m * n = n * m)
    (a : G) (ha : a * I.i m * a⁻¹ ∈ I.K) : m ∈ compactLevi I := by
  obtain ⟨n, u, hu, k, hk, h⟩ := I.factor a⁻¹
  let p := I.leviHomeomorph (n, ⟨u, hu⟩)
  let q := I.leviHomeomorph (m, 1)
  have hp : a⁻¹ = p.val * k := h
  have hq : q.val = I.i m := by simp [q]
  refine ⟨p⁻¹ * q * p, ?_, ?_⟩
  · change p.val⁻¹ * q.val * p.val ∈ I.K
    rw [hq]
    have he : a = k⁻¹ * p.val⁻¹ := by rw [← mul_inv_rev, ← hp, inv_inv]
    rw [hp, he] at ha
    convert I.K.mul_mem (I.K.mul_mem hk ha) (I.K.inv_mem hk) using 1
    group
  · change projectLevi I (p⁻¹ * q * p) = m
    rw [map_mul, map_mul, map_inv, mul_assoc, show projectLevi I q = m from projectLevi_apply I m 1,
      hm, inv_mul_cancel_left]

end InducingKernel

namespace SplitDual.Upper
open InducingKernel
variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)

/-- Archimedean points in the Levi projection of the chart compact. -/
def archLevi : Subgroup (InfiniteAdelicGroupPoints F (group F)) :=
  (compactLevi (testChart F C hC)).comap (ofInfinite F (group F)).toMonoidHom

theorem le_archLevi (K : Subgroup (InfiniteAdelicGroupPoints F (group F)))
    (hK : IsCompact (K : Set (InfiniteAdelicGroupPoints F (group F)))) : K ≤ archLevi F C hC := by
  let j := (group F).affinePointsTarget (diagonal F) (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
  have hj : Continuous j := (group F).continuous_affinePointsTarget _ (diagonal F)
  let J := ofInfinite F (ambientGroup F)
  obtain ⟨a, ha⟩ := InfiniteAdelicGroupPoints.compact_conj_le_maximal F (ambientGroup F)
    (K.map j) _ (reductive_ambient F) (hK.image hj)
    (testChart_maximal F C hC).isMaximalCompact_comap_ofInfinite
  intro k hk
  apply mem_compactLevi_of_conj (testChart F C hC) (ofInfinite F (group F) k) _ (J a)
  · rw [testChart_embed, embed, map_ofInfinite, ← map_inv, ← map_mul, ← map_mul]
    exact ha (j k) ⟨k, hk, rfl⟩
  · intro n
    exact (adelicCoordinate F).injective (by rw [map_mul, map_mul, mul_comm])

theorem archLevi_maximal : IsMaximalCompact (archLevi F C hC) := by
  have h := compactLevi_compact (testChart F C hC)
  refine ⟨(h.image (infinite F (group F)).continuous).of_isClosed_subset
    (h.isClosed.preimage (ofInfinite F (group F)).continuous) ?_, ?_⟩
  · exact fun k hk => ⟨ofInfinite F (group F) k, hk, infinite_ofInfinite F (group F) k⟩
  · exact fun K hK hle => le_antisymm (le_archLevi F C hC K hK) hle

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
