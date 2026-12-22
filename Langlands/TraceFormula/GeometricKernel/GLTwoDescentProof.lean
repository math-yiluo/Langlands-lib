import Langlands.TraceFormula.GeometricKernel.GLTwoDescent
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Descent and the radical average for the Borel subtraction on `GL₂`

`descentStatement` proves `GLTwo.DescentStatement`. The radical is realized as the
unipotent radical of the Borel index in the standard parabolic family of `GL₂`, whose
range is the upper unitriangular subgroup functor. `ParabolicDescentStatement` then
applies to the rational Borel with the identity twist, the trivial character and the
full mask. `DiagonalDescentStatement` applies to the two-term family formed by the full
group with constant cutoff and the Borel with the strict cutoff.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.GLTwo

open Global GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private local instance : IsAffine group.X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth group.X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

namespace DescentProof

local notation "N" => AdelicSubgroupPoints.adelicPoints ℚ group radical
local notation "Λ" => AdelicSubgroupPoints.rationalSubgroup ℚ group radical
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup ℚ group
local notation "H" => RestrictionSplitCentre.canonicalRationalSubgroup ℚ group
local notation "X" => LeftCosetSpace (borel.subgroupOf principal)
local notation "E" => GeneralLinearGroupPoints.adelicHomeomorph ℚ 2
local notation "Q₂" => GeneralLinearGroupPoints.rationalEquiv ℚ 2
local notation "ρ" => AdelicGL.rational ℚ 2
local notation "R₂" => RankinSelbergGlobal.Unfolding.rationalSubgroupEquiv ℚ 2
local notation "wt" => Langlands.GeneralLinear.twoBlockWeight (rfl : 1 + 1 = 2)
local notation "inclQ" => MonoidHom.comp (AdelicGroupPoints.rational ℚ group)
  (MulEquiv.toMonoidHom (MulEquiv.symm Q₂))

private local instance : IsClosed (N : Set Points) :=
  GeneralLinearBlockUnipotent.isClosed_adelicPoints ℚ (rfl : 1 + 1 = 2)

section Matrices

variable {R : Type} [CommRing R]

/-- Membership in the upper unitriangular block subgroup of `GL₂`, in coordinates. -/
private theorem mem_radical_iff (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g ∈ GroupScheme.GeneralLinear.blockUnipotentSubgroup R wt ↔
      g.val 0 0 = 1 ∧ g.val 1 1 = 1 ∧ g.val 1 0 = 0 := by
  have hw : ∀ i j : Fin 2, wt i ≤ wt j ↔ j ≤ i := by decide
  rw [GroupScheme.GeneralLinear.mem_blockUnipotentSubgroup]
  constructor
  · intro h
    exact ⟨(h 0 0 le_rfl).trans (Matrix.one_apply_eq 0),
      (h 1 1 le_rfl).trans (Matrix.one_apply_eq 1),
      (h 1 0 ((hw 1 0).mpr (by decide))).trans (Matrix.one_apply_ne (by decide))⟩
  · rintro ⟨h0, h1, h2⟩ i j hij
    have hji := (hw i j).mp hij
    fin_cases i <;> fin_cases j
    · exact h0.trans (Matrix.one_apply_eq 0).symm
    · exact absurd hji (by decide)
    · exact h2.trans (Matrix.one_apply_ne (by decide)).symm
    · exact h1.trans (Matrix.one_apply_eq 1).symm

/-- An element of `GL₂` is upper triangular exactly when its lower entry vanishes. -/
private theorem mem_upper_iff (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    g ∈ Langlands.GeneralLinear.upperTriangularSubgroup 2 R ↔ g.val 1 0 = 0 := by
  rw [Langlands.GeneralLinear.mem_upperTriangularSubgroup_iff]
  refine ⟨fun h => h 1 0 (by decide), fun h i j hij => ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd hij (by decide)
  · exact absurd hij (by decide)
  · exact h
  · exact absurd hij (by decide)

/-- Conjugation by an upper triangular element of `GL₂` preserves the upper
unitriangular matrices. -/
private theorem conj_unitriangular {g u : Matrix.GeneralLinearGroup (Fin 2) R}
    (hg : g.val 1 0 = 0) (hu : u.val 0 0 = 1 ∧ u.val 1 1 = 1 ∧ u.val 1 0 = 0) :
    (g * u * g⁻¹).val 0 0 = 1 ∧ (g * u * g⁻¹).val 1 1 = 1 ∧ (g * u * g⁻¹).val 1 0 = 0 := by
  obtain ⟨h0, h1, h2⟩ := hu
  have hl : (g⁻¹).val * g.val = 1 := Units.inv_mul g
  have hr : g.val * (g⁻¹).val = 1 := Units.mul_inv g
  have e00 := congrFun (congrFun hl 0) 0
  have e10 := congrFun (congrFun hl 1) 0
  have f11 := congrFun (congrFun hr 1) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at e00 f11
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_ne (by decide)] at e10
  rw [hg] at e00 e10 f11
  have hi : (g⁻¹).val 1 0 = 0 := by
    linear_combination -(g⁻¹).val 1 0 * e00 + (g⁻¹).val 0 0 * e10
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, h2, hg, hi]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e00
  · linear_combination f11
  · ring

end Matrices

/-- The adelic points of the radical are the upper unitriangular adelic matrices. -/
private theorem mem_radical_adelic (x : Points) :
    x ∈ N ↔ (E x).val 0 0 = 1 ∧ (E x).val 1 1 = 1 ∧ (E x).val 1 0 = 0 :=
  (GroupScheme.GeneralLinear.mem_blockUnipotent_affinePoints_iff (CommRingCat.of ℚ)
    (CommAlgCat.of ℚ (Adeles ℚ)) wt x).trans (mem_radical_iff _)

/-- The rational points of the radical are the upper unitriangular rational matrices. -/
private theorem mem_radical_rational (q : RationalGroupPoints ℚ group) :
    q ∈ AdelicSubgroupPoints.rationalPoints ℚ group radical ↔
      (Q₂ q).val 0 0 = 1 ∧ (Q₂ q).val 1 1 = 1 ∧ (Q₂ q).val 1 0 = 0 :=
  (GroupScheme.GeneralLinear.mem_blockUnipotent_affinePoints_iff (CommRingCat.of ℚ)
    (CommAlgCat.of ℚ ℚ) wt q).trans (mem_radical_iff _)

/-- The matrix of a principal element, computed from a rational point representing it. -/
private theorem rationalSubgroupEquiv_eq {c : principal}
    {q : RationalGroupPoints ℚ group}
    (hq : AdelicGroupPoints.rational ℚ group q = c.val) : R₂ c = Q₂ q := by
  apply AdelicGL.rational_injective ℚ 2
  rw [RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv ℚ 2, ← hq]
  exact GeneralLinearGroupPoints.adelicEquiv_rational ℚ 2 q

private theorem inclQ_matrix (g : Matrix.GeneralLinearGroup (Fin 2) ℚ) : E (inclQ g) = ρ g := by
  change E (AdelicGroupPoints.rational ℚ group ((Q₂).symm g)) = _
  rw [GeneralLinearGroupPoints.adelicHomeomorph_rational, MulEquiv.apply_symm_apply]

private theorem inclQ_eq (c : principal) : inclQ (R₂ c) = c.val := by
  apply (E).injective
  rw [inclQ_matrix]
  exact RankinSelbergGlobal.Unfolding.adelicEquiv_rationalSubgroupEquiv ℚ 2 c

/-- The rational radical lies in the rational Borel, by the rational Borel comparison. -/
private theorem lattice_mem_borel (hc : CutoffStatement) (r : Λ) : r.val.val ∈ borel := by
  obtain ⟨q, hq⟩ := r.property
  have hq' : AdelicGroupPoints.rational ℚ group q.val = r.val.val := congrArg Subtype.val hq
  let c : principal := ⟨r.val.val, q.val, hq'⟩
  refine (hc.2.1 c).mpr ?_
  rw [rationalSubgroupEquiv_eq (c := c) hq', mem_upper_iff]
  exact ((mem_radical_rational q.val).mp q.property).2.2

/-- The adelic matrices of the rational Borel are upper triangular. -/
private theorem borel_lower {t : Points} (ht : t ∈ borel) : (E t).val 1 0 = 0 := by
  obtain ⟨s, -, rfl⟩ := ht
  have h := (GeneralLinearStandardFamily.mem_range_map_p_blockIndex_iff
    (Langlands.GeneralLinear.BlockShape.singletons 2) _).mp ⟨s, rfl⟩
  exact ((Langlands.GeneralLinear.BlockShape.singletons_mem_parabolic_iff (Adeles ℚ) _).mp h)
    (show (0 : Fin 2) < 1 by decide)

/-- The rational Borel normalizes the adelic radical. -/
private theorem conj_mem_radical {t n : Points} (ht : t ∈ borel) (hn : n ∈ N) :
    t * n * t⁻¹ ∈ N := by
  refine (mem_radical_adelic _).mpr ?_
  rw [map_mul, map_mul, map_inv]
  exact conj_unitriangular (borel_lower ht) ((mem_radical_adelic n).mp hn)

/-- The rational Borel normalizes the rational radical. -/
private theorem conj_lattice (hc : CutoffStatement) {t : Points} (ht : t ∈ borel) (r : Λ) :
    ∃ r' : Λ, r'.val.val = t * r.val.val * t⁻¹ := by
  let c : principal := ⟨t, hc.1 ht⟩
  have hu : (R₂ c).val 1 0 = 0 := (mem_upper_iff _).mp ((hc.2.1 c).mp ht)
  obtain ⟨q, hq⟩ := r.property
  have hq' : inclQ (Q₂ q.val) = r.val.val := by
    change AdelicGroupPoints.rational ℚ group ((Q₂).symm (Q₂ q.val)) = _
    rw [MulEquiv.symm_apply_apply]
    exact congrArg Subtype.val hq
  have hm := conj_unitriangular hu ((mem_radical_rational q.val).mp q.property)
  have hq'' : (Q₂).symm (R₂ c * Q₂ q.val * (R₂ c)⁻¹) ∈
      AdelicSubgroupPoints.rationalPoints ℚ group radical :=
    (mem_radical_rational _).mpr (by rw [MulEquiv.apply_symm_apply]; exact hm)
  refine ⟨⟨AdelicSubgroupPoints.rational ℚ group radical ⟨_, hq''⟩, ⟨_, hq''⟩, rfl⟩, ?_⟩
  change inclQ (R₂ c * Q₂ q.val * (R₂ c)⁻¹) = t * r.val.val * t⁻¹
  rw [map_mul, map_mul, map_inv, inclQ_eq c, hq']

/-- The weight of the singleton block shape and the two-block weight of `1 + 1 = 2`
define the same order on `Fin 2`. -/
private theorem weight_iff (a b : Fin 2) :
    GroupScheme.GeneralLinear.blockShapeWeight (Langlands.GeneralLinear.BlockShape.singletons 2) a ≤
        GroupScheme.GeneralLinear.blockShapeWeight
          (Langlands.GeneralLinear.BlockShape.singletons 2) b ↔
      wt a ≤ wt b := by
  revert a b
  decide

/-- The unipotent radical of the Borel index of the standard family is the radical. -/
private theorem range_radical :
    SubgroupFunctor.range ((GeneralLinearStandardFamily.family ℚ 2).iU
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2)) ≫
      (GeneralLinearStandardFamily.family ℚ 2).p
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2))) = radical := by
  rw [GeneralLinearStandardFamily.range_iU_comp_p_blockIndex,
    ← GroupScheme.GeneralLinear.blockUnipotent_blockShapeWeight]
  ext T x
  rw [GroupScheme.GeneralLinear.mem_blockUnipotent, GroupScheme.GeneralLinear.mem_blockUnipotent]
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_left (weight_iff a b)

/-- The rational kernel is a locally finite sum, hence jointly continuous. -/
private theorem continuous_groupKernel (f : Points → ℂ) (hf : Continuous (average f))
    (hfin : Endoscopy.Truncation.FiniteKernel (F := ℚ) (G := group)
      (ContinuousMulEquiv.refl _) (average f)) :
    Continuous (Function.uncurry (groupKernel f)) := by
  have hc : ∀ δ : principal,
      Continuous fun p : Points × Points => average f (p.1⁻¹ * δ.val * p.2) :=
    fun δ => hf.comp ((continuous_fst.inv.mul continuous_const).mul continuous_snd)
  have hlf : LocallyFinite fun δ : principal =>
      Function.support fun p : Points × Points => average f (p.1⁻¹ * δ.val * p.2) := by
    intro p
    obtain ⟨B, hBc, hB⟩ := exists_compact_mem_nhds p.1
    obtain ⟨C, hCc, hC⟩ := exists_compact_mem_nhds p.2
    refine ⟨B ×ˢ C, prod_mem_nhds hB hC, (hfin B C hBc hCc).subset ?_⟩
    rintro δ ⟨q, hq, hqBC⟩
    exact ⟨q.1, hqBC.1, q.2, hqBC.2, hq⟩
  have heq : Function.uncurry (groupKernel f) =
      fun p : Points × Points => ∑ᶠ δ : principal, average f (p.1⁻¹ * δ.val * p.2) := by
    funext p
    show ∑' δ : principal, average f (p.1⁻¹ * δ.val * p.2) = _
    refine tsum_eq_finsum ((hfin {p.1} {p.2} isCompact_singleton isCompact_singleton).subset ?_)
    intro δ hδ
    exact ⟨p.1, rfl, p.2, rfl, hδ⟩
  rw [heq]
  exact continuous_finsum hc hlf

/-- Reindexing a rational sum by left and right multiplication. -/
private theorem rational_sum_translate (f : Points → ℂ) (P : Subgroup Points) (a b : P)
    (x y : Points) :
    (∑' p : P, average f ((a.val * x)⁻¹ * p.val * (b.val * y))) =
      ∑' p : P, average f (x⁻¹ * p.val * y) := by
  let e := (Equiv.mulLeft a⁻¹).trans (Equiv.mulRight b)
  refine Eq.trans ?_ (e.tsum_eq (fun p : P => average f (x⁻¹ * p.val * y)))
  apply tsum_congr
  intro p
  change _ = average f (x⁻¹ * ((a.val⁻¹ * p.val) * b.val) * y)
  rw [mul_inv_rev]
  simp only [mul_assoc]

/-- The rational kernel is invariant under simultaneous translation by the centre. -/
private theorem group_central (f : Points → ℂ) (z : Points) (hz : z ∈ Z) (x : Points) :
    groupKernel f (z * x) (z * x) = groupKernel f x x := by
  have hc : ∀ b, b * z = z * b :=
    Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center ℚ group hz)
  apply tsum_congr
  intro p
  have he : (z * x)⁻¹ * p.val * (z * x) = x⁻¹ * p.val * x :=
    calc (z * x)⁻¹ * p.val * (z * x) = x⁻¹ * (z⁻¹ * (p.val * z)) * x := by group
      _ = x⁻¹ * p.val * x := by rw [hc p.val]; group
  rw [he]

private theorem principal_cosets :
    Subsingleton (LeftCosetSpace (principal.subgroupOf principal)) := by
  constructor
  intro c d
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective _ c
  obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective _ d
  exact (LeftCosetSpace.mk_eq_mk_iff _ _ _).mpr (y * x⁻¹).property

private theorem principal_diagonal (K : Points → Points → ℂ)
    (hK : ∀ a ∈ principal, ∀ x, K (a * x) (a * x) = K x x) (x : Points) :
    parabolicDiagonal principal principal (fun _ => 1) K x = K x x := by
  let c := LeftCosetSpace.mk (principal.subgroupOf principal) 1
  unfold parabolicDiagonal
  rw [tsum_eq_single c (fun d hd => (hd (principal_cosets.elim d c)).elim)]
  exact (one_mul _).trans (hK _ (c.out : principal).property x)

/-- The full group with constant cutoff and a singleton coset space, and the Borel
with the strict cutoff and sign minus, form the signed family. -/
private theorem two_terms (hd : DiagonalDescentStatement) (hc : CutoffStatement)
    (K L : Points → Points → ℂ) (hK : Continuous (Function.uncurry K))
    (hL : Continuous (Function.uncurry L))
    (hΓ : ∀ a ∈ principal, ∀ x, K (a * x) (a * x) = K x x)
    (hB : ∀ a ∈ borel, ∀ x, L (a * x) (a * x) = L x x)
    (hz : ∀ z ∈ Z, ∀ x, K (z * x) (z * x) = K x x ∧ L (z * x) (z * x) = L x x)
    (t : ℝ) :
    let k := fun x => K x x - parabolicDiagonal principal borel (cutoff t) L x
    let kQ := fun q : RestrictionSplitCentre.CanonicalQuotient ℚ group => k (q.out : Points)
    (∀ r : X → principal, (∀ c, LeftCosetSpace.mk (borel.subgroupOf principal) (r c) = c) →
      ∀ x, HasSum (fun c => let y := (r c).val * x
                            cutoff t y * L y y)
        (parabolicDiagonal principal borel (cutoff t) L x)) ∧
    ArthurTruncation.IsLocallyBoundedInvariant H k ∧ Measurable kQ ∧
    ∀ x, kQ (LeftCosetSpace.mk H x) = k x := by
  let P : Bool → Subgroup Points := fun i => if i then principal else borel
  let d : Bool → ℕ := fun i => if i then 0 else 1
  let c : Bool → Points → ℂ := fun i => if i then fun _ => 1 else cutoff t
  let M : Bool → Points → Points → ℂ := fun i => if i then K else L
  have hp : ∀ i, P i ≤ principal := by
    rintro (_ | _)
    · exact hc.1
    · exact le_rfl
  have hcut : ∀ i, ArthurTruncation.IsLocallyBoundedInvariant (P i) (c i) := by
    rintro (_ | _)
    · exact hc.2.2.2.2.2.1 t
    · exact ⟨measurable_const, fun _ _ => ⟨‖(1 : ℂ)‖, fun _ _ => le_rfl⟩, fun _ _ _ => rfl⟩
  have hcont : ∀ i, Continuous (Function.uncurry (M i)) := by
    rintro (_ | _)
    · exact hL
    · exact hK
  have hinv : ∀ i, ∀ a ∈ P i, ∀ x, M i (a * x) (a * x) = M i x x := by
    rintro (_ | _)
    · exact hB
    · exact hΓ
  have hcent : ∀ i, ∀ z ∈ Z, ∀ x, c i (z * x) = c i x ∧ M i (z * x) (z * x) = M i x x := by
    rintro (_ | _) z h x
    · refine ⟨?_, (hz z h x).2⟩
      change cutoff t (z * x) = cutoff t x
      simp only [cutoff, hc.2.2.2.2.1 z h x]
    · exact ⟨rfl, (hz z h x).1⟩
  have hfin : ∀ i, ∀ C : Set Points, IsCompact C →
      {q : LeftCosetSpace ((P i).subgroupOf principal) |
        ∃ x ∈ C, c i ((q.out : principal).val * x) ≠ 0}.Finite := by
    rintro (_ | _) C hC
    · exact (hc.2.2.2.2.2.2 C hC).2 t
    · let : Subsingleton (LeftCosetSpace ((P true).subgroupOf principal)) := principal_cosets
      exact Set.Finite.of_subsingleton _
  have he : modifiedDiagonal principal P d c M =
      fun x => K x x - parabolicDiagonal principal borel (cutoff t) L x := by
    funext x
    simp [modifiedDiagonal, P, c, M, d, principal_diagonal K hΓ, sub_eq_add_neg]
  obtain ⟨hr, hk⟩ := hd (F := ℚ) (G := group) (isConnectedReductive_generalLinear ℚ (Fin 2))
    P d c M hp hcut hcont hinv hcent hfin
  rw [he] at hk
  exact ⟨hr false, hk⟩

end DescentProof

open DescentProof

/-- The radical average and quotient descent for the Borel subtraction on split `GL₂`
over `ℚ`, from the central average, parabolic descent, diagonal descent and the
strict cutoff. -/
theorem descentStatement : DescentStatement := by
  intro hca hpd hdd hc
  have hG := isConnectedReductive_generalLinear ℚ (Fin 2)
  have hU := (GeneralLinearStandardFamily.family ℚ 2).isUnipotentRadical
    (GeneralLinearStandardFamily.blockIndex ℚ 2 (Langlands.GeneralLinear.BlockShape.singletons 2))
  have hcpt : CompactSpace
      (AdelicSubgroupPoints.RationalQuotient ℚ group radical) := by
    have h := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent ℚ
      ((GeneralLinearStandardFamily.family ℚ 2).iU
          (GeneralLinearStandardFamily.blockIndex ℚ 2
            (Langlands.GeneralLinear.BlockShape.singletons 2)) ≫
        (GeneralLinearStandardFamily.family ℚ 2).p
          (GeneralLinearStandardFamily.blockIndex ℚ 2
            (Langlands.GeneralLinear.BlockShape.singletons 2)))
      hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
    rwa [range_radical] at h
  have key := hpd (F := ℚ) (G := group)
    ((GeneralLinearStandardFamily.family ℚ 2).iU
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2)) ≫
      (GeneralLinearStandardFamily.family ℚ 2).p
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2)))
    hG hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  dsimp only at key
  revert key
  generalize hcl : AdelicSubgroupPoints.isClosed_adelicPoints_range ℚ group
    ((GeneralLinearStandardFamily.family ℚ 2).iU
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2)) ≫
      (GeneralLinearStandardFamily.family ℚ 2).p
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2))) = icl
  clear hcl
  revert icl
  generalize hV : SubgroupFunctor.range
    ((GeneralLinearStandardFamily.family ℚ 2).iU
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2)) ≫
      (GeneralLinearStandardFamily.family ℚ 2).p
        (GeneralLinearStandardFamily.blockIndex ℚ 2
          (Langlands.GeneralLinear.BlockShape.singletons 2))) = V
  rw [range_radical] at hV
  subst hV
  intro icl key N Λ dq H X
  refine ⟨AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isProbabilityMeasure
    ℚ group radical, ?_⟩
  intro f hf hcf S
  have hAvg := (hca (F := ℚ) (G := group) hG (tsupport f) hcf).2.2 f hf (subset_tsupport f)
  have htest : Endoscopy.Truncation.KernelTest (F := ℚ) (G := group) 1 (average f) := hAvg.2.1
  have hfin : Endoscopy.Truncation.FiniteKernel (F := ℚ) (G := group)
      (ContinuousMulEquiv.refl _) (average f) := hAvg.2.2.2 (ContinuousMulEquiv.refl _)
  have hK := key borel (ContinuousMulEquiv.refl _) 1 (average f) Set.univ hc.1
    (lattice_mem_borel hc) (fun t ht n hn => conj_mem_radical ht hn)
    (fun t ht r => conj_lattice hc ht r) (fun p hp => hp) (fun z hz => hz) continuous_const
    (fun _ _ => rfl) (fun _ _ => rfl) htest
    (fun p _ _ => ⟨fun _ => Set.mem_univ p, fun _ => Set.mem_univ _⟩)
  obtain ⟨hsum, -, hint, hcont, hcent, htrans⟩ := hK
  have hKc := continuous_groupKernel f htest.continuous hfin
  have hLc : Continuous (Function.uncurry (borelKernel f)) := hcont
  have hsumG : ∀ x y : Points,
      HasSum (fun g : principal => average f (x⁻¹ * g.val * y)) (groupKernel f x y) := by
    intro x y
    refine (summable_of_hasFiniteSupport
      ((hfin {x} {y} isCompact_singleton isCompact_singleton).subset ?_)).hasSum
    intro δ hδ
    exact ⟨x, rfl, y, rfl, hδ⟩
  refine ⟨hKc, hLc, fun x y => ⟨hsumG x y, ?_, hint x y, rfl⟩, ?_⟩
  · intro n
    obtain ⟨hs, he⟩ := hsum x y n
    have hs' : Summable (fun p : borel => average f (x⁻¹ * p.val * (n.val * y))) := by
      simp only [Set.indicator_univ, MonoidHom.one_apply, Circle.coe_one, one_mul] at hs
      exact hs
    have he' : S x y (LeftCosetSpace.mk Λ n) =
        ∑' p : borel, average f (x⁻¹ * p.val * (n.val * y)) := by
      refine he.trans ?_
      unfold rationalSum
      simp only [Set.indicator_univ, MonoidHom.one_apply, Circle.coe_one, one_mul]
      rfl
    rw [he']
    exact hs'.hasSum
  · intro t
    exact two_terms hdd hc (groupKernel f) (borelKernel f) hKc hLc
      (fun a h x => rational_sum_translate f principal ⟨a, h⟩ ⟨a, h⟩ x x)
      (fun a h x => htrans a h a h
        (fun p _ => ⟨fun _ => Set.mem_univ p, fun _ => Set.mem_univ _⟩) x x)
      (fun z h x => ⟨group_central f z h x, hcent ⟨z, h⟩ ⟨z, h⟩ x x⟩) t

end Langlands.TraceFormula.GeometricKernel.GLTwo
