import Langlands.TraceFormula.GeometricKernel.ClassFiniteness
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.Global.ArthurSiegelSetsProof
import Langlands.Global.AdelicRelativeSiegelDecomposition
import Langlands.Global.AdelicStandardParabolicFamilyConstruction
import Langlands.Global.AdelicStandardLeviCentralLift
import Langlands.Global.SimpleRootBoxCompact
import Langlands.Global.AdelicNormOneRootBox
import Langlands.Global.AdelicSplitCentreHeightCoordinates
import Langlands.Global.ArthurSiegelPartitionProof
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.GroupScheme.SubgroupFunctor.OpenEquality

/-!
# Levi-level finiteness for the class-finiteness theorem

Auxiliary results for the proof of
`Langlands.TraceFormula.GeometricKernel.Adelic.ClassFinitenessStatement` (module
`Langlands.TraceFormula.GeometricKernel.ClassFinitenessProof`):

* `exists_isCompact_siegel_normOne_bounded`: norm-one points of a Siegel set whose simple-root
  heights are bounded above lie in a compact set;
* `restrictIso`: the restriction of an automorphism `θ` of `G` to a `θ`-stable closed subgroup;
* `exists_finite_familyLeviSupport` and `exists_finite_leviSupport`: on a `θ`-stable standard
  Levi subgroup `M_R`, only finitely many rational points `m ∈ M_R(F)` satisfy
  `z y⁻¹ m v θ(y) ∈ Ω` with `y` in a Siegel set with bounded simple-root heights,
  `v ∈ U_R(𝔸)` and `z ∈ A_G`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open Langlands Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces AdelicSiegelFactors

section SiegelBox

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}

/-- A two-sided bound on `log ‖χ(a)‖` puts `a` in the corresponding character box. -/
theorem normCharacter_mem_box_of_abs_le {χ : characterLattice T}
    (a : PositiveRealTorus.intrinsicSubgroup F T) {c : ℝ}
    (h₁ : -c ≤ Real.log ((PositiveRealTorus.normCharacter F T χ a : ℝ≥0) : ℝ))
    (h₂ : Real.log ((PositiveRealTorus.normCharacter F T χ a : ℝ≥0) : ℝ) ≤ c) :
    (Real.exp c).toNNReal⁻¹ ≤
        (PositiveRealTorus.normCharacter F T χ a : ℝ≥0) ∧
      (PositiveRealTorus.normCharacter F T χ a : ℝ≥0) ≤ (Real.exp c).toNNReal := by
  have hpos : 0 < ((PositiveRealTorus.normCharacter F T χ a : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  constructor
  · rw [← NNReal.coe_le_coe, NNReal.coe_inv, Real.coe_toNNReal _ (Real.exp_pos c).le,
      ← Real.exp_neg]
    exact (Real.le_log_iff_exp_le hpos).mp h₁
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos c).le]
    exact (Real.log_le_iff_le_exp hpos).mp h₂

/-- **Compactness of norm-one Siegel points with bounded simple roots.** The points of the Siegel
set `S(T_1, ω)` that lie in `G(𝔸)^1` and whose height satisfies `β(H_0(y)) ≤ L` for every simple
root `β` lie in a compact set. -/
theorem exists_isCompact_siegel_normOne_bounded
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (T₁ : V T) (L : ℝ) :
    ∃ Y : Set (AdelicGroupPoints F G), IsCompact Y ∧
      ∀ y ∈ siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁, y ∈ normOneSubgroup F G →
        (∀ β ∈ simpleFinset ν hG hi, eval T β (height hi hK hρ y) ≤ L) → y ∈ Y := by
  let S : Set (characterLattice T) :=
    simpleRelativeRoots i ν ∪ Set.range (torusCharacterRestrict i)
  let c : ℝ := |L| + ∑ β ∈ simpleFinset ν hG hi, |eval T β T₁|
  let s : ℝ≥0 := (Real.exp c).toNNReal
  let box : Set (PositiveRealTorus.intrinsicSubgroup F T) :=
    {x | ∀ χ ∈ S, s⁻¹ ≤ (PositiveRealTorus.normCharacter F T χ x : ℝ≥0) ∧
      (PositiveRealTorus.normCharacter F T χ x : ℝ≥0) ≤ s}
  have hbox : IsCompact box := PositiveRealTorus.isCompact_characterBox F T hi.1.1
    (simpleRelativeRoots_restrictedCharacters_ratSpan_eq_top F G T i ν hG hi hν) s
  refine ⟨productSet F G T i ν (canonicalStandardFactors F G T i ν) C T (𝟙 T) box,
    isCompact_productSet F G T i ν (canonicalStandardFactors F G T i ν) C T (𝟙 T) hbox, ?_⟩
  intro y hy hy1 hyL
  obtain ⟨n, hn, m, hm, a, ha, k, hk, hya, hheight⟩ :=
    exists_height_eq_of_mem_siegelSet hG hi hν hK hρ C hC hy
  have hsum_nonneg : 0 ≤ ∑ β ∈ simpleFinset ν hG hi, |eval T β T₁| :=
    Finset.sum_nonneg fun β _ => abs_nonneg _
  have hc0 : 0 ≤ c := add_nonneg (abs_nonneg L) hsum_nonneg
  have hmem : a ∈ box := by
    intro χ hχ
    apply normCharacter_mem_box_of_abs_le
    · rw [← eval_height_positiveTorusMap hi hK hρ, ← hheight]
      rcases hχ with hχ | ⟨ψ, rfl⟩
      · have hβ : χ ∈ simpleFinset ν hG hi := (mem_simpleFinset hG hi).mpr hχ
        have h1 := ha χ hβ
        rw [map_sub, ← hheight] at h1
        have h2 : |eval T χ T₁| ≤ ∑ β ∈ simpleFinset ν hG hi, |eval T β T₁| :=
          Finset.single_le_sum (f := fun β => |eval T β T₁|) (fun β _ => abs_nonneg _) hβ
        have h3 := neg_abs_le (eval T χ T₁)
        have h4 := abs_nonneg L
        linarith
      · have h0 : eval T (torusCharacterRestrict i ψ) (height hi hK hρ y) = 0 := by
          rw [eval_eq_pair]
          change pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] ψ))
            (height hi hK hρ y) = 0
          rw [pair_restrict_height hi hK hρ, (characterLog_eq_zero_iff F G y).mpr hy1]
          rfl
        rw [h0]
        linarith
    · rw [← eval_height_positiveTorusMap hi hK hρ, ← hheight]
      rcases hχ with hχ | ⟨ψ, rfl⟩
      · have hβ : χ ∈ simpleFinset ν hG hi := (mem_simpleFinset hG hi).mpr hχ
        have h1 := hyL χ hβ
        have h4 := le_abs_self L
        linarith
      · have h0 : eval T (torusCharacterRestrict i ψ) (height hi hK hρ y) = 0 := by
          rw [eval_eq_pair]
          change pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] ψ))
            (height hi hK hρ y) = 0
          rw [pair_restrict_height hi hK hρ, (characterLog_eq_zero_iff F G y).mpr hy1]
          rfl
        rw [h0]
        exact hc0
  exact (mem_productSet_iff F G T i ν (canonicalStandardFactors F G T i ν) C T (𝟙 T) box y).mpr
    ⟨n, hn, m, hm, a, hmem, k, hk, hya⟩

end SiegelBox

section LeviAutomorphism

variable {F : Type} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}

/-- The image of a `θ`-stable represented subgroup under `θ` lies in the subgroup. -/
theorem range_comp_hom_le_of_preserves {j : M ⟶ G} {H : SubgroupFunctor G}
    (hj : H.IsRepresentedBy j) (θ : G ≅ G) (hH : H = H.comap θ.hom) :
    SubgroupFunctor.range (j ≫ θ.hom) ≤ SubgroupFunctor.range j := by
  rw [hj.2]
  refine SubgroupFunctor.le_def.mpr fun S x hx => ?_
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ≫ j.hom.hom ∈ H.carrier S := by
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact (comp_mem_iff θ hH _).mpr hy

/-- The image of a `θ`-stable represented subgroup under `θ⁻¹` lies in the subgroup. -/
theorem range_comp_inv_le_of_preserves {j : M ⟶ G} {H : SubgroupFunctor G}
    (hj : H.IsRepresentedBy j) (θ : G ≅ G) (hH : H = H.comap θ.hom) :
    SubgroupFunctor.range (j ≫ θ.inv) ≤ SubgroupFunctor.range j := by
  rw [hj.2]
  refine SubgroupFunctor.le_def.mpr fun S x hx => ?_
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ≫ j.hom.hom ∈ H.carrier S := by
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  rw [Grp.comp_hom_hom, ← Category.assoc]
  refine (comp_mem_iff θ hH _).mp ?_
  rw [inv_hom_comp]
  exact hy

variable {j : M ⟶ G} [Mono j.hom.hom.left] {H : SubgroupFunctor G}

/-- The restriction of an automorphism `θ` of `G` to a closed subgroup `M → G` representing a
`θ`-stable subgroup functor. -/
def restrictIso (hj : H.IsRepresentedBy j) (θ : G ≅ G) (hH : H = H.comap θ.hom) : M ≅ M where
  hom := SubgroupFunctor.rangeFactor (j ≫ θ.hom) j (range_comp_hom_le_of_preserves hj θ hH)
  inv := SubgroupFunctor.rangeFactor (j ≫ θ.inv) j (range_comp_inv_le_of_preserves hj θ hH)
  hom_inv_id := hj.hom_ext (by
    rw [Category.assoc, SubgroupFunctor.rangeFactor_comp, ← Category.assoc,
      SubgroupFunctor.rangeFactor_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp])
  inv_hom_id := hj.hom_ext (by
    rw [Category.assoc, SubgroupFunctor.rangeFactor_comp, ← Category.assoc,
      SubgroupFunctor.rangeFactor_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp])

theorem restrictIso_hom_comp (hj : H.IsRepresentedBy j) (θ : G ≅ G) (hH : H = H.comap θ.hom) :
    (restrictIso hj θ hH).hom ≫ j = j ≫ θ.hom :=
  SubgroupFunctor.rangeFactor_comp _ _ _

/-- On adelic points the restricted automorphism is compatible with the inclusion. -/
theorem map_adelicPointsIso_restrictIso [NumberField F] (hj : H.IsRepresentedBy j) (θ : G ≅ G)
    (hH : H = H.comap θ.hom) (x : AdelicGroupPoints F M) :
    map F M G j (adelicPointsIso F (restrictIso hj θ hH) x) =
      adelicPointsIso F θ (map F M G j x) := by
  simp only [adelicPointsIso_apply, ← map_comp_apply_of_hom, restrictIso_hom_comp]

end LeviAutomorphism

section LeviFinite

set_option quotPrecheck false

open PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "j" => fam.l J ≫ fam.p J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => map F M G j
local notation "U[" I "]" =>
  AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (fam.iU I ≫ fam.p I))
local notation "zM" => positivePointMap F M (fam.A J) (fam.a J)

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono
omit [NumberField F] in
local instance : IsClosedImmersion (fam.p J).hom.hom.left := fam.isClosedImmersion_p J

/-- **Finiteness on a standard Levi.** Fix a Siegel set `S^{P_J}(T₁, ω)` for the standard
parabolic `P_J`, an automorphism `θ` of `G` that restricts to an automorphism `θ_M` of the Levi
`M_J` and preserves `U_J(𝔸)`, a compact set `Ω` and a bound `L`. Only finitely many rational
points `δ ∈ M_J(F)` occur in a relation `z y⁻¹ δ v θ(y) ∈ Ω` with `y` in the Siegel set with
`β(H_0(y)) ≤ L` for the simple roots `β` of `J`, `v ∈ U_J(𝔸)` and `z ∈ A_G`. -/
theorem exists_finite_familyLeviSupport
    {K : Subgroup AG} (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)) (hC : C.compactSubgroup = K)
    (θ : G ≅ G) (θM : M ≅ M)
    (hθM : ∀ x : AM, jA (adelicPointsIso F θM x) = adelicPointsIso F θ (jA x))
    (hθU : ∀ u ∈ U[J], adelicPointsIso F θ u ∈ U[J])
    (SR : Finset (characterLattice fam.T)) (hSR : (SR : Set (characterLattice fam.T)) = J.val)
    (T₁ : V fam.T) {Ω : Set AG} (hΩ : IsCompact Ω) (L : ℝ) :
    ∃ S : Set AG, S.Finite ∧
      ∀ y ∈ siegelSet fam.maximalSplit hK hρ C SR T₁,
        (∀ β ∈ SR, eval fam.T β (height fam.maximalSplit hK hρ y) ≤ L) →
      ∀ δ ∈ rationalSubgroup F M, ∀ v ∈ U[J],
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        z * (y⁻¹ * jA δ * v * adelicPointsIso F θ y) ∈ Ω → jA δ ∈ S := by
  classical
  have hρL : Function.Bijective (restrictToTorus F tL fam.ν ∅) :=
    bijective_restrictToTorus_minimal F M fam.T tL fam.ν hL hiL hνL
  obtain ⟨CM, hCM, Ω₀, -, hdec⟩ := fam.exists_relativeSiegel_decomposition J hK hρ hρL C hC
  obtain ⟨Y, hY, hYmem⟩ := exists_isCompact_siegel_normOne_bounded hL hiL hνL
    (fam.projectedLevi_isIwasawaCompact J hK) hρL CM hCM T₁ L
  let Ω₂ : Set AG :=
    (fun p : AG × AG => p.1 * p.2 * (adelicPointsIso F θ p.1)⁻¹) '' ((K : Set AG) ×ˢ Ω)
  have hΩ₂ : IsCompact Ω₂ := (hK.isCompact.prod hΩ).image (by
    exact (continuous_fst.mul continuous_snd).mul
      ((adelicPointsIso F θ).continuous.comp continuous_fst).inv)
  let Ω₃ : Set AM := fam.leviProjection J '' (map F (fam.P J) G (fam.p J) ⁻¹' Ω₂)
  have hΩ₃ : IsCompact Ω₃ :=
    ((isClosedEmbedding_map F (fam.P J) G (fam.p J)).isCompact_preimage hΩ₂).image
      (fam.leviProjection J).continuous
  obtain ⟨SM, hSM⟩ :=
    CentralAverageProof.finite_indices hL hΩ₃ (adelicPointsIso F θM) Y Y hY hY
  refine ⟨(fun δ : rationalSubgroup F M => jA δ.val) '' (SM : Set (rationalSubgroup F M)),
    SM.finite_toSet.image _, ?_⟩
  intro y hy hyL δ hδ v hv z hz hΩz
  obtain ⟨u, w, yM, k, g, n₁, -, hyeq, hyMS, hyM1, -, hheight⟩ := hdec SR hSR T₁ y hy
  have hyMY : yM ∈ Y := hYmem yM hyMS hyM1 (fun β hβ => by
    have hβ' : β ∈ SR := by
      rw [← Finset.mem_coe, hSR, ← (fam.intrinsicStandardRootData J).2.2.1]
      exact (mem_simpleFinset hL hiL).mp hβ
    rw [← hheight β hβ']
    exact hyL β hβ')
  obtain ⟨zM', hzM', hzMeq, -⟩ := fam.exists_canonical_lift_of_central J hz
  have hUrep : (SubgroupFunctor.range (fam.iU J ≫ fam.p J)).IsRepresentedBy
      (fam.iU J ≫ fam.p J) := IsClosedSubgroup.isRepresentedBy_range (fam.closedU J)
  have lift : ∀ x ∈ U[J], ∃ x₀ : AdelicGroupPoints F (fam.U J),
      map F (fam.U J) G (fam.iU J ≫ fam.p J) x₀ = x :=
    fun x hx => (mem_range_map_iff_of_isRepresentedBy F hUrep x).mpr hx
  obtain ⟨u₀, hu₀⟩ := lift u.val u.2
  obtain ⟨v₀, hv₀⟩ := lift v hv
  obtain ⟨u₁, hu₁⟩ := lift _ (hθU u.val u.2)
  generalize hq : zM w * yM = q at hyeq
  have hzc : ∀ g : AG, g * z = z * g := Subgroup.mem_center_iff.mp
    (RestrictionSplitCentre.canonicalSubgroup_le_center F G hz)
  let π : AdelicGroupPoints F (fam.P J) :=
    map F M (fam.P J) (fam.l J) zM' * (map F M (fam.P J) (fam.l J) q)⁻¹ *
      (map F (fam.U J) (fam.P J) (fam.iU J) u₀)⁻¹ * map F M (fam.P J) (fam.l J) δ *
      map F (fam.U J) (fam.P J) (fam.iU J) v₀ * map F (fam.U J) (fam.P J) (fam.iU J) u₁ *
      map F M (fam.P J) (fam.l J) (adelicPointsIso F θM q)
  have e1 : map F (fam.P J) G (fam.p J) π = z * (jA q)⁻¹ * u.val⁻¹ * jA δ * v *
      adelicPointsIso F θ u.val * adelicPointsIso F θ (jA q) := by
    simp only [π, map_mul, map_inv, ← map_comp_apply_of_hom, hzMeq, hu₀, hv₀, hu₁, hθM]
  have hp : map F (fam.P J) G (fam.p J) π = k.val * (z * (y⁻¹ * jA δ * v *
      adelicPointsIso F θ y)) * (adelicPointsIso F θ k.val)⁻¹ := by
    rw [e1, hyeq, map_mul (adelicPointsIso F θ), map_mul (adelicPointsIso F θ),
      ← mul_assoc k.val z, hzc k.val]
    group
  have hπ₃ : fam.leviProjection J π ∈ Ω₃ :=
    ⟨π, show map F (fam.P J) G (fam.p J) π ∈ Ω₂ from ⟨(k.val, _), ⟨k.2, hΩz⟩, hp.symm⟩, rfl⟩
  have hlev : fam.leviProjection J π = zM' * q⁻¹ * δ * adelicPointsIso F θM q := by
    simp only [π, map_mul, map_inv, fam.leviProjection_levi J, fam.leviProjection_radical J,
      inv_one, mul_one]
  have ha : zM w ∈ RestrictionSplitCentre.canonicalSubgroup F M := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
      (fam.isCompatible J).splitComponent]
    exact ⟨w.val, w.2, rfl⟩
  have ha' : adelicPointsIso F θM (zM w) ∈ RestrictionSplitCentre.canonicalSubgroup F M :=
    RestrictionSplitCentre.map_mem_canonicalSubgroup θM ha
  have hac : ∀ g : AM, g * zM w = zM w * g := Subgroup.mem_center_iff.mp
    (RestrictionSplitCentre.canonicalSubgroup_le_center F M ha)
  have hac' : ∀ g : AM, g * adelicPointsIso F θM (zM w) = adelicPointsIso F θM (zM w) * g :=
    Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F M ha')
  have hz'' : zM' * (zM w)⁻¹ * adelicPointsIso F θM (zM w) ∈
      RestrictionSplitCentre.canonicalSubgroup F M :=
    mul_mem (mul_mem hzM' (inv_mem ha)) ha'
  have e2 : zM' * q⁻¹ * δ * adelicPointsIso F θM q =
      (zM' * (zM w)⁻¹ * adelicPointsIso F θM (zM w)) *
        (yM⁻¹ * δ * adelicPointsIso F θM yM) := by
    rw [← hq, map_mul (adelicPointsIso F θM)]
    have h1 := hac' (yM⁻¹ * δ)
    have h2 := hac yM⁻¹
    calc zM' * (zM w * yM)⁻¹ * δ * (adelicPointsIso F θM (zM w) * adelicPointsIso F θM yM)
        = zM' * (zM w)⁻¹ * (zM w * yM⁻¹ * (zM w)⁻¹) * δ * adelicPointsIso F θM (zM w) *
            adelicPointsIso F θM yM := by group
      _ = zM' * (zM w)⁻¹ * (yM⁻¹ * δ * adelicPointsIso F θM (zM w)) *
            adelicPointsIso F θM yM := by rw [← h2]; group
      _ = (zM' * (zM w)⁻¹ * adelicPointsIso F θM (zM w)) *
            (yM⁻¹ * δ * adelicPointsIso F θM yM) := by rw [h1]; group
  rw [hlev, e2] at hπ₃
  have hmem := hSM yM hyMY yM hyMY ⟨δ, hδ⟩ ⟨_, hz''⟩ hπ₃
  exact ⟨⟨δ, hδ⟩, Finset.mem_coe.mpr hmem, rfl⟩

end LeviFinite

section LeviFiniteStandard

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}

omit [Mono i.hom.hom.left] in
/-- **Finiteness on a standard Levi, standard form.** For a set `R` of simple roots whose
standard Levi `M_R` and radical `U_R` are `θ`-stable, only finitely many points
`m ∈ M_R(F)` occur in a relation `z y⁻¹ m v θ(y) ∈ Ω` with `y` in the Siegel set
`S^{P_R}(T₁, ω)` with `β(H_0(y)) ≤ L` for `β ∈ R`, `v ∈ U_R(𝔸)` and `z ∈ A_G`. -/
theorem exists_finite_leviSupport
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (θ : G ≅ G) {R : Set (characterLattice T)}
    (hR : R ⊆ simpleRelativeRoots i ν)
    (hLθ : standardLevi i ν R = (standardLevi i ν R).comap θ.hom)
    (hUθ : standardUnipotent i ν R = (standardUnipotent i ν R).comap θ.hom)
    (SR : Finset (characterLattice T)) (hSR : (SR : Set (characterLattice T)) = R)
    (T₁ : V T) {Ω : Set (AdelicGroupPoints F G)} (hΩ : IsCompact Ω) (L : ℝ) :
    ∃ S : Set (AdelicGroupPoints F G), S.Finite ∧
      ∀ y ∈ siegelSet hi hK hρ C SR T₁, (∀ β ∈ SR, eval T β (height hi hK hρ y) ≤ L) →
      ∀ m ∈ levi i ν R, ∀ v ∈ unipotent i ν R,
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        z * (y⁻¹ * m * v * adelicPointsIso F θ y) ∈ Ω → m ∈ S := by
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  let J : StandardIndex F G fam.i fam.ν := ⟨R, hR⟩
  have : Mono (fam.l J ≫ fam.p J).hom.hom.left := (fam.isClosedSubgroup_levi J).mono
  have hUJ : AdelicSubgroupPoints.adelicPoints F G
      (SubgroupFunctor.range (fam.iU J ≫ fam.p J)) = unipotent i ν R := by
    change AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range
      (Standard.unipotentToParabolic i ν R ≫ Standard.parabolicHom i ν R)) = _
    rw [Standard.unipotentToParabolic_comp]
  obtain ⟨S, hS, hmain⟩ := exists_finite_familyLeviSupport fam J hK hρ C hC θ
    (restrictIso (fam.isRepresentedBy_standardLevi J) θ hLθ)
    (map_adelicPointsIso_restrictIso (fam.isRepresentedBy_standardLevi J) θ hLθ)
    (fun u hu => by
      rw [hUJ] at hu ⊢
      exact (adelicPointsIso_mem_unipotent i ν R θ hUθ u).mpr hu)
    SR hSR T₁ hΩ L
  refine ⟨S, hS, ?_⟩
  intro y hy hyL m hm v hv z hz hΩz
  obtain ⟨δ, hδ, rfl⟩ := Subgroup.mem_map.mp hm
  have hjδ : map F _ G (Standard.leviHom i ν R) δ =
      map F (fam.M J) G (fam.l J ≫ fam.p J) δ := by
    change _ = map F _ G (Standard.leviToParabolic i ν R ≫ Standard.parabolicHom i ν R) δ
    rw [Standard.leviToParabolic_comp]
  change map F _ G (Standard.leviHom i ν R) δ ∈ S
  change z * (y⁻¹ * map F _ G (Standard.leviHom i ν R) δ * v * adelicPointsIso F θ y) ∈ Ω at hΩz
  rw [hjδ] at hΩz ⊢
  exact hmain y hy hyL δ hδ v (by rw [hUJ]; exact hv) z hz hΩz

end LeviFiniteStandard
end Langlands.TraceFormula.GeometricKernel.Adelic
