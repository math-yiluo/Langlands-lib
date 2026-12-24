import Langlands.TraceFormula.Ordinary.Truncation
import Langlands.GroupScheme.Rational.BruhatContractionReduction
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.Global.AdelicIntertwiningRadicalIntersection
import Langlands.Global.AdelicRelativeSiegelDecomposition
import Langlands.Global.AdelicMinimalParabolicNormCoordinatesProof
import Langlands.Global.AdelicSplitOverlapHeight
import Langlands.GroupScheme.Rational.ReductiveWeylFaithfulness

/-! # The Weyl origin from the heights of rational normalizer points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces AdelicSiegelFactors Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "M₀" => Standard.leviScheme i ν ∅
local notation "mMap" => AdelicGroupPoints.map F M₀ G (Standard.leviHom i ν ∅)
local notation "tMap" => AdelicGroupPoints.map F T.toGrp G i
local notation "H₀" => height hi hK hρ
local notation "N" => normalizerPoints i
local notation "W" => relativeWeylGroup i
local notation "r₀" => fun n : N => rational F G (basePointEquiv (n : Over.mk _ ⟶ G.X))

/-- Compatibility of the compact with rational Weyl representatives. -/
def HasLeviRepresentatives (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (K : Subgroup (AdelicGroupPoints F G)) : Prop :=
  ∀ n : normalizerPoints i, ∃ (m : AdelicGroupPoints F (Standard.leviScheme i ν ∅)) (k : K),
    (rational F G (basePointEquiv n.val))⁻¹ =
      AdelicGroupPoints.map F _ G (Standard.leviHom i ν ∅) m * k.val

omit [Mono i.hom.hom.left] [IsAffine G.X.left] in
include hG hi hν in
private theorem split_levi (m : AdelicGroupPoints F M₀) :
    ∃ (b : normOneSubgroup F M₀) (a : AdelicGroupPoints F T.toGrp),
      mMap m = mMap b.val * tMap a := by
  obtain ⟨T₁, j, hS⟩ := exists_siegelAlgebraicSetup_of_generic F i ν hG hi hν
  obtain ⟨_, _, _, hRL, _, hlevi, _⟩ := hS
  let t := torusToStandardLevi F G T i ν
  have hMc := Standard.isClosedSubgroup_leviHom i ν ∅
  let : IsAffineHom (M₀).X.hom := hMc.isAffineHom
  have hmax : IsMaximalSplitTorus t := hi.isMaximalSplitTorus_standardLeviTorusFactor i ν ∅
    (Standard.isRepresentedBy_leviHom i ν ∅) hMc
  have hcent : IsCentral t := by
    apply isCentral_of_range_le_torusCentralizer (Standard.isRepresentedBy_leviHom i ν ∅).1
    rw [torusToStandardLevi_comp, (Standard.isRepresentedBy_leviHom i ν ∅).2, hlevi]
  have hsplit : IsSplitComponent t := ⟨⟨hmax.1, hcent⟩, fun S s hs y hy => hmax.2 S s hs.1 y hy⟩
  let e := PositiveRealTorus.splitComponentNormOneDecomposition centralSplitTorusCharacter F M₀
    hRL.isConnectedReductive T t hsplit
  obtain ⟨⟨a, b⟩, he⟩ := e.surjective m
  refine ⟨b, a.val, ?_⟩
  rw [← he, PositiveRealTorus.splitComponentNormOneDecomposition_apply,
    (PositiveRealTorus.positivePointMap_commute F M₀ T t hcent a b.val).eq, map_mul]
  congr 1
  rw [PositiveRealTorus.positivePointMap_apply, ← map_comp_apply_of_hom, torusToStandardLevi_comp]

omit [Mono i.hom.hom.left] [IsAffine G.X.left] in
set_option maxHeartbeats 800000 in
include hG hi hν in
private theorem conjugate_normOne (n : N) (m : normOneSubgroup F M₀) :
    ∃ m' : normOneSubgroup F M₀, (r₀ n)⁻¹ * mMap m.val = mMap m'.val * (r₀ n)⁻¹ := by
  let j := Standard.leviHom i ν ∅
  let := (Standard.isRepresentedBy_leviHom i ν ∅).1
  obtain ⟨_, _, _, _, _, _, _, hlevi, _⟩ := exists_siegelAlgebraicSetup_of_generic F i ν hG hi hν
  have hr : SubgroupFunctor.range (j ≫ (G.innerIso n.val).inv) = SubgroupFunctor.range j := by
    refine (range_comp_iso_hom_eq_comap_inv j (G.innerIso n.val).symm).trans ?_
    rw [show SubgroupFunctor.range j = torusCentralizer i from
      (Standard.isRepresentedBy_leviHom i ν ∅).2.trans hlevi]
    exact torusCentralizer_comap_innerIso_normalizer i n
  let c := SubgroupFunctor.rangeFactor _ j hr.le
  refine ⟨mapNormOne F _ _ c m, ?_⟩
  have hc : c ≫ j = j ≫ (G.innerIso n.val).inv := SubgroupFunctor.rangeFactor_comp _ _ _
  have he : mMap (AdelicGroupPoints.map F _ _ c m.val) =
      (r₀ n)⁻¹ * mMap m.val * r₀ n := by
    rw [← map_comp_apply_of_hom, hc, map_comp_apply_of_hom]
    dsimp only
    rw [rational_basePointEquiv]
    exact comp_innerIso_inv_adelic n.val (mMap m.val)
  rw [mapNormOne_val, he, mul_inv_cancel_right]

omit [Mono i.hom.hom.left] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] in
private theorem height_normOne_mul (m : normOneSubgroup F M₀) (g : A) :
    H₀ (mMap m.val * g) = H₀ g := by
  unfold height
  rw [← Standard.leviToParabolic_comp, map_comp_apply_of_hom, hK.height_map_mul,
    characterLog_map, (characterLog_eq_zero_iff F _ _).mpr m.2, map_zero, zero_add]

variable (hrep : HasLeviRepresentatives i ν K)

omit [IsAffine G.X.left] in
include hG hν hrep in
set_option maxHeartbeats 800000 in
theorem height_normalizer_mul (u n : N) (χ : characterLattice T) :
    eval T χ (H₀ (r₀ (u * n))⁻¹) = eval T (weylAction i n χ) (H₀ (r₀ u)⁻¹) +
      eval T χ (H₀ (r₀ n)⁻¹) := by
  obtain ⟨m,k,hm⟩ := hrep u
  obtain ⟨m₁,a,ha⟩ := split_levi hG hi hν m
  obtain ⟨m₂,h₂⟩ := conjugate_normOne hG hi hν n m₁
  obtain ⟨a',ha',hχ⟩ := exists_map_mul_rational_normalizer i n a
  have ht : (r₀ n)⁻¹ * tMap a = tMap a' * (r₀ n)⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← ha', mul_inv_cancel_right]
  have hk (x : A) : H₀ (x * k.val) = H₀ x := by
    unfold height
    rw [hK.height_mul_right _ k.property]
  have hu : r₀ (u * n) = r₀ u * r₀ n := by
    simp only [Subgroup.coe_mul, map_mul]
  rw [hu, mul_inv_rev, hm, ha, ← mul_assoc, hk, hk, height_normOne_mul,
    ← mul_assoc, h₂, mul_assoc, height_normOne_mul, ht,
    StandardParabolicFamily.eval_height_torus_mul]
  rw [eval_height_torus, realParameterPairing_tmul, one_mul]
  exact congrArg (fun z : NNRealˣ => Real.log (z.val : ℝ) + eval T χ (H₀ (r₀ n)⁻¹)) (hχ χ)

omit [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] [Mono i.hom.hom.left] in
theorem height_normalizer_congr {u n : N} (he : (QuotientGroup.mk u : W) = QuotientGroup.mk n) :
    H₀ (r₀ u)⁻¹ = H₀ (r₀ n)⁻¹ := by
  have hc : (u⁻¹ * n : N).val ∈ centralizerPoints i :=
    Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp he)
  have hl : (u⁻¹ * n : N).val ∈ standardLeviPoints i ν ∅ :=
    torusCentralizer_le_standardLevi i ν _ _ (by
      beta_reduce
      rw [torusCentralizer_carrier_base]
      exact hc)
  have hp : (u⁻¹ * n : N).val ∈ (SubgroupFunctor.range
      (Standard.parabolicHom i ν ∅)).carrier _ := by
    rw [(Standard.isRepresentedBy_parabolicHom i ν _).2]
    exact standardLevi_le_standardParabolic i ν _ _ hl
  obtain ⟨p,hp⟩ : ∃ p, p ≫ (Standard.parabolicHom i ν ∅).hom.hom = (u⁻¹ * n : N).val := hp
  have hr : r₀ (u⁻¹ * n) * (r₀ n)⁻¹ = (r₀ u)⁻¹ := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv_cancel_right]
  rw [← hr]
  unfold height
  dsimp only
  rw [← hp, rational_basePointEquiv_comp, rationalNormOne_val, hK.height_rational_mul]

private def representative (w : W) : N := (QuotientGroup.mk_surjective w).choose

/-- Average of the heights of inverses of representatives of the relative Weyl group. -/
def weylOrigin (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) : V T :=
  let := hG.finite_relativeWeylGroup i hi
  let := Fintype.ofFinite (relativeWeylGroup i)
  (Fintype.card (relativeWeylGroup i) : ℝ)⁻¹ • ∑ w : relativeWeylGroup i,
    height hi hK hρ (rational F G (basePointEquiv (representative w).val))⁻¹

omit [IsAffine G.X.left] in
include hν hrep in
set_option maxHeartbeats 800000 in
theorem weylOrigin_eq (n : N) (χ : characterLattice T) :
    eval T χ (H₀ (r₀ n)⁻¹) = eval T χ (weylOrigin hG hi hK hρ) -
      eval T (weylAction i n χ) (weylOrigin hG hi hK hρ) := by
  let := hG.finite_relativeWeylGroup i hi
  let := Fintype.ofFinite W
  let f := fun w : W => H₀ (r₀ (representative w))⁻¹
  have hmk (w : W) : (QuotientGroup.mk (representative w) : W) = w :=
    (QuotientGroup.mk_surjective w).choose_spec
  let e := Equiv.mulRight (QuotientGroup.mk n : W)
  have he (w : W) : eval T χ (f (e w)) =
      eval T (weylAction i n χ) (f w) + eval T χ (H₀ (r₀ n)⁻¹) := by
    have hw : (QuotientGroup.mk (representative (e w)) : W) =
        QuotientGroup.mk (representative w * n) := by
      rw [hmk, QuotientGroup.mk_mul, hmk]
      rfl
    exact (congrArg (eval T χ) (height_normalizer_congr hi hK hρ hw)).trans
      (height_normalizer_mul hG hi hν hK hρ hrep (representative w) n χ)
  have hs := Equiv.sum_comp e (fun w => eval T χ (f w))
  simp only [he, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hc : (Fintype.card W : ℝ) ≠ 0 := by positivity
  change _ = eval T χ ((Fintype.card W : ℝ)⁻¹ • ∑ w, f w) -
    eval T (weylAction i n χ) ((Fintype.card W : ℝ)⁻¹ • ∑ w, f w)
  rw [map_smul, map_smul, map_sum, map_sum, smul_eq_mul, smul_eq_mul, ← hs]
  field_simp
  ring

end Langlands.TraceFormula.Ordinary.Truncation
