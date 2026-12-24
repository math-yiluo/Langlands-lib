import Langlands.TraceFormula.Ordinary.WeylOrigin
import Langlands.Global.AdelicIwasawaAssembly
import Langlands.Global.IntegralIwasawaFamilyProof

/-! # Assembling local compact subgroups compatible with rational Weyl representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj Pointwise Classical

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme Global AdelicGroupPoints CoordinateCompactAssembly CoordinateCompactPatching
  AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "A" => AdelicGroupPoints F G
local notation "M₀" => Standard.leviScheme i ν ∅
local notation "P₀" => Standard.parabolicScheme i ν ∅
local notation "j" => Standard.leviHom i ν ∅
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "mMap" => AdelicGroupPoints.map F M₀ G j
local notation "π₀" => atPlace F G
local notation "m₀" => fun v => GroupScheme.affinePointsTarget M₀ j (placeCompletion F v)
local notation "N" => normalizerPoints i
local notation "W" => relativeWeylGroup i
local notation "r₀" => fun n : N => rational F G (basePointEquiv (n : Over.mk _ ⟶ G.X))

/-- Local Iwasawa maximal compact with Levi factorizations of rational normalizer points. -/
def IsWeylCompactAt (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (v : Place F) (K : Subgroup (PlaceGroupPoints F G v)) : Prop :=
  IsLocalIwasawaCompact ((Standard.parabolicScheme i ν ∅).affinePointsTarget
    (Standard.parabolicHom i ν ∅) (placeCompletion F v)) K ∧
  ∀ n : normalizerPoints i, ∃ m : PlaceGroupPoints F (Standard.leviScheme i ν ∅) v,
    ((Standard.leviScheme i ν ∅).affinePointsTarget (Standard.leviHom i ν ∅)
      (placeCompletion F v) m)⁻¹ * atPlace F G v (rational F G (basePointEquiv n.val)) ∈ K

omit [Mono i.hom.hom.left] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] in
private theorem representative_difference {n u : N}
    (he : (QuotientGroup.mk n : W) = QuotientGroup.mk u) :
    ∃ m : AdelicGroupPoints F M₀, mMap m * r₀ u = r₀ n := by
  have hc : (n * u⁻¹ : N).val ∈ centralizerPoints i := by
    have h : (QuotientGroup.mk (n * u⁻¹) : W) = 1 := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, he, mul_inv_cancel]
    exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp h)
  have hl : (n * u⁻¹ : N).val ∈ standardLeviPoints i ν ∅ :=
    torusCentralizer_le_standardLevi i ν _ _ (by
      beta_reduce
      rw [torusCentralizer_carrier_base]
      exact hc)
  obtain ⟨m,hm⟩ : ∃ m, m ≫ (j).hom.hom = (n * u⁻¹ : N).val := by
    have hr : (n * u⁻¹ : N).val ∈ (SubgroupFunctor.range j).carrier _ := by
      rw [(Standard.isRepresentedBy_leviHom i ν _).2]
      exact hl
    exact hr
  refine ⟨(rationalNormOne F M₀ (basePointEquiv m)).val, ?_⟩
  rw [← rational_basePointEquiv_comp, hm]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, inv_mul_cancel_right]

omit [Mono i.hom.hom.left] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] in
private theorem assemble_levi [IsAffine (M₀).X.left]
    (L : ∀ v, Subgroup (PlaceGroupPoints F G v)) (hL : ∀ v, IsWeylCompactAt i ν v (L v))
    (habsorb : ∀ a : A, ∀ᶠ v in cofinite, π₀ v a ∈ L v) :
    HasLeviRepresentatives i ν (coordinateSubgroup (fun v => (π₀ v).toMonoidHom) L) := by
  intro n
  let a : A := (r₀ n)⁻¹
  have he : r₀ n⁻¹ = a := by simp only [a, Subgroup.coe_inv, map_inv]
  have hloc (v : Place F) : ∃ m : PlaceGroupPoints F M₀ v, (m₀ v m)⁻¹ * π₀ v a ∈ L v := by
    rw [← he]
    exact (hL v).2 n⁻¹
  let q (v : Place F) : PlaceGroupPoints F M₀ v := if π₀ v a ∈ L v then 1 else (hloc v).choose
  have hq (v) : (m₀ v (q v))⁻¹ * π₀ v a ∈ L v := by
    by_cases hv : π₀ v a ∈ L v
    · simp [q, hv]
    · simpa [q,hv] using (hloc v).choose_spec
  obtain ⟨m,hm⟩ := exists_atPlace_eq_of_eventually_one F M₀ q
    ((habsorb a).mono fun v hv => by simp [q,hv])
  refine ⟨m, ⟨(mMap m)⁻¹ * a, ?_⟩, (mul_inv_cancel_left _ _).symm⟩
  intro v
  change π₀ v ((mMap m)⁻¹ * a) ∈ L v
  rw [map_mul, map_inv, atPlace_map, hm]
  exact hq v

omit [Mono i.hom.hom.left] in
include hG hi hν in
set_option maxHeartbeats 1200000 in
/-- Assemble the compact subgroup, preserving maximality, Iwasawa decomposition
and all the rational normalizer factorizations simultaneously. -/
theorem exists_weylCompact_of_local
    (hloc : ∀ v : Place F, ∃ L, IsWeylCompactAt i ν v L) :
    ∃ K : Subgroup A, IsParabolicIwasawaCompact F G P₀ p₀ K ∧ HasLeviRepresentatives i ν K := by
  obtain ⟨_,_,_,_,hP,_⟩ := exists_siegelAlgebraicSetup_of_generic F i ν hG hi hν
  let : IsClosedImmersion (p₀).hom.hom.left := hP.isParabolicSubgroup.isClosedSubgroup
  let : IsAffine (P₀).X.left := isAffine_of_isAffineHom (p₀).hom.hom.left
  let : IsClosedImmersion (j).hom.hom.left := Standard.isClosedSubgroup_leviHom i ν ∅
  let : IsAffine (M₀).X.left := isAffine_of_isAffineHom (j).hom.hom.left
  obtain ⟨Kfin,hfin,habs,hint⟩ := IntegralIwasawaFamily.existenceStatement F G hG P₀ p₀
    hP.isParabolicSubgroup
  let K₀ := extendFinite F G Kfin
  have hI : IsUniformlyIntegral F G K₀ := hint
  have hgood : ∀ᶠ v in cofinite, IsWeylCompactAt i ν v (K₀ v) := by
    let := hG.finite_relativeWeylGroup i hi
    let u := fun w : W => (QuotientGroup.mk_surjective w).choose
    have hmem (w : W) : ∀ᶠ v in cofinite, π₀ v (r₀ (u w)) ∈ K₀ v :=
      eventually_atPlace_mem_of_finite F G habs _
    have hmin : ∀ᶠ v : Place F in cofinite,
        IsLocalIwasawaCompact ((P₀).affinePointsTarget p₀ (placeCompletion F v)) (K₀ v) :=
      eventually_place_of_finite F (hfin.mono fun v hv => ⟨⟨hv.1,hv.2.1⟩,hv.2.2⟩)
    filter_upwards [hmin, eventually_all.mpr hmem] with v hv hm
    refine ⟨hv, fun n => ?_⟩
    let w : W := QuotientGroup.mk n
    obtain ⟨m,h⟩ := representative_difference (ν := ν) (n := n) (u := u w)
      (QuotientGroup.mk_surjective w).choose_spec.symm
    refine ⟨atPlace F M₀ v m, ?_⟩
    change (m₀ v (atPlace F M₀ v m))⁻¹ * π₀ v (r₀ n) ∈ K₀ v
    rw [← h, map_mul, atPlace_map, inv_mul_cancel_left]
    exact hm w
  let L := patchFamily (IsWeylCompactAt i ν) hloc K₀
  have hL (v) : IsWeylCompactAt i ν v (L v) := good_patchFamily _ hloc K₀ v
  have heq : ∀ᶠ v in cofinite, L v = K₀ v := patchFamily_eventually_eq _ hloc K₀ hgood
  have ha (a : A) : ∀ᶠ v in cofinite, π₀ v a ∈ L v := by
    filter_upwards [heq, eventually_atPlace_mem_of_finite F G (K := K₀) habs a] with v hv hv'
    rwa [hv]
  refine ⟨_, ⟨?_, ?_⟩, assemble_levi L hL ha⟩
  · exact compact_maximal_coordinateSubgroup (hI.of_eventuallyEq heq).compactProductLift
      (fun _ _ h => ext_atPlace F G h) (fun v => (π₀ v).continuous)
      (fun v => (hL v).1.1.1) (fun v => (hL v).1.1.2)
  · exact range_mul_coordinateSubgroup_eq_univ (AdelicGroupPoints.map F P₀ G p₀).toMonoidHom
      (fun v => (atPlace F P₀ v).toMonoidHom)
      (fun v => (P₀).affinePointsTarget p₀ (placeCompletion F v))
      (fun v x => atPlace_map F P₀ p₀ v x) ha
      (fun q hq => exists_atPlace_eq_of_eventually_one F P₀ q hq) (fun v => (hL v).1.2)

end Langlands.TraceFormula.Ordinary.Truncation
