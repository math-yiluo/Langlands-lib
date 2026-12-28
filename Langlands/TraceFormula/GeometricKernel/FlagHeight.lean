import Langlands.TraceFormula.GeometricKernel.FlagLevi
import Langlands.Global.AdelicIntertwiningStabilizer

/-! # Centralizer translations of the projected flag heights -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic TwistedParabolic.OrbitCones
  Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "L₀" => project hG hi D b.perm
local notation "ht" => height hi hK hρ
local notation "M" => fun I => AdelicSubgroupPoints.adelicPoints F G (standardLevi i ν (R I))

include hν in
omit [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 600000 in
/-- The projected minimal height is additive on the left by the full adelic Levi. -/
theorem project_adelicLevi_mul (I : Index b.perm) (m : M I) (g : A) :
    L₀ I (ht (m.val * g)) = L₀ I (ht m.val) + L₀ I (ht g) := by
  have hS := roots_subset b.perm I
  have hker := (parabolicSpacesComparison F G hG T i hi ν hν D (R I) hS).2.2.2.1
  rw [← sub_eq_zero,← map_add,← map_sub]
  apply project_eq_zero_of_mem_corootSpan hG hi D hν
  rw [← hker,LinearMap.mem_ker,map_sub,map_add,sub_eq_zero]
  simp only [Idempotence.toCharacterDual_height hG hi hν hK hρ hS]
  have hm := standardLevi_le_standardParabolic i ν (R I) _ m.property
  rw [← (Standard.isRepresentedBy_parabolicHom i ν (R I)).2] at hm
  obtain ⟨p,hp⟩ := SubgroupFunctor.mem_range.mp hm
  have he : AdelicGroupPoints.map F _ _ (Standard.parabolicHom i ν (R I)) p = m.val := hp
  rw [← he,(Idempotence.isIwasawaCompact_standard hG hi hν hK hS).height_map_mul,
    (Idempotence.isIwasawaCompact_standard hG hi hν hK hS).height_map]

variable (hb : b.Transports) (hθ : FixesPair i ν θ) (s : Regular θ)
local notation "C" => twistedCentralizer (adelicPointsIso F θ) (Subtype.val (regularPoint s))
local notation "t₀" => fun I q => Subtype.val (flagLift hG hi hν b hb I hθ s q)
local notation "j₀" => fun I => flagLeviHom hG hi hν b I s hb hθ

/-- Additive shift of the relative coordinates of an incident flag under
left translation by the full twisted centralizer. -/
def flagHeight (I : Index b.perm) (q : incidentFlags b I s) (x : C) : Relative b.perm I :=
  L₀ I (ht (j₀ I q x).val)

local notation "λ₀" => flagHeight hG hi hν D b hK hρ hb hθ s

variable (I : Index b.perm) (q : incidentFlags b I s)

theorem flagHeight_mul (x y : C) : λ₀ I q (x * y) = λ₀ I q x + λ₀ I q y := by
  unfold flagHeight
  rw [map_mul,Subgroup.coe_mul,project_adelicLevi_mul hG hi hν D b hK hρ I (j₀ I q x)]

theorem continuous_flagHeight : Continuous (λ₀ I q) := by
  have hc : Continuous (fun g : A => L₀ I (ht g)) :=
    continuous_pi fun o => continuous_orbitWeight_height hG hi hν D b hK hρ o.val
  exact hc.comp (continuous_subtype_val.comp (continuous_flagLeviHom hG hi hν b I s hb hθ q))

theorem flagHeight_translate (x : C) (g : A) (p : V T) :
    L₀ I (ht (t₀ I q * (x.val * g)) - p) = λ₀ I q x + L₀ I (ht (t₀ I q * g) - p) := by
  have he : t₀ I q * (x.val * g) = (j₀ I q x).val * (t₀ I q * g) := by
    rw [flagLeviHom_val,mul_assoc _ _ (t₀ I q * g),inv_mul_cancel_left,mul_assoc]
  rw [he,map_sub,project_adelicLevi_mul hG hi hν D b hK hρ I (j₀ I q x),map_sub,add_sub_assoc]
  rfl

/-- A rational element of the stabilizer is carried to a rational point
of the standard Levi, by descent along the diagonal embedding. -/
theorem flagLeviHom_rational {x : C} (hx : x.val ∈ Γ) : (j₀ I q x).val ∈ levi i ν (R I) := by
  have hr : (j₀ I q x).val ∈ Γ := by
    rw [flagLeviHom_val]
    exact mul_mem (mul_mem (flagLift hG hi hν b hb I hθ s q).property hx)
      (inv_mem (flagLift hG hi hν b hb I hθ s q).property)
  obtain ⟨a,ha⟩ := hr
  have hm := (j₀ I q x).property
  change rational F G a = _ at ha
  rw [← ha,← (Standard.isRepresentedBy_leviHom i ν (R I)).2] at hm
  have h := (rational_mem_adelicPoints_range_iff (Standard.isClosedSubgroup_leviHom i ν (R I)) a).mp hm
  rw [(Standard.isRepresentedBy_leviHom i ν (R I)).2] at h
  exact (mem_levi_iff i ν (R I) _).mpr ⟨a,h,ha⟩

theorem flagHeight_rational {x : C} (hx : x.val ∈ Γ) : λ₀ I q x = 0 := by
  have h := levi_le_parabolic i ν (R I) (flagLeviHom_rational hG hi hν b hb hθ s I q hx)
  have hd := Idempotence.height_sub_mem_span hG hi hν D hK hρ (roots_subset b.perm I)
    ((ExpansionProof.mem_parabolic_iff _ _).mp h) (1 : A)
  have he := project_eq_zero_of_mem_corootSpan hG hi D hν b.perm I hd
  rw [map_sub,project_adelicLevi_mul hG hi hν D b hK hρ I (j₀ I q x),add_sub_cancel_right] at he
  exact he

/-- Pointwise affine-cone formula, retaining the entire signed sum. -/
theorem flagWeight_centralizer (x : C) (g : A) (p : V T) :
    flagWeight hG hi D b hK hρ p (regularPoint s).val (x.val * g) =
    letI := indices hG hi b.perm
    ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
      ∑' q : incidentFlags b I s,
        (strict b.perm I (λ₀ I q x + L₀ I (ht (t₀ I q * g) - p)) : ℂ) := by
  rw [flagWeight_eq_levi_sum hG hi hν b hb hθ s D hK hρ]
  simp only [tauHat,flagHeight_translate hG hi hν D b hK hρ hb hθ s]

end Langlands.TraceFormula.GeometricKernel.Adelic
