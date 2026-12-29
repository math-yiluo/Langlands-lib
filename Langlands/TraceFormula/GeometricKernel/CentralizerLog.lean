import Langlands.TraceFormula.GeometricKernel.CentralizerPower

/-! # The relative logarithm on the regular centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic GeometricKernel
  GeometricKernel.Adelic RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration
  BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {θ : G ≅ G} (s : Regular θ) (m : RegularModel θ s.val)

attribute [local instance] centralizerTorusAffine componentAdelicTopology

local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "T" => identityComponent m.Z
local notation "j" => centralizerTorusHom s m
local notation "ι" => AdelicGroupPoints.map F (T) G (j)
local notation "L" => characterLog F (T)
local notation "P₀" => Classical.choice (IdentityComponent.exists_powerLift m.Z)

/-- Directions of the connected torus invisible to ambient rational characters. -/
def centralizerParameter : Submodule ℝ (RealCharacterDual F (T)) :=
  LinearMap.ker (realCharacterDualMap F (T) G (j))

local notation "V" => centralizerParameter s m

/-- The normalized logarithm, computed after passing to the connected torus. -/
def centralizerLog (a : C) : V :=
  ⟨((P₀).exponent : ℝ)⁻¹ • (L) (centralizerPower s m (P₀) a), by
    apply LinearMap.mem_ker.mpr
    rw [map_smul,← characterLog_map,map_centralizerPower,
      (characterLog_eq_zero_iff F G _).mpr ((normOneSubgroup F G).pow_mem a.val.property _),
      smul_zero]⟩

local notation "ℓ" => centralizerLog s m

theorem continuous_centralizerLog : Continuous (ℓ) := by
  apply Continuous.subtype_mk
  exact (continuous_const (y := ((P₀).exponent : ℝ)⁻¹)).smul ((continuous_characterLog F (T)).comp
    (centralizerPower s m (P₀)).continuous)

theorem centralizerLog_mul (a c : C) : (ℓ) (a * c) = (ℓ) a + (ℓ) c := by
  apply Subtype.ext
  simp only [centralizerLog,Submodule.coe_add,map_mul,characterLog_mul,smul_add]

theorem centralizerLog_rational {a : C} (ha : a ∈ Δ) : (ℓ) a = 0 := by
  obtain ⟨d,hd⟩ := centralizerPower_rational s m (P₀) ha
  apply Subtype.ext
  change ((P₀).exponent : ℝ)⁻¹ • (L) (centralizerPower s m (P₀) a) = 0
  rw [← hd,characterLog_rational,smul_zero]

theorem centralizerLog_pow (a : C) (n : ℕ) : (ℓ) (a ^ n) = (n : ℝ) • (ℓ) a := by
  induction n with
  | zero => rw [pow_zero,centralizerLog_rational s m (one_mem _),Nat.cast_zero,zero_smul]
  | succ n ih => rw [pow_succ,centralizerLog_mul,ih,Nat.cast_succ,add_smul,one_smul]

set_option maxHeartbeats 700000 in
/-- On the image of the connected torus the logarithm has its usual normalization. -/
theorem centralizerLog_of_map (a : C) (z : AdelicGroupPoints F (T)) (hz : (ι) z = a.val.val) :
    ((ℓ) a).val = (L) z := by
  let P := P₀
  have he : (P.exponent : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have hp : centralizerPower s m P a = z ^ P.exponent := by
    apply (centralizerTorus_embedding s m).injective
    rw [map_centralizerPower,map_pow,hz]
  have hpow (n : ℕ) : (L) (z ^ n) = (n : ℝ) • (L) z := by
    induction n with
    | zero => rw [pow_zero,characterLog_one,Nat.cast_zero,zero_smul]
    | succ n ih => rw [pow_succ,characterLog_mul,ih,Nat.cast_succ,add_smul,one_smul]
  change (P.exponent : ℝ)⁻¹ • (L) (centralizerPower s m P a) = _
  rw [hp,hpow,inv_smul_smul₀ he]

/-- Any uniform power lift gives the same logarithm after division by its exponent. -/
theorem centralizerLog_eq (P : IdentityComponent.PowerLift m.Z) (a : C) :
    ((ℓ) a).val = (P.exponent : ℝ)⁻¹ • (L) (centralizerPower s m P a) := by
  have he : (P.exponent : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
  have h := centralizerLog_of_map s m (a ^ P.exponent) _ (map_centralizerPower s m P a)
  rw [centralizerLog_pow,Submodule.coe_smul_of_tower] at h
  rw [← h,inv_smul_smul₀ he]

set_option maxHeartbeats 1000000 in
/-- The relative logarithm cuts out exactly the intrinsic compact part. -/
theorem centralizerLog_eq_zero_iff (a : C) : (ℓ) a = 0 ↔ a ∈ regularCompactPart s := by
  constructor
  · intro ha
    let P := P₀
    have hp := centralizerLog_of_map s m (a ^ P.exponent) _ (map_centralizerPower s m P a)
    rw [centralizerLog_pow,ha,smul_zero] at hp
    let z : normOneSubgroup F (T) := ⟨centralizerPower s m P a,
      (characterLog_eq_zero_iff F (T) _).mp hp.symm⟩
    have he : torusToRegular s (j) (centralizerTorusHom_mem s m) z = a ^ P.exponent :=
      Subtype.ext (Subtype.ext (map_centralizerPower s m P a))
    have hm := centralizerTorus_mem_regularCompactPart s m z
    rw [he] at hm
    intro f hf hmul hr
    have hpow (n : ℕ) : f (a ^ n) = n * f a := by
      induction n with
      | zero => simp [hr 1 (one_mem _)]
      | succ n ih => rw [pow_succ,hmul,ih,Nat.cast_succ,add_mul,one_mul]
    have h := hm f hf hmul hr
    rw [hpow] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast P.pos.ne')
  · intro ha
    apply Subtype.ext
    apply DFunLike.ext
    intro χ
    let u := (dualEval F (T) χ).comp (V).subtype
    have hu : Continuous u := (continuous_dualEval F (T) χ).comp continuous_subtype_val
    exact ha (fun x => u ((ℓ) x)) (hu.comp (continuous_centralizerLog s m))
      (fun x y => by rw [centralizerLog_mul,map_add])
      (fun d hd => by rw [centralizerLog_rational s m hd,map_zero])

end Langlands.TraceFormula.Ordinary.Truncation.Data
