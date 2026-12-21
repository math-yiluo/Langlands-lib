import Langlands.TraceFormula.Ordinary.Products
import Langlands.TraceFormula.Ordinary.NormOneTest
import Langlands.Global.AdelicCharacterLog
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Analysis.Normed.Field.UnitBall

/-! # The case `Z = 1`, the norm-one comparison, and an example with nontrivial centre

* `Z = 1`: for the trivial subgroup, compact support modulo `Z` is compact support
  (`hasCompactSupportModulo_bot_iff`), equivariance is automatic, and the continuous test
  space is `C_c(G, ℂ)` (`continuousTestBotEquiv`). The function `u^V` is the indicator of
  `K^V`, so the adelic extension is `f ⊗ 1_{K^V}` (`adelicExtension_bot_apply`).
* Actual adelic points: for Arthur's height `H_G = characterLogHom F G`, the height subgroup
  for `L = 0` is the norm-one group `G(A)^1 = normOneSubgroup F G`
  (`heightSubgroup_characterLogHom_bot`), and for a homomorphism `Z → G` the adelic points of
  `Z` lie in `G(A)^Z` (`map_mem_heightSubgroup_characterLogHom`).
* Norm-one tests: the restrictions to `G(A)^1` of the ordinary adelic tests
  (`TestCompacts.normOne`) are `Z = 1` continuous test functions on `G(A)^1`
  (`normOneToContinuousTest`).
* Nontrivial centre: `G = ℚ_pˣ = GL₁(ℚ_p)`, whose centre is the whole group, with
  `K = ℤ_pˣ` and the unramified unitary character `ω_s(x) = ‖x‖^{is}`. Then
  `u = awayUnit K G ω_s` is the function `x ↦ ‖x‖^{-is}`, a nonzero element of
  `H(ℚ_pˣ, ω_s)` (`padicHeckeExample`), which spans that space
  (`eq_smul_padicHeckeExample`).
-/

noncomputable section

open scoped ENNReal NNReal Topology Pointwise CompactlySupported CategoryTheory.MonObj
open Function CategoryTheory AlgebraicGeometry

namespace Langlands.TraceFormula.Ordinary

universe u v w

open Hecke (SmoothUnitaryCharacter CentralCharacterTest)
open HarishChandraSchwartz (CompactOpenSubgroup)

section TrivialCentre

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For `Z = 1`, compact support modulo `Z` is compact support. -/
theorem hasCompactSupportModulo_bot_iff {f : G → ℂ} :
    HasCompactSupportModulo (⊥ : Subgroup G) f ↔ HasCompactSupport f := by
  refine ⟨fun ⟨C, hC, hfC⟩ => hC.of_isClosed_subset (isClosed_tsupport f) ?_,
    HasCompactSupport.hasCompactSupportModulo⟩
  intro x hx
  obtain ⟨z, hz, c, hc, rfl⟩ := Set.mem_mul.mp (hfC hx)
  rw [SetLike.mem_coe, Subgroup.mem_bot] at hz
  rwa [hz, one_mul]

omit [TopologicalSpace G] in
/-- For `Z = 1` every function is equivariant. -/
theorem isEquivariant_bot (ζ : (⊥ : Subgroup G) →* Circle) (f : G → ℂ) :
    IsEquivariant ⊥ ζ f := by
  intro z x
  rw [Subsingleton.elim z 1, map_one, Circle.coe_one, inv_one, one_mul, OneMemClass.coe_one,
    one_mul]

/-- For `Z = 1` the continuous test functions are the continuous functions with compact
support. -/
theorem mem_continuousTestSubmodule_bot_iff (ζ : (⊥ : Subgroup G) →* Circle) {f : G → ℂ} :
    f ∈ continuousTestSubmodule ⊥ ζ ↔ Continuous f ∧ HasCompactSupport f := by
  rw [mem_continuousTestSubmodule, hasCompactSupportModulo_bot_iff]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, isEquivariant_bot ζ f, h.2⟩⟩

variable (G) in
/-- For `Z = 1` the continuous test space is `C_c(G, ℂ)`. -/
def continuousTestBotEquiv :
    continuousTestSubmodule (⊥ : Subgroup G) 1 ≃ₗ[ℂ] C_c(G, ℂ) where
  toFun f := ⟨⟨f.1, f.2.1⟩, hasCompactSupportModulo_bot_iff.mp f.2.2.2⟩
  invFun g := ⟨g, (mem_continuousTestSubmodule_bot_iff 1).mpr ⟨g.continuous, g.hasCompactSupport⟩⟩
  map_add' _ _ := by
    ext
    rfl
  map_smul' _ _ := by
    ext
    rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem continuousTestBotEquiv_apply (f : continuousTestSubmodule (⊥ : Subgroup G) 1)
    (x : G) : continuousTestBotEquiv G f x = f.1 x :=
  rfl

@[simp] theorem continuousTestBotEquiv_symm_apply (g : C_c(G, ℂ)) (x : G) :
    ((continuousTestBotEquiv G).symm g).1 x = g x :=
  rfl

end TrivialCentre

section TrivialCentreExtension

variable {GV : Type u} [Group GV] {GW : Type v} [Group GW] {a : Type w} [AddCommGroup a]

/-- For `Z = 1`, `u^V` is the indicator of `K^V` and the adelic extension is
`ḟ(y, k) = f(y) 1_{K^V}(k)` (Arthur's `f ↦ f u^V` into `H(G(A)^1)`). -/
theorem adelicExtension_bot_apply (HV : GV →* Multiplicative a) (HW : GW →* Multiplicative a)
    (L : AddSubgroup a) (K : Subgroup GW) (ζ : (⊥ : Subgroup GW) →* Circle)
    (f : heightSubgroup HV L → ℂ) (x : heightSubgroup (HV.coprod HW) L) :
    adelicExtension HV HW L K ⊥ ζ f x =
      extendByZero (heightSubgroup HV L) f (x : GV × GW).1 *
        (K : Set GW).indicator 1 (x : GV × GW).2 := by
  rw [adelicExtension_apply', awayUnit_bot]

end TrivialCentreExtension

section Adelic

open Langlands.Global Langlands.Global.AdelicGroupPoints

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- For Arthur's height `H_G = characterLogHom F G` (`H_G(x)(χ) = log |χ(x)|`), the height
subgroup for `L = 0` is the norm-one group `G(A)^1`. -/
theorem heightSubgroup_characterLogHom_bot :
    heightSubgroup (characterLogHom F G).toMonoidHom ⊥ = normOneSubgroup F G := by
  rw [heightSubgroup_bot, characterLogHom_ker]

/-- For a homomorphism `i : Z → G`, the adelic points of `Z` lie in `G(A)^Z`, the height
subgroup for the image `L` of `a_Z → a_G` (Arthur: `G(A)^Z ⊇ Z(A)`). -/
theorem map_mem_heightSubgroup_characterLogHom {Z : GroupScheme (Spec (CommRingCat.of F))}
    (i : Z ⟶ G) (z : AdelicGroupPoints F Z) :
    map F Z G i z ∈ heightSubgroup (characterLogHom F G).toMonoidHom
      (LinearMap.range (realCharacterDualMap F Z G i)).toAddSubgroup := by
  rw [mem_heightSubgroup]
  exact ⟨characterLog F Z z, (characterLog_map F Z G i z).symm⟩

end Adelic

section NormOne

open Langlands.Global Langlands.Global.AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]

/-- The norm-one tests, restrictions to `G(A)^1` of ordinary adelic tests, are `Z = 1`
continuous test functions on `G(A)^1`. -/
def normOneToContinuousTest (D : TestCompacts F G) :
    D.normOne →ₗ[ℂ] continuousTestSubmodule (⊥ : Subgroup (normOneSubgroup F G)) 1 :=
  (continuousTestBotEquiv (normOneSubgroup F G)).symm.toLinearMap ∘ₗ D.normOne.subtype

@[simp] theorem normOneToContinuousTest_apply (D : TestCompacts F G) (g : D.normOne)
    (x : normOneSubgroup F G) :
    (normOneToContinuousTest D g).1 x = g.1 x :=
  rfl

theorem normOneToContinuousTest_injective (D : TestCompacts F G) :
    Injective (normOneToContinuousTest D) := by
  intro g₁ g₂ h
  apply Subtype.ext
  ext x
  exact congrArg (fun f : continuousTestSubmodule (⊥ : Subgroup (normOneSubgroup F G)) 1 =>
    f.1 x) h

/-- The restriction of an ordinary adelic test to `G(A)^1`, read as a `Z = 1` continuous test
function. -/
theorem normOneToContinuousTest_toNormOne (D : TestCompacts F G) (f : D.ordinary.space)
    (x : normOneSubgroup F G) :
    (normOneToContinuousTest D (D.toNormOne f)).1 x = f.val x.val :=
  rfl

end NormOne

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_pˣ` inside `ℚ_pˣ`: the units `u` with `‖u‖ ≤ 1` and `‖u⁻¹‖ ≤ 1`. -/
def padicUnitBall : Subgroup ℚ_[p]ˣ :=
  (Submonoid.unitClosedBall ℚ_[p]).units

variable {p}

theorem norm_eq_one_of_mem_padicUnitBall {u : ℚ_[p]ˣ} (hu : u ∈ padicUnitBall p) :
    ‖(u : ℚ_[p])‖ = 1 := by
  have h₁ : ‖(u : ℚ_[p])‖ ≤ 1 := (Submonoid.mem_unitClosedBall _).mp hu.1
  have h₂ : ‖((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1 := (Submonoid.mem_unitClosedBall _).mp hu.2
  rw [Units.val_inv_eq_inv_val, norm_inv] at h₂
  have hpos : 0 < ‖(u : ℚ_[p])‖ := norm_pos_iff.mpr u.ne_zero
  have := (inv_le_one₀ hpos).mp h₂
  linarith

theorem mem_padicUnitBall_of_norm_eq_one {u : ℚ_[p]ˣ} (hu : ‖(u : ℚ_[p])‖ = 1) :
    u ∈ padicUnitBall p := by
  refine ⟨(Submonoid.mem_unitClosedBall _).mpr hu.le, (Submonoid.mem_unitClosedBall _).mpr ?_⟩
  show ‖((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ ≤ 1
  rw [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one]

theorem mem_padicUnitBall_iff {u : ℚ_[p]ˣ} : u ∈ padicUnitBall p ↔ ‖(u : ℚ_[p])‖ = 1 :=
  ⟨norm_eq_one_of_mem_padicUnitBall, mem_padicUnitBall_of_norm_eq_one⟩

variable (p)

theorem isOpen_padicUnitBall : IsOpen (padicUnitBall p : Set ℚ_[p]ˣ) := by
  refine Subgroup.isOpen_of_mem_nhds (g := 1) _ ?_
  have hU : IsOpen {u : ℚ_[p]ˣ | ‖(u : ℚ_[p]) - 1‖ < 1} :=
    isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const))
      continuous_const
  refine Filter.mem_of_superset (hU.mem_nhds (by simp)) fun u hu => ?_
  refine mem_padicUnitBall_of_norm_eq_one ?_
  have h : ‖(u : ℚ_[p]) - 1‖ < ‖(1 : ℚ_[p])‖ := by
    rw [norm_one]
    exact hu
  rw [Padic.norm_eq_of_norm_sub_lt_right h, norm_one]

theorem isCompact_padicUnitBall : IsCompact (padicUnitBall p : Set ℚ_[p]ˣ) :=
  Submonoid.units_isCompact (S := Submonoid.unitClosedBall ℚ_[p]) (isCompact_closedBall 0 1)

/-- `ℤ_pˣ` as a compact open subgroup of `ℚ_pˣ`. -/
def padicUnitBallCompactOpen : CompactOpenSubgroup ℚ_[p]ˣ :=
  ⟨⟨padicUnitBall p, isOpen_padicUnitBall p⟩, isCompact_padicUnitBall p⟩

/-- The centre of `ℚ_pˣ` is nontrivial: it is the whole group, which contains `-1 ≠ 1`. -/
theorem center_padicUnits_ne_bot : Subgroup.center ℚ_[p]ˣ ≠ ⊥ := by
  intro h
  have hmem : (-1 : ℚ_[p]ˣ) ∈ Subgroup.center ℚ_[p]ˣ :=
    Subgroup.mem_center_iff.mpr fun g => mul_comm g _
  rw [h, Subgroup.mem_bot, Units.ext_iff] at hmem
  norm_num at hmem

/-- The unramified unitary character `ω_s(x) = ‖x‖^{is} = exp(i s log ‖x‖)` of `ℚ_pˣ`. -/
def padicUnramifiedCharacter (s : ℝ) : ℚ_[p]ˣ →* Circle where
  toFun u := Circle.exp (s * Real.log ‖(u : ℚ_[p])‖)
  map_one' := by simp
  map_mul' u v := by
    rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr u.ne_zero)
      (norm_ne_zero_iff.mpr v.ne_zero), mul_add, Circle.exp_add]

@[simp] theorem padicUnramifiedCharacter_apply (s : ℝ) (u : ℚ_[p]ˣ) :
    padicUnramifiedCharacter p s u = Circle.exp (s * Real.log ‖(u : ℚ_[p])‖) :=
  rfl

/-- `ω_s` restricted to the centre `Z = ℚ_pˣ` (the subgroup `⊤`). -/
def padicCentralCharacter (s : ℝ) : (⊤ : Subgroup ℚ_[p]ˣ) →* Circle :=
  (padicUnramifiedCharacter p s).comp (⊤ : Subgroup ℚ_[p]ˣ).subtype

theorem padicCentralCharacter_trivial (s : ℝ) :
    ∀ z : (⊤ : Subgroup ℚ_[p]ˣ), (z : ℚ_[p]ˣ) ∈ padicUnitBall p →
      padicCentralCharacter p s z = 1 := by
  intro z hz
  change Circle.exp (s * Real.log ‖((z : ℚ_[p]ˣ) : ℚ_[p])‖) = 1
  rw [norm_eq_one_of_mem_padicUnitBall hz, Real.log_one, mul_zero, Circle.exp_zero]

/-- `ω_s` as a locally constant unitary character of the centre: it is trivial on the open
subgroup `ℤ_pˣ`. -/
def padicSmoothCharacter (s : ℝ) : SmoothUnitaryCharacter (⊤ : Subgroup ℚ_[p]ˣ) :=
  smoothCharacterOfTrivialOn (isOpen_padicUnitBall p) (padicCentralCharacter_trivial p s)

theorem top_le_center_padicUnits : (⊤ : Subgroup ℚ_[p]ˣ) ≤ Subgroup.center ℚ_[p]ˣ :=
  fun x _ => Subgroup.mem_center_iff.mpr fun g => mul_comm g x

/-- On `ℚ_pˣ` with `Z = ℚ_pˣ` and `K = ℤ_pˣ`, the function `u = awayUnit K Z ω_s` is
`x ↦ ω_s(x)⁻¹ = ‖x‖^{-is}`. -/
theorem padic_awayUnit_apply (s : ℝ) (x : ℚ_[p]ˣ) :
    awayUnit (padicUnitBall p) ⊤ (padicCentralCharacter p s) x =
      (padicUnramifiedCharacter p s x : ℂ)⁻¹ := by
  have h := awayUnit_mul (padicCentralCharacter_trivial p s) (padicUnitBall p).one_mem
    ⟨x, Subgroup.mem_top x⟩
  rw [one_mul] at h
  exact h

/-- The example with nontrivial centre: `x ↦ ‖x‖^{-is}` as an element of Arthur's Hecke space
`H(ℚ_pˣ, ω_s)`, the locally constant `ω_s⁻¹`-equivariant functions with compact support
modulo the centre. -/
def padicHeckeExample (s : ℝ) :
    CentralCharacterTest (⊤ : Subgroup ℚ_[p]ˣ) (padicSmoothCharacter p s) :=
  ⟨awayUnit (padicUnitBall p) ⊤ (padicCentralCharacter p s),
    awayUnit_mem_centralCharacterTest (padicUnitBallCompactOpen p) (padicSmoothCharacter p s)
      (top_le_center_padicUnits p) (padicCentralCharacter_trivial p s)⟩

theorem padicHeckeExample_apply (s : ℝ) (x : ℚ_[p]ˣ) :
    padicHeckeExample p s x = (padicUnramifiedCharacter p s x : ℂ)⁻¹ :=
  padic_awayUnit_apply p s x

theorem padicHeckeExample_ne_zero (s : ℝ) : padicHeckeExample p s ≠ 0 := by
  intro h
  have h1 := padicHeckeExample_apply p s 1
  rw [h, map_one, Circle.coe_one, inv_one] at h1
  exact zero_ne_one h1

/-- For `Z = ℚ_pˣ` the Hecke space `H(ℚ_pˣ, ω_s)` is the line spanned by `padicHeckeExample`:
every test `f` equals `f(1)` times `x ↦ ω_s(x)⁻¹`. -/
theorem eq_smul_padicHeckeExample (s : ℝ)
    (f : CentralCharacterTest (⊤ : Subgroup ℚ_[p]ˣ) (padicSmoothCharacter p s)) :
    f = f 1 • padicHeckeExample p s := by
  ext x
  have h := f.equivariant ⟨x, Subgroup.mem_top x⟩ 1
  rw [mul_one] at h
  rw [h]
  change _ = f 1 * padicHeckeExample p s x
  rw [padicHeckeExample_apply]
  exact mul_comm _ _

end Padic

end Langlands.TraceFormula.Ordinary
