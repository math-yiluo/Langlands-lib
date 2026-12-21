import Langlands.TraceFormula.TwistedDiscrete.SplitCentreTwistStatement
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.AdelicRelativeSpectralTransformPlancherel

/-! # Construction of the normalized central twist by cyclic averaging -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Finset
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

private theorem weighted_geometric {R : Type*} [Ring R] (L : R) (n : ℕ) :
    (∑ j ∈ range n, j • L ^ j) * L + (∑ j ∈ range n, L ^ j) * L =
      (∑ j ∈ range n, j • L ^ j) + n • L ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, add_mul, add_mul, smul_mul_assoc, ← pow_succ,
      add_right_comm, ← add_assoc, ih, succ_nsmul]
    abel

/-- The weighted average `B` inverts `L - 1` up to the average `P` with fixed image. -/
private theorem cyclic_averages {R : Type*} [Ring R] [Algebra ℝ R]
    (L : R) {n : ℕ} (hn : 0 < n) (hL : L ^ n = 1) :
    ∃ B P : R, L * B = B * L ∧ L * P = P ∧ B * L + P = B + 1 := by
  let B := ∑ j ∈ range n, j • L ^ j
  let P := ∑ j ∈ range n, L ^ j
  have hB : Commute L B :=
    Commute.sum_right _ _ _ fun j _ => ((Commute.refl L).pow_right j).smul_right j
  have hP : L * P = P := by
    have h : (L - 1) * P = 0 := (mul_geom_sum L n).trans (by rw [hL, sub_self])
    rwa [sub_mul, one_mul, sub_eq_zero] at h
  have hw : B * L + P = B + n • (1 : R) := by
    have h := weighted_geometric L n
    have hPL : P * L = P := by
      have he : P * (L - 1) = 0 := (geom_sum_mul L n).trans (by rw [hL, sub_self])
      rwa [mul_sub, mul_one, sub_eq_zero] at he
    rw [hL, hPL] at h
    exact h
  refine ⟨(n : ℝ)⁻¹ • B, (n : ℝ)⁻¹ • P, (hB.smul_right _).eq, ?_, ?_⟩
  · rw [mul_smul_comm, hP]
  · rw [smul_mul_assoc, ← smul_add, hw, smul_add, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]

/-- Solve the twisted character equation in logarithmic coordinates. Uniqueness
holds among all characters satisfying the two central identities. -/
private theorem central_character {A V : Type*} [Group A] [TopologicalSpace A]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (e : A ≃ₜ* Multiplicative V)
    (t : A →* A) (ht : Continuous t) (w : A →* Circle) (hw : Continuous w)
    (hper : ∃ n : ℕ, 0 < n ∧ ∀ a, t^[n] a = a)
    (hfix : ∀ a, t a = a → w a = 1) :
    ∃ χ : A →* Circle, Continuous χ ∧ (∀ a, t a = a → χ a = 1) ∧
      (∀ a, χ (t a) = χ a * w a) ∧
      ∀ ψ : A →* Circle, (∀ a, t a = a → ψ a = 1) →
        (∀ a, ψ (t a) = ψ a * w a) → ψ = χ := by
  let k : V → A := fun x => e.symm (Multiplicative.ofAdd x)
  let l : A → V := fun a => (e a).toAdd
  have hk : Continuous k := e.symm.continuous.comp continuous_ofAdd
  have hl : Continuous l := continuous_toAdd.comp e.continuous
  have hkl (a : A) : k (l a) = a := e.symm_apply_apply a
  have hlk (x : V) : l (k x) = x := congrArg Multiplicative.toAdd (e.apply_symm_apply _)
  have kinj : Function.Injective k := Function.LeftInverse.injective hlk
  have kadd (x y : V) : k (x + y) = k x * k y := map_mul e.symm _ _
  have lmul (a b : A) : l (a * b) = l a + l b := congrArg Multiplicative.toAdd (map_mul e a b)
  let T : V →+ V :=
    { toFun := fun x => l (t (k x))
      map_zero' := by simp [k, l]
      map_add' := fun x y => by rw [kadd, map_mul, lmul] }
  let L : V →L[ℝ] V := T.toRealLinearMap (hl.comp (ht.comp hk))
  have htlog (x : V) : k (L x) = t (k x) := hkl _
  have htl (a : A) : l (t a) = L (l a) := by
    apply kinj
    rw [htlog, hkl, hkl]
  obtain ⟨n, hn, hn'⟩ := hper
  have hp (i : ℕ) (x : V) : k ((L ^ i) x) = t^[i] (k x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      exact (htlog _).trans (congrArg t ih)
  have hL : L ^ n = 1 := by
    ext x
    exact kinj ((hp n x).trans (hn' _))
  obtain ⟨B, P, hb, hP, hsum⟩ := cyclic_averages L hn hL
  have hc (x : V) : L (B x) = B (L x) := congrArg (fun f : V →L[ℝ] V => f x) hb
  have hf (x : V) : t (k (P x)) = k (P x) := by
    rw [← htlog]
    exact congrArg k (congrArg (fun f : V →L[ℝ] V => f x) hP)
  have hdecomp (x : V) : k (B (L x)) * k (P x) = k (B x) * k x := by
    rw [← kadd, ← kadd]
    exact congrArg k (congrArg (fun f : V →L[ℝ] V => f x) hsum)
  let χ : A →* Circle :=
    { toFun := fun a => w (k (B (l a)))
      map_one' := by simp [l, k]
      map_mul' := fun a b => by rw [lmul, map_add, kadd, map_mul] }
  refine ⟨χ, hw.comp (hk.comp (B.continuous.comp hl)), ?_, ?_, ?_⟩
  · intro a ha
    apply hfix
    rw [← htlog, hc, ← htl, ha]
  · intro a
    change w (k (B (l (t a)))) = w (k (B (l a))) * w a
    have h := congrArg w (hdecomp (l a))
    rwa [map_mul, map_mul, hfix _ (hf _), mul_one, hkl, ← htl] at h
  · intro ψ hfψ htψ
    apply MonoidHom.ext
    intro a
    have h := congrArg ψ (hdecomp (l a))
    rw [map_mul, map_mul, hfψ _ (hf _), mul_one, hkl, ← hc, htlog, htψ] at h
    exact (mul_left_cancel h).symm

section Adelic

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "A" => canonicalSubgroup F G
local notation "G𝔸" => AdelicGroupPoints F G

/-- Restricting the extension to the split centre recovers the given character. -/
@[simp] theorem splitCentreExtension_apply (χ : A →* Circle) (a : A) :
    splitCentreExtension F G hG χ a.val = χ a := by
  change χ ((positiveCentreLogEquiv F G hG).symm (characterLogHom F G a.val)) = χ a
  rw [← positiveCentreLogEquiv_apply F G hG, ContinuousMulEquiv.symm_apply_apply]

/-- Extension along the logarithmic projection preserves continuity. -/
theorem splitCentreExtension_continuous {χ : A →* Circle} (hχ : Continuous χ) :
    Continuous (splitCentreExtension F G hG χ) :=
  hχ.comp ((positiveCentreLogEquiv F G hG).symm.continuous.comp (characterLogHom F G).continuous)

/-- The extension is trivial on the common kernel of rational character norms. -/
theorem splitCentreExtension_normOne (χ : A →* Circle) (g : G𝔸) (hg : g ∈ normOneSubgroup F G) :
    splitCentreExtension F G hG χ g = 1 := by
  rw [← characterLogHom_ker, MonoidHom.mem_ker] at hg
  change χ ((positiveCentreLogEquiv F G hG).symm ((characterLogHom F G).toMonoidHom g)) = 1
  rw [hg, map_one, map_one]

/-- Every continuous split central character extends to a twist by a real linear
form on the height space. -/
theorem splitCentreExtension_heightTwist {χ : A →* Circle} (hχ : Continuous χ) :
    ∃ p : RealCharacterDual F G →ₗ[ℝ] ℝ, splitCentreExtension F G hG χ = heightTwist F G p := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let ξ := splitCentreExtension F G hG χ
  obtain ⟨ν, hν⟩ := exists_realParameter_of_unitary F G hG (fun g => (ξ g : ℂ))
    (continuous_subtype_val.comp (splitCentreExtension_continuous F G hG hχ))
    (fun a _ b _ => by rw [map_mul, Circle.coe_mul]) (fun a _ => Circle.norm_coe _)
  refine ⟨realParameterPairing F G ν, MonoidHom.ext fun g => ?_⟩
  let z := (positiveCentreLogEquiv F G hG).symm (characterLogHom F G g)
  have hz : characterLog F G z.val = characterLog F G g := by
    have he := (positiveCentreLogEquiv F G hG).apply_symm_apply (characterLogHom F G g)
    rw [positiveCentreLogEquiv_apply] at he
    exact congrArg Multiplicative.toAdd he
  apply Subtype.ext
  change (χ z : ℂ) = (Circle.exp (realParameterPairing F G ν (characterLog F G g)) : ℂ)
  rw [← splitCentreExtension_apply F G hG χ z, hν _ z.property, parameterPower, hz,
    complexParameterPairing_imaginaryParameter_eq_mul_I, Circle.coe_exp]

end Adelic

/-- The normalized adelic twist and the uniqueness of its central restriction. -/
theorem splitCentreTwist : SplitCentreTwistStatement := by
  intro F _ _ G _ _ hG τ ω hτ hc hw hper hfix
  let A := canonicalSubgroup F G
  let t : A →* A := (τ.toMonoidHom.comp A.subtype).codRestrict A (fun a => hτ _ a.property)
  have ht : Continuous t := (hc.comp continuous_subtype_val).subtype_mk _
  have htper : ∃ n : ℕ, 0 < n ∧ ∀ a : A, t^[n] a = a := by
    obtain ⟨n, hn, he⟩ := hper
    have hpow (j : ℕ) (a : A) : (t^[j] a).val = τ^[j] a.val := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact congrArg τ ih
    exact ⟨n, hn, fun a => Subtype.ext ((hpow n a).trans (he _ a.property))⟩
  obtain ⟨χ, hχ, hχfix, hχt, huniq⟩ := central_character (positiveCentreLogEquiv F G hG)
    t ht (ω.comp A.subtype) (hw.comp continuous_subtype_val) htper
      (fun a ha => hfix _ a.property (congrArg Subtype.val ha))
  let ξ := splitCentreExtension F G hG χ
  have hres : ξ.comp A.subtype = χ := MonoidHom.ext (splitCentreExtension_apply F G hG χ)
  refine ⟨ξ, ⟨splitCentreExtension_continuous F G hG hχ, splitCentreExtension_normOne F G hG χ,
    ?_, ?_, ?_, splitCentreExtension_heightTwist F G hG hχ, ?_⟩, ?_⟩
  · intro z hz he
    exact (splitCentreExtension_apply F G hG χ ⟨z, hz⟩).trans
      (hχfix ⟨z, hz⟩ (Subtype.ext he))
  · intro z hz
    let a : A := ⟨z, hz⟩
    exact (splitCentreExtension_apply F G hG χ (t a)).trans ((hχt a).trans
      (congrArg (· * ω z) (splitCentreExtension_apply F G hG χ a).symm))
  · rw [hres]
  · exact fun ψ hψ hψt => (huniq ψ (fun a ha => hψ a (congrArg Subtype.val ha)) hψt).trans hres.symm
  · rintro ψ ⟨_, _, hf, he, hext, _⟩
    have heta : ψ.comp A.subtype = χ := huniq _ (fun a ha => hf _ a.property
      (congrArg Subtype.val ha)) (fun a => he _ a.property)
    exact hext.trans (congrArg (splitCentreExtension F G hG) heta)

end Langlands.TraceFormula.TwistedDiscrete
