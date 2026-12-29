import Langlands.TraceFormula.Local.ConstantTerm.Archimedean
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Representation.NormalizedIntertwining.Archimedean.RectangularHaarScaling
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex

/-! # Haar change of variables for filtered real and complex groups

Adapted from `Endoscopy.Weighted.UnipotentBijectionProof`,
`Endoscopy.SimultaneousTransfer.FilteredJacobian`. The field norm computation uses
`abs_realAlgebraNorm` from
`Representation.NormalizedIntertwining.Archimedean.RectangularHaarScaling`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
namespace Langlands.TraceFormula.Local.ConstantTerm.ArchFiltered
open Langlands.Endoscopy.Transfer.Archimedean
open Langlands.Endoscopy.SimultaneousTransfer.ParabolicChart

universe u v z
variable {F : Type u} [RCLike F]

open private Langlands.NormalizedIntertwining.Archimedean.abs_realAlgebraNorm from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RectangularHaarScaling

private theorem exists_map_eq_smul {V V' : Type*}
    [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    [NormedAddCommGroup V'] [NormedSpace F V'] [FiniteDimensional F V']
    [MeasurableSpace V] [BorelSpace V] [MeasurableSpace V'] [BorelSpace V']
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure V') [ν.IsAddHaarMeasure] (e : V ≃ₗ[F] V') :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map e = c • ν := by
  have : ProperSpace V' := FiniteDimensional.proper_rclike F V'
  let E : V ≃ₜ+ V' := { e.toAddEquiv with
    continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
  have hE : (μ.map E).IsAddHaarMeasure := E.isAddHaarMeasure_map μ
  have hme : μ.map e = μ.map E := rfl
  refine ⟨addHaarScalarFactor (μ.map E) ν, addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  rw [hme]
  exact isAddLeftInvariant_eq_smul (μ.map E) ν

variable (F) in
/-- A measurable unipotent triangular map preserves every additive Haar measure. The proof is by
induction on the length `r` of the filtration. In coordinates `V = C × W 1` for a complement `C`
of `W 1`, the map is `(c, w) ↦ (c₀ + c, g c w)` with each `g c` unipotent triangular on `W 1`. -/
private theorem measurePreserving_of_triangular (r : ℕ) :
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
      [MeasurableSpace V] [BorelSpace V]
      (μ : Measure V) [μ.IsAddHaarMeasure] (W : ℕ → Submodule F V),
      W 0 = ⊤ → W r = ⊥ → Antitone W →
      ∀ (Ψ : V → V), Measurable Ψ →
      (∀ i y, ∀ w ∈ W i, Ψ (y + w) - Ψ y - w ∈ W (i + 1)) →
      MeasurePreserving Ψ μ μ := by
  induction r with
  | zero =>
    intro V _ _ _ _ _ μ _ W h0 hr _ Ψ hΨm _
    have hV : ∀ v : V, v = 0 := fun v => by
      have hv : v ∈ W 0 := by rw [h0]; exact Submodule.mem_top
      rwa [hr, Submodule.mem_bot] at hv
    have hΨ : Ψ = id := funext fun v => (hV _).trans (hV v).symm
    rw [hΨ]
    exact MeasurePreserving.id μ
  | succ r ih =>
    intro V _ _ _ _ _ μ _ W h0 hr hanti Ψ hΨm hΨ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (W 1)
    have hCW : IsCompl C (W 1) := hC.symm
    let μC : Measure C := Measure.addHaar
    let μW : Measure (W 1) := Measure.addHaar
    let ν : Measure (C × W 1) := μC.prod μW
    let e : (C × W 1) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl C (W 1) hCW
    obtain ⟨c, hc, hce⟩ := exists_map_eq_smul ν μ e
    let pC : V →ₗ[F] C := C.projectionOnto (W 1) hCW
    let pW : V →ₗ[F] W 1 := (W 1).projectionOnto C hCW.symm
    have hpW : Continuous pW := pW.continuous_of_finiteDimensional
    let c₀ : C := pC (Ψ 0)
    let g : C → W 1 → W 1 := fun x w => pW (Ψ ((x : V) + (w : V)))
    have hgm : Measurable (Function.uncurry g) :=
      hpW.measurable.comp (hΨm.comp ((continuous_subtype_val.comp continuous_fst).add
        (continuous_subtype_val.comp continuous_snd)).measurable)
    -- the fibre maps are unipotent triangular for the shifted filtration of `W 1`
    let W' : ℕ → Submodule F (W 1) := fun i => (W (i + 1)).comap (W 1).subtype
    have hW'0 : W' 0 = ⊤ := Submodule.comap_subtype_self (W 1)
    have hW'r : W' r = ⊥ := by
      show (W (r + 1)).comap (W 1).subtype = ⊥
      rw [hr, Submodule.comap_bot, Submodule.ker_subtype]
    have hW'anti : Antitone W' := fun i j hij =>
      Submodule.comap_mono (hanti (Nat.succ_le_succ hij))
    have hg : ∀ x : C, MeasurePreserving (g x) μW μW := by
      intro x
      refine ih μW W' hW'0 hW'r hW'anti (g x) ?_ ?_
      · exact hpW.measurable.comp
          (hΨm.comp (continuous_const.add continuous_subtype_val).measurable)
      · intro i y w hw
        have hw' : (w : V) ∈ W (i + 1) := hw
        set D := Ψ ((x : V) + (y : V) + (w : V)) - Ψ ((x : V) + (y : V)) - (w : V) with hDdef
        have hD : D ∈ W (i + 1 + 1) := hΨ (i + 1) ((x : V) + (y : V)) (w : V) hw'
        have hD1 : D ∈ W 1 := hanti (by omega : 1 ≤ i + 1 + 1) hD
        have hpD : pW D = ⟨D, hD1⟩ := Submodule.projectionOnto_apply_left hCW.symm ⟨D, hD1⟩
        have key : g x (y + w) - g x y - w = pW D := by
          simp only [g, hDdef, map_sub, Submodule.coe_add, add_assoc]
          rw [show pW (w : V) = w from Submodule.projectionOnto_apply_left hCW.symm w]
        show ((g x (y + w) - g x y - w : W 1) : V) ∈ W (i + 1 + 1)
        rw [key, hpD]
        exact hD
    -- the map in the coordinates `C × W 1`
    have hcoord : ∀ p : C × W 1, e.symm (Ψ (e p)) = (c₀ + p.1, g p.1 p.2) := by
      intro p
      have hep : e p = (p.1 : V) + (p.2 : V) := Submodule.coe_prodEquivOfIsCompl' C (W 1) hCW p
      rw [Submodule.prodEquivOfIsCompl_symm_apply]
      refine Prod.ext ?_ ?_
      · have h1 := hΨ 0 0 (e p) (by rw [h0]; exact Submodule.mem_top)
        simp only [zero_add] at h1
        have h2 : pC (Ψ (e p) - Ψ 0 - e p) = 0 :=
          (Submodule.projectionOnto_apply_eq_zero_iff hCW).mpr h1
        have h3 : pC (e p) = p.1 := by
          rw [hep, map_add, Submodule.projectionOnto_apply_left,
            Submodule.projectionOnto_apply_right, add_zero]
        rw [map_sub, map_sub, h3, sub_sub, sub_eq_zero] at h2
        exact h2
      · show pW (Ψ (e p)) = g p.1 p.2
        rw [hep]
    have hΨ' : MeasurePreserving (fun p : C × W 1 => (c₀ + p.1, g p.1 p.2)) ν ν :=
      (measurePreserving_add_left μC c₀).skew_product hgm
        (Filter.Eventually.of_forall fun x => (hg x).map_eq)
    have he : Measurable e := (e.toLinearMap.continuous_of_finiteDimensional).measurable
    have hΨe : Ψ ∘ e = e ∘ (fun p : C × W 1 => (c₀ + p.1, g p.1 p.2)) := by
      funext p
      simp only [Function.comp_apply]
      rw [← hcoord p, LinearEquiv.apply_symm_apply]
    refine ⟨hΨm, ?_⟩
    have hmain : c • μ.map Ψ = c • μ := by
      rw [← Measure.map_smul c hΨm.aemeasurable, ← hce, Measure.map_map hΨm he, hΨe,
        ← Measure.map_map he hΨ'.measurable, hΨ'.map_eq]
    have hc0 : c ≠ 0 := hc.ne'
    calc μ.map Ψ = c⁻¹ • c • μ.map Ψ := (inv_smul_smul₀ hc0 _).symm
      _ = c⁻¹ • c • μ := by rw [hmain]
      _ = μ := inv_smul_smul₀ hc0 _

private theorem triangular {V : Type v} [NormedAddCommGroup V] [NormedSpace F V]
    [FiniteDimensional F V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (W : ℕ → Submodule F V) (r : ℕ)
    (h0 : W 0 = ⊤) (hr : W r = ⊥) (hanti : Antitone W)
    (A : V →ₗ[F] V) (hA : ∀ i, ∀ w ∈ W i, A w ∈ W i) (hAinj : Function.Injective A)
    (Φ : V → V) (hΦm : Measurable Φ)
    (hΦ : ∀ i y, ∀ w ∈ W i, Φ (y + w) - Φ y - A w ∈ W (i + 1)) :
    μ.map Φ = ENNReal.ofReal (absF A.det)⁻¹ • μ := by
  let T : V ≃ₗ[F] V := LinearEquiv.ofInjectiveEndo A hAinj
  have hTA : ∀ v, T v = A v := fun v => rfl
  -- `T⁻¹` preserves every `W i`
  have hTinv : ∀ i, ∀ v ∈ W i, T.symm v ∈ W i := by
    intro i v hv
    have hinj : Function.Injective (A.restrict (hA i)) := by
      intro x y hxy
      apply Subtype.ext
      apply hAinj
      have := congrArg Subtype.val hxy
      simpa [LinearMap.restrict_apply] using this
    obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
    have hu' : A u = v := congrArg Subtype.val hu
    have hTu : T.symm v = u := by rw [← hu', ← hTA, T.symm_apply_apply]
    rw [hTu]
    exact u.2
  let Ψ : V → V := fun y => T.symm (Φ y)
  have hΨ : ∀ i y, ∀ w ∈ W i, Ψ (y + w) - Ψ y - w ∈ W (i + 1) := by
    intro i y w hw
    have h := hTinv (i + 1) _ (hΦ i y w hw)
    have e : T.symm (Φ (y + w) - Φ y - A w) = Ψ (y + w) - Ψ y - w := by
      simp only [Ψ, map_sub]
      rw [← hTA, T.symm_apply_apply]
    rwa [e] at h
  have hTc : Continuous T := T.toLinearMap.continuous_of_finiteDimensional
  have hTsc : Continuous T.symm := T.symm.toLinearMap.continuous_of_finiteDimensional
  have hΨm : Measurable Ψ := hTsc.measurable.comp hΦm
  have hΦeq : Φ = T ∘ Ψ := funext fun y => (T.apply_symm_apply (Φ y)).symm
  have hmp := measurePreserving_of_triangular F r μ W h0 hr hanti Ψ hΨm hΨ
  let : NormedSpace ℝ V := .restrictScalars ℝ F V
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ F V
  have hd : (A.restrictScalars ℝ).det ≠ 0 := by
    rw [LinearMap.det_restrictScalars, Ne, Algebra.norm_eq_zero_iff]
    exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hAinj)
  rw [hΦeq, ← Measure.map_map hTc.measurable hΨm, hmp.map_eq]
  change μ.map (A.restrictScalars ℝ) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ hd, LinearMap.det_restrictScalars,
    abs_inv, Langlands.NormalizedIntertwining.Archimedean.abs_realAlgebraNorm]
  rfl

variable {V : Type v} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    {H : Type z} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    (W : ℕ → Submodule F V) (r : ℕ) (h₀ : W 0 = ⊤) (hr : W r = ⊥) (hW : Antitone W)
    (E : V ≃ₜ H)
    (hmul : ∀ i a b s t, s ∈ W i → t ∈ W i →
      E.symm (E (a + s) * E (b + t)) - E.symm (E a * E b) - (s + t) ∈ W (i + 1))
include h₀ hr hW hmul

/-- Haar scaling for a map triangular in coordinates for which the group product
has ordinary addition as its linear part on each successive quotient. -/
theorem map_of_filtered (A : V →ₗ[F] V) (hA : ∀ i, ∀ w ∈ W i, A w ∈ W i)
    (hi : Function.Injective A) (f : H → H) (hf : Continuous f)
    (htri : ∀ i x, ∀ w ∈ W i,
      E.symm (f (E (x + w))) - E.symm (f (E x)) - A w ∈ W (i + 1)) :
    let a := (absF A.det).toNNReal
    0 < a ∧ ν.map f = (a : ℝ≥0∞)⁻¹ • ν := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  have : ProperSpace V := FiniteDimensional.proper_rclike F V
  have : LocallyCompactSpace H := E.symm.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology H := E.symm.isInducing.secondCountableTopology
  let μ : Measure V := Measure.addHaar
  have hbij := triangular μ W r h₀ hr hW
  have hleft : (μ.map E).IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    obtain ⟨v, rfl⟩ := E.surjective g
    let T := fun x => E.symm (E v * E x)
    have hT : Measurable T :=
      (E.symm.continuous.comp ((continuous_const_mul _).comp E.continuous)).measurable
    have ht := (hbij LinearMap.id (fun _ _ h => h) (fun _ _ h => h) T hT
      (fun i x w hw => by
        simpa only [add_zero, zero_add, LinearMap.id_apply, T] using
          hmul i v x 0 w (W i).zero_mem hw))
    rw [LinearMap.det_id, absF, norm_one, one_pow, inv_one, ENNReal.ofReal_one, one_smul] at ht
    have he : (E v * ·) ∘ E = E ∘ T := funext fun x => (E.apply_symm_apply _).symm
    rw [Measure.map_map (measurable_const_mul _) E.continuous.measurable, he,
      ← Measure.map_map E.continuous.measurable hT, ht]
  have : IsFiniteMeasureOnCompacts (μ.map E) := Measure.IsFiniteMeasureOnCompacts.map μ E
  have : (μ.map E).IsOpenPosMeasure := E.continuous.isOpenPosMeasure_map E.surjective
  have : (μ.map E).IsHaarMeasure := { hleft with }
  have hpos : 0 < absF A.det := by
    have hd : A.det ≠ 0 := fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
    unfold absF
    positivity
  refine ⟨Real.toNNReal_pos.mpr hpos, change_haar (μ.map E) ν hf.measurable ?_⟩
  let T := fun x => E.symm (f (E x))
  have hT : Measurable T := (E.symm.continuous.comp (hf.comp E.continuous)).measurable
  have ht := hbij A hA hi T hT htri
  have he : f ∘ E = E ∘ T := funext fun x => (E.apply_symm_apply _).symm
  rw [Measure.map_map hf.measurable E.continuous.measurable, he,
    ← Measure.map_map E.continuous.measurable hT, ht, Measure.map_smul _ E.continuous.measurable.aemeasurable,
    ENNReal.ofReal_inv_of_pos hpos]
  rfl

/-- An automorphism acting linearly in the coordinates scales Haar by its
inverse absolute determinant. If it fixes no nonzero vector, the twisted
commutator also scales Haar by the determinant rule. -/
theorem map_action_and_commutator (hneg : ∀ x, E (-x) = (E x)⁻¹)
    (φ : H ≃ₜ* H) (A B : V →ₗ[F] V)
    (ha : ∀ x, φ (E x) = E (A x)) (hb : ∀ x, φ.symm (E x) = E (B x))
    (hs : ∀ i, A '' (W i : Set V) = W i) :
    let a := (absF A.det).toNNReal
    let b := (absF (LinearMap.det (LinearMap.id - B))).toNNReal
    ν.map φ = (a : ℝ≥0∞)⁻¹ • ν ∧
      ((∀ x, A x = x → x = 0) → 0 < b ∧
        ν.map (fun x => φ.symm x⁻¹ * x) = (b : ℝ≥0∞)⁻¹ • ν) := by
  have hAB (x : V) : A (B x) = x := by
    apply E.injective
    rw [← ha, ← hb, ContinuousMulEquiv.apply_symm_apply]
  have hA : Function.Injective A := by
    intro x y h
    apply E.injective
    apply φ.injective
    rw [ha, ha, h]
  have hB (i : ℕ) (w : V) (hw : w ∈ W i) : B w ∈ W i := by
    obtain ⟨v, hv, hvw⟩ := (show w ∈ A '' (W i : Set V) by rw [hs]; exact hw)
    rwa [hA ((hAB w).trans hvw.symm)]
  have hmap := map_of_filtered ν W r h₀ hr hW E hmul
  constructor
  · have hA' (i : ℕ) (w : V) (hw : w ∈ W i) : A w ∈ W i := by
      show A w ∈ (W i : Set V)
      rw [← hs]
      exact ⟨w, hw, rfl⟩
    refine (hmap A hA' hA φ φ.continuous ?_).2
    intro i x w hw
    simp [ha]
  · intro hfix
    let D : V →ₗ[F] V := LinearMap.id - B
    have hi : Function.Injective D := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have he : x = B x := sub_eq_zero.mp hx
      exact hfix x ((congrArg A he).trans (hAB x))
    refine hmap D (fun i w hw => (W i).sub_mem hw (hB i w hw)) hi
      (fun x => φ.symm x⁻¹ * x) (by fun_prop) ?_
    intro i x w hw
    have h := hmul i (-B x) x (-B w) w ((W i).neg_mem (hB i w hw)) hw
    have hd : D w = -B w + w := by simp [D, sub_eq_neg_add]
    simp only [← hneg, hb, map_neg, map_add, neg_add, hd]
    exact h

end Langlands.TraceFormula.Local.ConstantTerm.ArchFiltered
