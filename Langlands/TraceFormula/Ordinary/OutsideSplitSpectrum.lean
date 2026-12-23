import Langlands.TraceFormula.Ordinary.OutsideSplitDual
import Langlands.BaseChange.TwistedCharacter.MatrixSemisimplicity
import Langlands.GroupScheme.Torus.SplitPointTopology
import Langlands.Global.Factors.HeckeDivisor
import Langlands.Global.IntegralFiniteAdeles

/-! # The spherical spectrum of the split one-dimensional torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Classical
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Data.SL2EllipticTorus Langlands.Stabilization.Global
open Langlands.Global Langlands.Global.CompletionPadic Langlands.LocalFactor.PadicAbelian
open Langlands.ClassFieldTheory.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual

/-- Frobenius represented by the diagonal class with ratio `t`. -/
def lift (t : ℂˣ) : FrobeniusLift levi := by
  refine ⟨torus t, torus_mem_levi t frobenius, ?_⟩
  have hd : (torus t).val = Matrix.diagonal ![(t : ℂ), 1, (↑t⁻¹ : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [torus_val, torusMatrix, Matrix.diagonal]
  rw [hd]
  exact BaseChange.isSemisimple_toLin'_diagonal _

/-- Conjugation by the dual of a split torus is trivial. -/
def parameter : ℂˣ ≃ FrobeniusClass levi :=
  Equiv.ofBijective (fun t => Quotient.mk _ (lift t)) (by
    constructor
    · intro t s h
      obtain ⟨g, hg⟩ := Quotient.exact h
      obtain ⟨u, hu⟩ : g.val ∈ torusGroup := g.property.1
      change g.val * torus t = torus s * g.val at hg
      rw [← hu, ← map_mul, mul_comm u, map_mul] at hg
      exact torus_injective (mul_right_cancel hg)
    · intro c
      induction c using Quotient.inductionOn with
      | _ x =>
        obtain ⟨t, ht⟩ : x.val ∈ torusGroup := x.property.1.1
        have h : lift t = x := Subtype.ext ht
        exact ⟨t, congrArg (Quotient.mk _) h⟩)

private theorem spherical_of_comm {J : Type} [Group J] (hc : ∀ x y : J, x * y = y * x)
    (H : Subgroup J) (f : J →* ℂ) (hf : ∀ k ∈ H, f k = 1) : IsSphericalCharacter H f := by
  refine ⟨fun g => ⟨{g}, ?_⟩, f, map_one _, ?_, ?_⟩
  · refine ⟨fun x hx => ⟨1, H.one_mem, 1, H.one_mem, by simpa using hx⟩, ?_⟩
    intro k hk l hl
    refine ⟨g, ⟨Finset.mem_singleton_self _, ?_⟩, fun x hx => Finset.mem_singleton.mp hx.1⟩
    rw [hc k, mul_assoc, inv_mul_cancel_left]
    exact H.mul_mem hk hl
  · intro g k hk l hl
    rw [map_mul, map_mul, hf k hk, hf l hl, one_mul, mul_one]
  · intro g s hs y
    obtain ⟨x, ⟨hx, hx'⟩, hu⟩ := hs.2 1 H.one_mem 1 H.one_mem
    have he : s = {x} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, fun z hz => hu z ⟨hz, ?_⟩⟩
      obtain ⟨k, hk, l, hl, rfl⟩ := hs.1 z hz
      rw [one_mul, mul_one, hc k, mul_assoc, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact H.inv_mem (H.mul_mem hk hl)
    obtain ⟨k, hk, l, hl, rfl⟩ := hs.1 x hx
    rw [he, Finset.sum_singleton, map_mul, map_mul, map_mul, hf k hk, hf l hl, one_mul,
      mul_one, mul_comm]

variable (K : Type) [Field K] [NumberField K]

/-- The split torus in the parameter `a ↦ diag(a,a⁻¹)` on the original side. -/
abbrev group := GroupScheme.splitTorus (Spec (CommRingCat.of K)) Unit

variable {K}

abbrev Points (v : FinitePlace K) := PlaceGroupPoints K (group K) (.inr v)

private def oneCoordinate (A : Type) [Mul A] : (Unit → A) ≃* A where
  toFun x := x ()
  invFun a _ := a
  map_mul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

open Langlands.GroupScheme.splitTorus in
/-- Evaluation of the unique split coordinate, with its existing topology. -/
def coordinate (v : FinitePlace K) : Points v ≃ₜ* (FiniteCompletion K v)ˣ where
  toMulEquiv := (affineUnitsEquiv Unit (CommRingCat.of K) (placeCompletion K (.inr v))).trans
    (oneCoordinate _)
  continuous_toFun := (continuous_apply ()).comp
    (continuous_affinePointsEquiv Unit (CommRingCat.of K) (placeCompletion K (.inr v)))
  continuous_invFun := (continuous_affinePointsEquiv_symm Unit (CommRingCat.of K)
    (placeCompletion K (.inr v))).comp (continuous_pi fun _ => continuous_id)

/-- The subgroup of integral units, with volume normalized to one in the Hecke algebra. -/
def level (v : FinitePlace K) : OpenSubgroup (Points v) where
  toSubgroup := (Submonoid.ofClass (v.adicCompletionIntegers K)).units.comap
    (coordinate v).toMulEquiv.toMonoidHom
  isOpen' := (Submonoid.isOpen_units (U := Submonoid.ofClass (v.adicCompletionIntegers K))
    (Valued.isOpen_valuationSubring (FiniteCompletion K v))).preimage (coordinate v).continuous

theorem compact_level (v : FinitePlace K) : IsCompact (level v : Set (Points v)) :=
  (coordinate v).toHomeomorph.isCompact_preimage.mpr
    (Submonoid.units_isCompact (S := Submonoid.ofClass (v.adicCompletionIntegers K))
      (isCompact_adicCompletionIntegers K v))

/-- The spherical character corresponding to `c`, evaluated on a double coset. -/
def eigen (v : FinitePlace K) (c : FrobeniusClass levi) : Points v →* ℂ where
  toFun x := (parameter.symm c : ℂ) ^ (topologicalData v).ord
    (coordinate v x : FiniteCompletion K v)
  map_one' := by
    rw [HeckeDivisor.ord_eq_neg_unitsExponent, map_one, map_one]
    simp
  map_mul' x y := by
    rw [map_mul, Units.val_mul, (topologicalData v).ord_mul (Units.ne_zero _) (Units.ne_zero _),
      zpow_add₀ (Units.ne_zero _)]

theorem eigen_unit (v : FinitePlace K) (c : FrobeniusClass levi) (x : Points v)
    (hx : x ∈ level v) : eigen v c x = 1 := by
  have h := (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
    (K := K) (v := v) (a := coordinate v x)).mp hx
  have h' := (unitsExponent_eq_one_iff v _).mpr h
  simp [eigen, HeckeDivisor.ord_eq_neg_unitsExponent, h']

theorem eigen_uniformizer (v : FinitePlace K) (c : FrobeniusClass levi) :
    eigen v c ((coordinate v).symm (uniformizerUnit (topologicalData v))) =
      (parameter.symm c : ℂ) := by
  change (parameter.symm c : ℂ) ^ (topologicalData v).ord
    (coordinate v ((coordinate v).symm (uniformizerUnit (topologicalData v))) :
      FiniteCompletion K v) = _
  rw [ContinuousMulEquiv.apply_symm_apply, uniformizerUnit_ord, zpow_one]

/-- The unramified Hecke spectrum of the split rank-one torus at all finite places. -/
def spectrum (K : Type) [Field K] [NumberField K] : HeckeSpectrum K (group K) where
  bad := ∅
  K := level
  compact := compact_level
  L _ := splitLevi
  omega _ := 1
  eval v c := eigen v c
  normalized _ _ _ := map_one _
  biinvariant v _ c x k hk l hl := by
    rw [map_mul, map_mul, eigen_unit v c k hk, eigen_unit v c l hl, one_mul, mul_one]
  character v _ c := spherical_of_comm (fun x y => (coordinate v).injective (by
      rw [map_mul, map_mul, mul_comm])) _ (eigen v c) (eigen_unit v c)
  separates v _ := by
    intro c d h
    apply parameter.symm.injective
    apply Units.ext
    rw [← eigen_uniformizer v, ← eigen_uniformizer v]
    exact congrFun h _

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
