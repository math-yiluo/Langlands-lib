import Langlands.TraceFormula.CyclicFieldGlobalizationStatement
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal
import Langlands.Global.CompletionPadic
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.SplitEllipticAuxiliary

/-! # Auxiliary open conditions for rational norm pairs -/

noncomputable section

universe u

open scoped Topology

namespace Langlands.TraceFormula

open Langlands.Global Langlands.JacquetLanglands Langlands.BaseChange

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable (K L : Type u) [Field K] [Field L] [NumberField K] [Algebra K L]

private local instance (v : FinitePlace K) : Algebra (FiniteCompletion K v)
    (LocalBaseChangeAlgebra K L (.inr v)) := LocalBaseChangeAlgebra.algebra K L (.inr v)

/-- In the actual completed tensor algebra at a split place, every ordinary
matrix is associated to a cyclic norm. -/
theorem isNorm_localGalois_of_cyclicShiftSplit (σ : L ≃ₐ[K] L) (v : FinitePlace K) (m n : ℕ)
    (hSplit : IsCyclicShiftSplit K L (FiniteCompletion K v) σ (m + 1))
    (γ : GeneralLinear n (FiniteCompletion K v)) :
    IsNorm (localGalois K L σ (.inr v)) (m + 1) γ := by
  let A := FiniteCompletion K v
  let B := LocalBaseChangeAlgebra K L (.inr v)
  obtain ⟨cRaw, hc⟩ := hSplit
  let c : B ≃ₐ[A] (Fin (m + 1) → A) := cRaw
  let : IsModuleTopology A B := LocalBaseChangeAlgebra.isModuleTopology K L (.inr v)
  let : ContinuousAdd B := IsModuleTopology.toContinuousAdd A B
  have hc₁ : Continuous c.toRingEquiv := IsModuleTopology.continuous_of_linearMap c.toLinearMap
  have hc₂ : Continuous c.toRingEquiv.symm := IsModuleTopology.continuous_of_linearMap c.symm.toLinearMap
  have hScalar (a : A) : c (algebraMap A B a) = algebraMap A (Fin (m + 1) → A) a := c.commutes a
  have hTwist (a : B) : c (localGalois K L σ (.inr v) a) = splitCyclicShift A (m + 1) (c a) := hc a
  have h := generalLinearRingEquiv_isNorm_iff (RingEquiv.refl A) c.toRingEquiv continuous_id continuous_id
    hc₁ hc₂ hScalar hTwist (l := m + 1) γ
  have hId : generalLinearRingEquiv (RingEquiv.refl A) continuous_id continuous_id γ = γ := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  rw [hId] at h
  exact h.mp (isNorm_splitCyclicShift (l := m) γ)

section Neighborhoods

variable [DecidableEq (FinitePlace K)] (v₀ v₁ v₂ : FinitePlace K)

private def onAuxiliaryPlaces (C : FinitePlace K → Type u) (z₀ : C v₀) (z₁ : C v₁) (z₂ : C v₂)
    (v : ({v₀, v₁, v₂} : Finset (FinitePlace K))) : C v.1 :=
  if hv₀ : v.1 = v₀ then hv₀.symm ▸ z₀ else
    if hv₁ : v.1 = v₁ then hv₁.symm ▸ z₁ else
      have h : v.1 = v₂ := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, hv₀, hv₁, false_or] using v.2
      h.symm ▸ z₂

end Neighborhoods

/-- The distinguished elliptic norm pair extends to open conditions at two
split auxiliary places. The first prescribes a nonempty regular elliptic open
set, and the second imposes regular ellipticity. -/
def RationalAuxiliaryNeighborhoodsStatement : Prop :=
  ∀ (σ : L ≃ₐ[K] L) (m r : ℕ) (v₀ v₁ v₂ : FinitePlace K),
    v₁ ≠ v₀ → v₂ ≠ v₀ → v₂ ≠ v₁ →
    IsCyclicShiftSplit K L (FiniteCompletion K v₁) σ (m + 1) →
    IsCyclicShiftSplit K L (FiniteCompletion K v₂) σ (m + 1) →
    let B (v : FinitePlace K) := GeneralLinear (r + 1) (LocalBaseChangeAlgebra K L (.inr v))
    let A (v : FinitePlace K) := GeneralLinear (r + 1) (FiniteCompletion K v)
    ∀ (δ₀ : B v₀) (γ₀ : A v₀), IsNormAssociated (localGalois K L σ (.inr v₀)) (m + 1) δ₀ γ₀ →
      IsRegularElliptic γ₀ →
    ∀ (V₁ : Set (A v₁)), IsOpen V₁ → V₁.Nonempty → (∀ γ ∈ V₁, IsRegularElliptic γ) →
    ∃ (s : Finset (FinitePlace K)) (hv₀ : v₀ ∈ s) (hv₁ : v₁ ∈ s) (hv₂ : v₂ ∈ s)
      (δs : ∀ w : s, B w.1) (γs : ∀ w : s, A w.1) (U : ∀ w : s, Set (B w.1)) (V : ∀ w : s, Set (A w.1)),
      δs ⟨v₀, hv₀⟩ = δ₀ ∧ γs ⟨v₀, hv₀⟩ = γ₀ ∧
      (∀ w, IsNormAssociated (localGalois K L σ (.inr w.1)) (m + 1) (δs w) (γs w)) ∧
      (∀ w, IsRegularElliptic (γs w)) ∧
      (∀ w, U w ∈ nhds (δs w)) ∧ (∀ w, V w ∈ nhds (γs w)) ∧
      V ⟨v₁, hv₁⟩ = V₁ ∧
      (∀ γ ∈ V ⟨v₀, hv₀⟩, IsRegularElliptic γ) ∧ (∀ γ ∈ V ⟨v₂, hv₂⟩, IsRegularElliptic γ)

theorem rationalAuxiliaryNeighborhoods : RationalAuxiliaryNeighborhoodsStatement K L := by
  classical
  intro σ m r v₀ v₁ v₂ h₁₀ h₂₀ h₂₁ hSplit₁ hSplit₂ B A δ₀ γ₀ hAssoc₀ hEll₀ V₁ hOpen₁ hNonempty₁ hEll₁
  obtain ⟨γ₁, hγ₁⟩ := hNonempty₁
  obtain ⟨δ₁, hAssoc₁⟩ := isNorm_localGalois_of_cyclicShiftSplit K L σ v₁ m (r + 1) hSplit₁ γ₁
  have localElliptic (v : FinitePlace K) : IsOpen {g : A v | IsRegularElliptic g} := by
    let : ValuativeRel (FiniteCompletion K v) := (CompletionPadic.topologicalData v).valuativeRel
    let : IsNonarchimedeanLocalField (FiniteCompletion K v) := (CompletionPadic.topologicalData v).localField
    let : CharZero (FiniteCompletion K v) :=
      charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K v)).injective
    exact isOpen_regularElliptic (FiniteCompletion K v) (r + 1)
  let : ValuativeRel (FiniteCompletion K v₂) := (CompletionPadic.topologicalData v₂).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion K v₂) := (CompletionPadic.topologicalData v₂).localField
  let : CharZero (FiniteCompletion K v₂) :=
    charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K v₂)).injective
  obtain ⟨γ₂, hEll₂, _⟩ := exists_regularElliptic_trace_ne_zero (FiniteCompletion K v₂) r
  obtain ⟨δ₂, hAssoc₂⟩ := isNorm_localGalois_of_cyclicShiftSplit K L σ v₂ m (r + 1) hSplit₂ γ₂
  let s : Finset (FinitePlace K) := {v₀, v₁, v₂}
  have hv₀ : v₀ ∈ s := by simp [s]
  have hv₁ : v₁ ∈ s := by simp [s]
  have hv₂ : v₂ ∈ s := by simp [s]
  let δs := onAuxiliaryPlaces K v₀ v₁ v₂ B δ₀ δ₁ δ₂
  let γs := onAuxiliaryPlaces K v₀ v₁ v₂ A γ₀ γ₁ γ₂
  let V₀ : Set (A v₀) := {g | IsRegularElliptic g}
  let V₂ : Set (A v₂) := {g | IsRegularElliptic g}
  let V := onAuxiliaryPlaces K v₀ v₁ v₂ (fun w => Set (A w)) V₀ V₁ V₂
  have hδ₀ : δs ⟨v₀, hv₀⟩ = δ₀ := by simp [δs, onAuxiliaryPlaces]
  have hδ₁ : δs ⟨v₁, hv₁⟩ = δ₁ := by simp [δs, onAuxiliaryPlaces, h₁₀]
  have hδ₂ : δs ⟨v₂, hv₂⟩ = δ₂ := by simp [δs, onAuxiliaryPlaces, h₂₀, h₂₁]
  have hγ₀' : γs ⟨v₀, hv₀⟩ = γ₀ := by simp [γs, onAuxiliaryPlaces]
  have hγ₁' : γs ⟨v₁, hv₁⟩ = γ₁ := by simp [γs, onAuxiliaryPlaces, h₁₀]
  have hγ₂' : γs ⟨v₂, hv₂⟩ = γ₂ := by simp [γs, onAuxiliaryPlaces, h₂₀, h₂₁]
  have hV₀ : V ⟨v₀, hv₀⟩ = V₀ := by simp [V, onAuxiliaryPlaces]
  have hV₁ : V ⟨v₁, hv₁⟩ = V₁ := by simp [V, onAuxiliaryPlaces, h₁₀]
  have hV₂ : V ⟨v₂, hv₂⟩ = V₂ := by simp [V, onAuxiliaryPlaces, h₂₀, h₂₁]
  have hEach (w : s) :
      IsNormAssociated (localGalois K L σ (.inr w.1)) (m + 1) (δs w) (γs w) ∧
        IsRegularElliptic (γs w) ∧ V w ∈ nhds (γs w) := by
    have hw : w.1 = v₀ ∨ w.1 = v₁ ∨ w.1 = v₂ := by
      simpa only [s, Finset.mem_insert, Finset.mem_singleton] using w.2
    rcases hw with hw | hw | hw
    · rw [show w = ⟨v₀, hv₀⟩ from Subtype.ext hw, hδ₀, hγ₀', hV₀]
      exact ⟨hAssoc₀, hEll₀, (localElliptic v₀).mem_nhds hEll₀⟩
    · rw [show w = ⟨v₁, hv₁⟩ from Subtype.ext hw, hδ₁, hγ₁', hV₁]
      exact ⟨hAssoc₁, hEll₁ γ₁ hγ₁, hOpen₁.mem_nhds hγ₁⟩
    · rw [show w = ⟨v₂, hv₂⟩ from Subtype.ext hw, hδ₂, hγ₂', hV₂]
      exact ⟨hAssoc₂, hEll₂, (localElliptic v₂).mem_nhds hEll₂⟩
  refine ⟨s, hv₀, hv₁, hv₂, δs, γs, (fun _ => Set.univ), V, hδ₀, hγ₀', fun w => (hEach w).1,
    fun w => (hEach w).2.1, fun _ => Filter.univ_mem, fun w => (hEach w).2.2, hV₁,
    fun g hg => ?_, fun g hg => ?_⟩
  · rwa [hV₀] at hg
  · rwa [hV₂] at hg

end Langlands.TraceFormula
