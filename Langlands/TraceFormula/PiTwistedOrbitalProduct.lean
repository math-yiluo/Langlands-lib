import Langlands.TraceFormula.TwistedOrbitalProduct
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.TraceFormula.UnitTwistedOrbitalCoset
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Twisted orbital integrals on finite products of groups, without integrability hypotheses

For groups `G i`, `i : Fin m`, with continuous endomorphisms `θ i`, compatible quotient measures
on the factor twisted centralizer quotients give a compatible quotient measure on the twisted
centralizer quotient of `Π i, G i`, for `Measure.pi` and the product centralizer measure, such
that the twisted orbital integral of every product function is the product of the factor
twisted orbital integrals.  See `PiTwistedOrbitalProduct.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe v

namespace Langlands.TraceFormula

section Defs

variable {ι : Type*} {G : ι → Type v} [∀ i, Group (G i)]

/-- The componentwise endomorphism of `Π i, G i`. -/
def piTwist (θ : ∀ i, G i →* G i) : (∀ i, G i) →* ∀ i, G i where
  toFun x i := θ i (x i)
  map_one' := funext fun i => map_one (θ i)
  map_mul' x y := funext fun i => map_mul (θ i) (x i) (y i)

@[simp] theorem piTwist_apply (θ : ∀ i, G i →* G i) (x : ∀ i, G i) (i : ι) :
    piTwist θ x i = θ i (x i) := rfl

theorem mem_twistedCentralizer_piTwist (θ : ∀ i, G i →* G i) (δ x : ∀ i, G i) :
    x ∈ twistedCentralizer (piTwist θ) δ ↔ ∀ i, x i ∈ twistedCentralizer (θ i) (δ i) := by
  simp only [mem_twistedCentralizer]
  constructor
  · intro h i
    exact congrFun h i
  · intro h
    funext i
    exact h i

/-- The component of an element of the product twisted centralizer. -/
def piCentralizerEval (θ : ∀ i, G i →* G i) (δ : ∀ i, G i)
    (c : twistedCentralizer (piTwist θ) δ) (i : ι) : twistedCentralizer (θ i) (δ i) :=
  ⟨(c : ∀ i, G i) i, (mem_twistedCentralizer_piTwist θ δ c).mp c.property i⟩

end Defs

/-- Borel σ-algebra on left coset spaces, used throughout this module. -/
local instance (priority := high) leftQuotientBorel {X : Type*} [Group X] [TopologicalSpace X] (H : Subgroup X) :
    MeasurableSpace (LeftQuotient H) := borel _

local instance leftQuotientBorelSpace {X : Type*} [Group X] [TopologicalSpace X]
    (H : Subgroup X) : BorelSpace (LeftQuotient H) := ⟨rfl⟩

local instance subgroupBorelSpace' {X : Type*} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] (H : Subgroup X) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

local instance subgroupSecondCountable' {X : Type*} [Group X] [TopologicalSpace X]
    [SecondCountableTopology X] (H : Subgroup X) : SecondCountableTopology H :=
  TopologicalSpace.Subtype.secondCountableTopology (H : Set X)

section Main

variable {m : ℕ} {G : Fin m → Type v} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

/-- The conclusion of the finite product formula, for `Π i : Fin m, G i`. -/
def PiOrbitalProductConclusion (θ : ∀ i, G i →* G i) (δ : ∀ i, G i)
    (μ : ∀ i, Measure (G i))
    (mC : ∀ i, Measure (twistedCentralizer (θ i) (δ i)))
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (δ i)))) : Prop :=
  ∃ (M : Measure (twistedCentralizer (piTwist θ) δ))
    (ν' : Measure (LeftQuotient (twistedCentralizer (piTwist θ) δ))),
    IsFiniteMeasureOnCompacts M ∧ M.IsOpenPosMeasure ∧
    ∃ hR : IsMulRightInvariant M,
    letI := hR
    IsCompatible (twistedCentralizer (piTwist θ) δ) (Measure.pi μ) M ν' ∧
    (∀ f : ∀ i, G i → ℂ, twistedOrbitalIntegral (piTwist θ) δ ν' (fun x => ∏ i, f i (x i)) =
      ∏ i, twistedOrbitalIntegral (θ i) (δ i) (ν i) (f i)) ∧
    (∀ B : ∀ i, Set (twistedCentralizer (θ i) (δ i)), (∀ i, MeasurableSet (B i)) →
      M {c | ∀ i, piCentralizerEval θ δ c i ∈ B i} = ∏ i, mC i (B i))

end Main

section Zero

private instance leftQuotient_subsingleton {X : Type*} [Group X] [Subsingleton X]
    (H : Subgroup X) : Subsingleton (LeftQuotient H) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun x y => congrArg _ (Subsingleton.elim x y)⟩

variable {G : Fin 0 → Type v} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]

theorem piOrbitalProductConclusion_zero (θ : ∀ i, G i →* G i) (δ : ∀ i, G i)
    (μ : ∀ i, Measure (G i)) (mC : ∀ i, Measure (twistedCentralizer (θ i) (δ i)))
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (δ i)))) :
    PiOrbitalProductConclusion θ δ μ mC ν := by
  classical
  let C := twistedCentralizer (piTwist θ) δ
  have hsubC : Subsingleton C := inferInstance
  have hsubQ : Subsingleton (LeftQuotient C) := inferInstance
  let c₁ : C := 1
  let q₀ : LeftQuotient C := Quotient.mk _ 1
  have hdisc : DiscreteTopology (LeftQuotient C) := inferInstance
  have hR : IsMulRightInvariant (Measure.dirac c₁) := ⟨fun g => by
    rw [Measure.map_dirac' (measurable_mul_const g)]
    exact congrArg Measure.dirac (Subsingleton.elim _ _)⟩
  refine ⟨Measure.dirac c₁, Measure.dirac q₀, inferInstance, ?_, hR, ?_⟩
  · refine ⟨fun U _ hne => ?_⟩
    obtain ⟨x, hx⟩ := hne
    rw [Subsingleton.elim x c₁] at hx
    rw [Measure.dirac_apply_of_mem hx]
    exact one_ne_zero
  · refine ⟨?_, ?_, ?_⟩
    · refine ⟨Measure.dirac_ne_zero, inferInstance, fun g => ?_, fun f _ _ => ?_, fun f _ _ => ?_⟩
      · refine ⟨(rightTranslate C g).continuous.measurable, ?_⟩
        rw [Measure.map_dirac' (rightTranslate C g).continuous.measurable]
        exact congrArg Measure.dirac (Subsingleton.elim _ _)
      · have hconst : quotientAverage C (Measure.dirac c₁) f =
            fun _ => quotientAverage C (Measure.dirac c₁) f q₀ :=
          funext fun q => congrArg _ (Subsingleton.elim q q₀)
        rw [hconst]
        exact integrable_const _
      · rw [integral_dirac, quotientAverage_mk, integral_dirac, Measure.pi_of_empty μ 1,
          integral_dirac]
        simp [c₁]
    · intro f
      have hf : (fun x : ∀ i, G i => ∏ i, f i (x i)) = fun _ => 1 := by
        funext x
        exact Fin.prod_univ_zero _
      rw [Fin.prod_univ_zero, hf]
      unfold twistedOrbitalIntegral
      have h1 : twistedOrbitFunction (piTwist θ) δ (fun _ : ∀ i, G i => (1 : ℂ)) =
          fun _ => 1 := by
        funext q
        induction q using Quotient.inductionOn with
        | h x => rfl
      rw [h1, integral_const]
      simp
    · intro B _
      have : {c : C | ∀ i, piCentralizerEval θ δ c i ∈ B i} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun i => i.elim0
      rw [this, Fin.prod_univ_zero, Measure.dirac_apply_of_mem (Set.mem_univ _)]

end Zero

section Succ

/-- A finite-on-compacts measure on a closed subset of a locally compact second-countable
space is σ-finite. -/
theorem sigmaFinite_of_isClosed {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] {s : Set X} (hs : IsClosed s) [MeasurableSpace s]
    (μ : Measure s) [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ := by
  have := hs.locallyCompactSpace
  have : SecondCountableTopology s := TopologicalSpace.Subtype.secondCountableTopology s
  infer_instance

variable {m : ℕ} (G : Fin (m + 1) → Type v) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)]

/-- `G 0 × Π i : Fin m, G i.succ ≃ₜ* Π i, G i` by `Fin.cons`. -/
def finSuccPiEquiv : (G 0 × ∀ i : Fin m, G i.succ) ≃ₜ* ∀ i, G i where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv p := by simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_mul' p q := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · have h : (fun p : G 0 × ∀ i : Fin m, G i.succ => (Fin.cons p.1 p.2 : ∀ i, G i) j.succ) =
          fun p => p.2 j := funext fun p => Fin.cons_succ _ _ _
      rw [h]
      exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply _)

variable {G}

@[simp] theorem finSuccPiEquiv_apply_zero (p : G 0 × ∀ i : Fin m, G i.succ) :
    finSuccPiEquiv G p 0 = p.1 := rfl

@[simp] theorem finSuccPiEquiv_apply_succ (p : G 0 × ∀ i : Fin m, G i.succ) (i : Fin m) :
    finSuccPiEquiv G p i.succ = p.2 i := by
  change Fin.cons p.1 p.2 i.succ = p.2 i
  simp

theorem finSuccPiEquiv_piTwist (θ : ∀ i, G i →* G i) (p : G 0 × ∀ i : Fin m, G i.succ) :
    piTwist θ (finSuccPiEquiv G p) =
      finSuccPiEquiv G (θ 0 p.1, piTwist (fun i => θ i.succ) p.2) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)]
  [∀ i, BorelSpace (G i)]

theorem map_finSuccPiEquiv_prod_pi (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] :
    Measure.map (finSuccPiEquiv G) ((μ 0).prod (Measure.pi fun i : Fin m => μ i.succ)) =
      Measure.pi μ := by
  have hD : Measurable (finSuccPiEquiv G : (G 0 × ∀ i : Fin m, G i.succ) → ∀ i, G i) :=
    (finSuccPiEquiv G).continuous.measurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hD (MeasurableSet.univ_pi hs)]
  have hpre : (finSuccPiEquiv G) ⁻¹' Set.pi Set.univ s =
      s 0 ×ˢ Set.pi Set.univ fun i : Fin m => s i.succ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      Fin.forall_fin_succ, finSuccPiEquiv_apply_zero, finSuccPiEquiv_apply_succ]
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ]

end Succ

section Induction

theorem sigmaFinite_of_isClosed_subgroup {X : Type*} [Group X] [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] {H : Subgroup X}
    (hH : IsClosed (H : Set X)) (μ : Measure H) [IsFiniteMeasureOnCompacts μ] :
    SigmaFinite μ := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  infer_instance

theorem continuous_piTwist {ι : Type*} {G : ι → Type v} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (θ : ∀ i, G i →* G i) (hθ : ∀ i, Continuous (θ i)) :
    Continuous (piTwist θ) :=
  continuous_pi fun i => (hθ i).comp (continuous_apply i)

theorem measurable_piCentralizerEval {ι : Type*} [Countable ι] {G : ι → Type v}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, SecondCountableTopology (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (θ : ∀ i, G i →* G i) (δ : ∀ i, G i) (i : ι) :
    Measurable fun c : twistedCentralizer (piTwist θ) δ => piCentralizerEval θ δ c i :=
  (((continuous_apply i).comp continuous_subtype_val).subtype_mk _).measurable

/-- The finite product formula for twisted orbital integrals on `Π i : Fin m, G i`. -/
theorem piOrbitalProductConclusion_holds (m : ℕ) :
    ∀ {G : Fin m → Type v} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (θ : ∀ i, G i →* G i), (∀ i, Continuous (θ i)) → ∀ (δ : ∀ i, G i)
    (μ : ∀ i, Measure (G i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (mC : ∀ i, Measure (twistedCentralizer (θ i) (δ i))) [∀ i, IsMulRightInvariant (mC i)]
    [∀ i, IsFiniteMeasureOnCompacts (mC i)] [∀ i, (mC i).IsOpenPosMeasure]
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) (δ i)))),
    (∀ i, IsCompatible (twistedCentralizer (θ i) (δ i)) (μ i) (mC i) (ν i)) →
    PiOrbitalProductConclusion θ δ μ mC ν := by
  induction m with
  | zero =>
    intro G _ _ _ _ _ _ _ _ θ _ δ μ _ _ mC _ _ _ ν _
    exact piOrbitalProductConclusion_zero θ δ μ mC ν
  | succ m ih =>
    intro G _ _ _ _ _ _ _ _ θ hθ δ μ _ _ mC _ _ _ ν hν
    obtain ⟨M₂, ν₂, hM₂f, hM₂o, hR₂, hc₂, hTO₂, hB₂⟩ :=
      ih (G := fun i : Fin m => G i.succ) (fun i => θ i.succ) (fun i => hθ i.succ)
        (fun i => δ i.succ) (fun i => μ i.succ) (fun i => mC i.succ) (fun i => ν i.succ)
        (fun i => hν i.succ)
    have : IsFiniteMeasureOnCompacts M₂ := hM₂f
    have : M₂.IsOpenPosMeasure := hM₂o
    have : IsMulRightInvariant M₂ := hR₂
    let D := finSuccPiEquiv G
    let θ₁ := θ 0
    let θ₂ := piTwist (fun i : Fin m => θ i.succ)
    have hθD : ∀ p, piTwist θ (D p) = D (θ₁ p.1, θ₂ p.2) := finSuccPiEquiv_piTwist θ
    have hC₁ : IsClosed (twistedCentralizer θ₁ (δ 0) : Set (G 0)) :=
      isClosed_twistedCentralizer θ₁ (hθ 0) (δ 0)
    have hC₂ : IsClosed (twistedCentralizer θ₂ (fun i => δ i.succ) :
        Set (∀ i : Fin m, G i.succ)) :=
      isClosed_twistedCentralizer θ₂ (continuous_piTwist _ fun i => hθ i.succ) _
    let mC₁ : Measure (twistedCentralizer θ₁ (D.symm δ).1) := mC 0
    let M₂' : Measure (twistedCentralizer θ₂ (D.symm δ).2) := M₂
    let ν₁ : Measure (LeftQuotient (twistedCentralizer θ₁ (D.symm δ).1)) := ν 0
    let ν₂' : Measure (LeftQuotient (twistedCentralizer θ₂ (D.symm δ).2)) := ν₂
    have : IsMulRightInvariant mC₁ := inferInstanceAs (IsMulRightInvariant (mC 0))
    have : IsFiniteMeasureOnCompacts mC₁ := inferInstanceAs (IsFiniteMeasureOnCompacts (mC 0))
    have : mC₁.IsOpenPosMeasure := inferInstanceAs ((mC 0).IsOpenPosMeasure)
    have : SigmaFinite mC₁ := sigmaFinite_of_isClosed_subgroup hC₁ mC₁
    have : IsMulRightInvariant M₂' := hR₂
    have : IsFiniteMeasureOnCompacts M₂' := hM₂f
    have : M₂'.IsOpenPosMeasure := hM₂o
    have : SigmaFinite M₂' := sigmaFinite_of_isClosed_subgroup hC₂ M₂'
    obtain ⟨hcomp, hprod⟩ := twistedOrbitalProduct D θ₁ θ₂ (piTwist θ) hθD δ (μ 0)
      (Measure.pi fun i : Fin m => μ i.succ) mC₁ M₂' ν₁ ν₂' hC₁ hC₂ (hν 0) hc₂
    refine ⟨twistedCentralizerProductMeasure D θ₁ θ₂ (piTwist θ) hθD δ mC₁ M₂',
      twistedOrbitProductMeasure D θ₁ θ₂ (piTwist θ) hθD δ ν₁ ν₂',
      inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [← map_finSuccPiEquiv_prod_pi μ]
      exact hcomp
    · intro f
      have hfun : (fun x : ∀ i, G i => ∏ i, f i (x i)) = fun x =>
          f 0 (D.symm x).1 * (fun y : ∀ i : Fin m, G i.succ => ∏ i, f i.succ (y i))
            (D.symm x).2 := by
        funext x
        rw [Fin.prod_univ_succ]
        rfl
      rw [hfun]
      refine (hprod (f 0) (fun y : ∀ i : Fin m, G i.succ => ∏ i, f i.succ (y i))).trans ?_
      rw [Fin.prod_univ_succ]
      congr 1
      exact hTO₂ (fun i => f i.succ)
    · intro B hB
      let S := {c : twistedCentralizer (piTwist θ) δ | ∀ i, piCentralizerEval θ δ c i ∈ B i}
      have hS : MeasurableSet S := by
        have : S = ⋂ i, (fun c => piCentralizerEval θ δ c i) ⁻¹' B i := by
          ext c
          simp [S]
        rw [this]
        exact MeasurableSet.iInter fun i => measurable_piCentralizerEval θ δ i (hB i)
      let eC := twistedCentralizerProductEquiv D θ₁ θ₂ (piTwist θ) hθD δ
      let eP := (prodSubgroupHomeomorph (twistedCentralizer θ₁ (D.symm δ).1)
        (twistedCentralizer θ₂ (D.symm δ).2)).symm
      have hmeasC : Measurable eC := eC.continuous.measurable
      have hmeasP : Measurable eP := eP.continuous.measurable
      change Measure.map eC (Measure.map eP (mC₁.prod M₂')) S = _
      rw [Measure.map_apply hmeasC hS, Measure.map_apply hmeasP (hS.preimage hmeasC)]
      have hpre : eP ⁻¹' (eC ⁻¹' S) = (B 0 : Set (twistedCentralizer θ₁ (D.symm δ).1)) ×ˢ
          {c₂ : twistedCentralizer θ₂ (D.symm δ).2 |
            ∀ i, piCentralizerEval (fun i : Fin m => θ i.succ) (fun i => δ i.succ) c₂ i ∈
              B i.succ} := by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, S]
        rw [Fin.forall_fin_succ]
        rfl
      rw [hpre]
      refine (Measure.prod_prod _ _).trans ?_
      rw [Fin.prod_univ_succ]
      congr 1
      exact hB₂ (fun i => B i.succ) (fun i => hB i.succ)

end Induction

section Tail

variable {m : ℕ} {H : Fin m → Type v} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  {J X : Type v} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
  [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  (D : (∀ i, H i) × J ≃ₜ* X) (θ : ∀ i, H i →* H i) (hθc : ∀ i, Continuous (θ i))
  (θJ : J →* J) (hθJc : Continuous θJ) (Θ : X →* X)
  (hΘ : ∀ p, Θ (D p) = D (piTwist θ p.1, θJ p.2)) (δ : X)

/-- The component in `H i` of an element of the twisted centralizer of `δ` in `X`. -/
def splitCentralizerEval (c : twistedCentralizer Θ δ) (i : Fin m) :
    twistedCentralizer (θ i) ((D.symm δ).1 i) :=
  ⟨(D.symm c).1 i, by
    have hc : (D.symm c : (∀ i, H i) × J) ∈ Subgroup.prod
        (twistedCentralizer (piTwist θ) (D.symm δ).1) (twistedCentralizer θJ (D.symm δ).2) := by
      have h := (twistedCentralizerProductEquiv D (piTwist θ) θJ Θ hΘ δ).symm c
      have hval : (((twistedCentralizerProductEquiv D (piTwist θ) θJ Θ hΘ δ).symm c :
          (Subgroup.prod _ _)) : (∀ i, H i) × J) = D.symm c := rfl
      rw [← hval]
      exact Subtype.property _
    exact (mem_twistedCentralizer_piTwist θ _ _).mp (Subgroup.mem_prod.mp hc).1 i⟩

/-- The component in `J` of an element of the twisted centralizer of `δ` in `X`. -/
def splitCentralizerTail (c : twistedCentralizer Θ δ) : twistedCentralizer θJ (D.symm δ).2 :=
  ⟨(D.symm c).2, by
    have hval : (((twistedCentralizerProductEquiv D (piTwist θ) θJ Θ hΘ δ).symm c :
        (Subgroup.prod _ _)) : (∀ i, H i) × J) = D.symm c := rfl
    have hc := ((twistedCentralizerProductEquiv D (piTwist θ) θJ Θ hΘ δ).symm c).property
    rw [hval] at hc
    exact (Subgroup.mem_prod.mp hc).2⟩

include hθc hθJc in
/-- Orbital integration through `X ≃ (Π i, H i) × J` of a product of factor functions on the
`H i` and of the indicator of a compact open subgroup `U` of `J` satisfying the coset
condition: the result is the product of the factor orbital integrals and of
`μ_J(U) / m_J(C_J ∩ U)`. -/
theorem splitTwistedOrbital_product
    (μ : ∀ i, Measure (H i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    (mC : ∀ i, Measure (twistedCentralizer (θ i) ((D.symm δ).1 i)))
    [∀ i, IsMulRightInvariant (mC i)] [∀ i, IsFiniteMeasureOnCompacts (mC i)]
    [∀ i, (mC i).IsOpenPosMeasure]
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (θ i) ((D.symm δ).1 i))))
    (hν : ∀ i, IsCompatible (twistedCentralizer (θ i) ((D.symm δ).1 i)) (μ i) (mC i) (ν i))
    (μJ : Measure J) [IsHaarMeasure μJ] [μJ.Regular] (U : OpenSubgroup J)
    (hU : IsCompact (U : Set J)) (hθU : ∀ k ∈ U, θJ k ∈ U) (hδU : (D.symm δ).2 ∈ U)
    (mJ : Measure (twistedCentralizer θJ (D.symm δ).2)) [IsHaarMeasure mJ] [mJ.Regular]
    [IsMulRightInvariant mJ]
    (νJ : Measure (LeftQuotient (twistedCentralizer θJ (D.symm δ).2)))
    (hνJ : IsCompatible (twistedCentralizer θJ (D.symm δ).2) μJ mJ νJ)
    (hcoset : IsTwistedCosetCondition θJ (D.symm δ).2 (U : Set J)) :
    ∃ (M : Measure (twistedCentralizer Θ δ))
      (ν' : Measure (LeftQuotient (twistedCentralizer Θ δ))),
      IsFiniteMeasureOnCompacts M ∧ M.IsOpenPosMeasure ∧
      ∃ hR : IsMulRightInvariant M,
      letI := hR
      IsCompatible (twistedCentralizer Θ δ) (Measure.map D ((Measure.pi μ).prod μJ)) M ν' ∧
      (∀ f : ∀ i, H i → ℂ,
        twistedOrbitalIntegral Θ δ ν' (fun x => (∏ i, f i ((D.symm x).1 i)) *
            (U : Set J).indicator (fun _ => (1 : ℂ)) (D.symm x).2) =
          (∏ i, twistedOrbitalIntegral (θ i) ((D.symm δ).1 i) (ν i) (f i)) *
            (((μJ (U : Set J) / mJ (Subtype.val ⁻¹' (U : Set J))).toReal : ℝ) : ℂ)) ∧
      (∀ B : ∀ i, Set (twistedCentralizer (θ i) ((D.symm δ).1 i)),
        (∀ i, MeasurableSet (B i)) → ∀ BJ : Set (twistedCentralizer θJ (D.symm δ).2),
        MeasurableSet BJ →
        M {c | (∀ i, splitCentralizerEval D θ θJ Θ hΘ δ c i ∈ B i) ∧
            splitCentralizerTail D θ θJ Θ hΘ δ c ∈ BJ} = (∏ i, mC i (B i)) * mJ BJ) := by
  obtain ⟨M₁, ν₁, hM₁f, hM₁o, hR₁, hc₁, hTO₁, hB₁⟩ :=
    piOrbitalProductConclusion_holds m θ hθc (D.symm δ).1 μ mC ν hν
  have : IsFiniteMeasureOnCompacts M₁ := hM₁f
  have : M₁.IsOpenPosMeasure := hM₁o
  have : IsMulRightInvariant M₁ := hR₁
  have hC₁ : IsClosed (twistedCentralizer (piTwist θ) (D.symm δ).1 : Set (∀ i, H i)) :=
    isClosed_twistedCentralizer (piTwist θ) (continuous_piTwist θ hθc) _
  have hC₂ : IsClosed (twistedCentralizer θJ (D.symm δ).2 : Set J) :=
    isClosed_twistedCentralizer θJ hθJc _
  have : SigmaFinite M₁ := sigmaFinite_of_isClosed_subgroup hC₁ M₁
  have : SigmaFinite mJ := sigmaFinite_of_isClosed_subgroup hC₂ mJ
  obtain ⟨hcomp, hprod⟩ := twistedOrbitalProduct D (piTwist θ) θJ Θ hΘ δ (Measure.pi μ) μJ
    M₁ mJ ν₁ νJ hC₁ hC₂ hc₁ hνJ
  refine ⟨twistedCentralizerProductMeasure D (piTwist θ) θJ Θ hΘ δ M₁ mJ,
    twistedOrbitProductMeasure D (piTwist θ) θJ Θ hΘ δ ν₁ νJ,
    inferInstance, inferInstance, inferInstance, hcomp, ?_, ?_⟩
  · intro f
    refine (hprod (fun a : ∀ i, H i => ∏ i, f i (a i))
      ((U : Set J).indicator fun _ => (1 : ℂ))).trans ?_
    congr 1
    · exact hTO₁ f
    · exact twistedOrbitalIntegral_unit_of_coset θJ hθJc (D.symm δ).2 U hU hθU hδU μJ mJ νJ
        hνJ hcoset
  · intro B hB BJ hBJ
    let S := {c : twistedCentralizer Θ δ | (∀ i, splitCentralizerEval D θ θJ Θ hΘ δ c i ∈ B i) ∧
      splitCentralizerTail D θ θJ Θ hΘ δ c ∈ BJ}
    let eC := twistedCentralizerProductEquiv D (piTwist θ) θJ Θ hΘ δ
    let eP := (prodSubgroupHomeomorph (twistedCentralizer (piTwist θ) (D.symm δ).1)
      (twistedCentralizer θJ (D.symm δ).2)).symm
    have hmeasC : Measurable eC := eC.continuous.measurable
    have hmeasP : Measurable eP := eP.continuous.measurable
    have hpre : eP ⁻¹' (eC ⁻¹' S) =
        {c₁ : twistedCentralizer (piTwist θ) (D.symm δ).1 |
          ∀ i, piCentralizerEval θ (D.symm δ).1 c₁ i ∈ B i} ×ˢ BJ := by
      ext p
      have h1 : ∀ i, splitCentralizerEval D θ θJ Θ hΘ δ (eC (eP p)) i =
          piCentralizerEval θ (D.symm δ).1 p.1 i := by
        intro i
        apply Subtype.ext
        change (D.symm (D ((p.1 : ∀ i, H i), (p.2 : J)))).1 i = (p.1 : ∀ i, H i) i
        rw [ContinuousMulEquiv.symm_apply_apply]
      have h2 : splitCentralizerTail D θ θJ Θ hΘ δ (eC (eP p)) = p.2 := by
        apply Subtype.ext
        change (D.symm (D ((p.1 : ∀ i, H i), (p.2 : J)))).2 = (p.2 : J)
        rw [ContinuousMulEquiv.symm_apply_apply]
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, S, h1, h2]
    have hS : MeasurableSet S := by
      have hmeas : Measurable (eC.symm : twistedCentralizer Θ δ → _) :=
        eC.symm.continuous.measurable
      have hmeas' : Measurable (eP.symm : _ → _) := eP.symm.continuous.measurable
      have hSeq : S = (eC.symm) ⁻¹' (eP.symm ⁻¹' ({c₁ : twistedCentralizer (piTwist θ)
          (D.symm δ).1 | ∀ i, piCentralizerEval θ (D.symm δ).1 c₁ i ∈ B i} ×ˢ BJ)) := by
        rw [← hpre]
        ext c
        simp only [Set.mem_preimage, ContinuousMulEquiv.apply_symm_apply]
      rw [hSeq]
      refine hmeas (hmeas' (MeasurableSet.prod ?_ hBJ))
      have : {c₁ : twistedCentralizer (piTwist θ) (D.symm δ).1 |
          ∀ i, piCentralizerEval θ (D.symm δ).1 c₁ i ∈ B i} =
          ⋂ i, (fun c => piCentralizerEval θ (D.symm δ).1 c i) ⁻¹' B i := by
        ext c
        simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurable_piCentralizerEval θ _ i (hB i)
    change Measure.map eC (Measure.map eP (M₁.prod mJ)) S = _
    rw [Measure.map_apply hmeasC hS, Measure.map_apply hmeasP (hS.preimage hmeasC), hpre,
      Measure.prod_prod]
    congr 1
    exact hB₁ B hB

end Tail

end Langlands.TraceFormula
