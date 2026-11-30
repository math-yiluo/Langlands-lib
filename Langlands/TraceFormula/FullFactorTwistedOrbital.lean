import Langlands.Analysis.Local.QuotientProductFactor
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding
import Langlands.BaseChange.RegularTransferMeasures

/-!
# Twisted orbital integrals through a full direct factor fixed by the twist

Let `D : A × Y ≃ₜ* X` be an isomorphism of topological groups and `Θ` an endomorphism of `X`
acting by `Θ (D (a, y)) = D (a, θ y)`.  For `δ ∈ Y`, the twisted centralizer of `D (1, δ)`
in `X` is the image of `A × C`, `C` the twisted centralizer of `δ` in `Y`, and the two coset
spaces are identified.  A compatible quotient measure for `Y` transports to one for `X`, the
twisted orbital integrals agree, and the orbital integral of an average over `A` is the
average of the orbital integrals.  See `FullFactorTwistedOrbital.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

namespace Langlands.TraceFormula

section FullFactor

variable {A Y X : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
  (D : A × Y ≃ₜ* X) (Θ : X →* X) (θ : Y →* Y)
  (hΘ : ∀ a y, Θ (D (a, y)) = D (a, θ y)) (δ : Y) (δX : X) (hδ : δX = D (1, δ))

include hΘ hδ in
theorem mem_twistedCentralizer_fullFactor (p : A × Y) :
    D p ∈ twistedCentralizer Θ δX ↔ p ∈ fullFactorSubgroup A (twistedCentralizer θ δ) := by
  rw [mem_twistedCentralizer, hδ, show p = (p.1, p.2) from rfl, hΘ, ← map_inv, ← map_mul,
    ← map_mul, D.injective.eq_iff]
  simp only [Prod.inv_mk, Prod.mk_mul_mk, mul_one, inv_mul_cancel, Prod.mk.injEq, true_and]
  rw [Subgroup.mem_prod]
  simp [mem_twistedCentralizer]

/-- The isomorphism of `A × C` with the twisted centralizer of `δX`. -/
def fullFactorCentralizerEquiv :
    fullFactorSubgroup A (twistedCentralizer θ δ) ≃ₜ* twistedCentralizer Θ δX :=
  subgroupContinuousMulEquiv D _ _ (mem_twistedCentralizer_fullFactor D Θ θ hΘ δ δX hδ)

/-- The full centralizer in direct product coordinates. -/
def fullFactorCentralizerProductEquiv :
    A × twistedCentralizer θ δ ≃ₜ* twistedCentralizer Θ δX :=
  (fullFactorSubgroupEquiv A (twistedCentralizer θ δ)).trans
    (fullFactorCentralizerEquiv D Θ θ hΘ δ δX hδ)

@[simp] theorem fullFactorCentralizerProductEquiv_val (p : A × twistedCentralizer θ δ) :
    (fullFactorCentralizerProductEquiv D Θ θ hΘ δ δX hδ p).val = D (p.1, p.2.val) :=
  rfl

/-- The coset spaces of `A × C` and of the twisted centralizer of `δX`, identified by `D`. -/
def fullFactorQuotientCongr :
    LeftQuotient (fullFactorSubgroup A (twistedCentralizer θ δ)) ≃ₜ
      LeftQuotient (twistedCentralizer Θ δX) :=
  Homeomorph.Quotient.congr D.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change (y * x⁻¹ ∈ fullFactorSubgroup A (twistedCentralizer θ δ)) ↔
      D y * (D x)⁻¹ ∈ twistedCentralizer Θ δX
    rw [← map_inv, ← map_mul]
    exact (mem_twistedCentralizer_fullFactor D Θ θ hΘ δ δX hδ _).symm)

/-- The identification of the coset spaces. -/
def fullFactorOrbitQuotient :
    LeftQuotient (twistedCentralizer θ δ) ≃ₜ LeftQuotient (twistedCentralizer Θ δX) :=
  (fullFactorQuotientEquiv A (twistedCentralizer θ δ)).symm.trans
    (fullFactorQuotientCongr D Θ θ hΘ δ δX hδ)

@[simp] theorem fullFactorOrbitQuotient_mk (y : Y) :
    fullFactorOrbitQuotient D Θ θ hΘ δ δX hδ (Quotient.mk _ y) = Quotient.mk _ (D (1, y)) :=
  rfl

/-- The twisted orbital integral at `δX` in `X` is the orbital integral at `δ` in `Y` of the
restriction along `y ↦ D (1, y)`. -/
theorem twistedOrbitalIntegral_fullFactor
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
    [MeasurableSpace (LeftQuotient (twistedCentralizer Θ δX))]
    [BorelSpace (LeftQuotient (twistedCentralizer Θ δX))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (F : X → ℂ) :
    twistedOrbitalIntegral Θ δX
        (Measure.map (fullFactorOrbitQuotient D Θ θ hΘ δ δX hδ) ν) F =
      twistedOrbitalIntegral θ δ ν (fun y => F (D (1, y))) := by
  unfold twistedOrbitalIntegral
  rw [show Measure.map (fullFactorOrbitQuotient D Θ θ hΘ δ δX hδ) ν =
      Measure.map (fullFactorOrbitQuotient D Θ θ hΘ δ δX hδ).toMeasurableEquiv ν from rfl,
    integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h y =>
    change F ((D (1, y))⁻¹ * δX * Θ (D (1, y))) = F (D (1, y⁻¹ * δ * θ y))
    rw [hδ, hΘ, ← map_inv, ← map_mul, ← map_mul]
    simp

section Measures

variable [SecondCountableTopology A] [SecondCountableTopology Y] [T2Space Y]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace X] [BorelSpace X]

/-- The centralizer measure on the twisted centralizer of `δX`: the image of `αA × μC`. -/
def fullFactorCentralizerMeasure (αA : Measure A) (μC : Measure (twistedCentralizer θ δ)) :
    Measure (twistedCentralizer Θ δX) :=
  Measure.map (fullFactorCentralizerEquiv D Θ θ hΘ δ δX hδ)
    (fullFactorSubgroupMeasure A (twistedCentralizer θ δ) αA μC)

theorem fullFactorCentralizerMeasure_eq_map (αA : Measure A)
    (μC : Measure (twistedCentralizer θ δ)) :
    fullFactorCentralizerMeasure D Θ θ hΘ δ δX hδ αA μC =
      Measure.map (fullFactorCentralizerProductEquiv D Θ θ hΘ δ δX hδ) (αA.prod μC) := by
  rw [fullFactorCentralizerMeasure, fullFactorSubgroupMeasure]
  exact Measure.map_map
    (show Measurable (fullFactorCentralizerEquiv D Θ θ hΘ δ δX hδ : _ → _) from
      (fullFactorCentralizerEquiv D Θ θ hΘ δ δX hδ).continuous.measurable)
    (show Measurable (fullFactorSubgroupEquiv A (twistedCentralizer θ δ) : _ → _) from
      (fullFactorSubgroupEquiv A (twistedCentralizer θ δ)).continuous.measurable)

instance fullFactorCentralizerMeasure_finiteOnCompacts (αA : Measure A)
    (μC : Measure (twistedCentralizer θ δ)) [IsFiniteMeasureOnCompacts αA]
    [IsFiniteMeasureOnCompacts μC] :
    IsFiniteMeasureOnCompacts (fullFactorCentralizerMeasure D Θ θ hΘ δ δX hδ αA μC) := by
  rw [fullFactorCentralizerMeasure_eq_map]
  exact IsFiniteMeasureOnCompacts.map (αA.prod μC)
    (fullFactorCentralizerProductEquiv D Θ θ hΘ δ δX hδ).toHomeomorph

instance fullFactorCentralizerMeasure_openPos (αA : Measure A)
    (μC : Measure (twistedCentralizer θ δ)) [αA.IsOpenPosMeasure] [μC.IsOpenPosMeasure]
    [SFinite μC] :
    (fullFactorCentralizerMeasure D Θ θ hΘ δ δX hδ αA μC).IsOpenPosMeasure := by
  rw [fullFactorCentralizerMeasure_eq_map]
  exact (fullFactorCentralizerProductEquiv D Θ θ hΘ δ δX hδ).continuous.isOpenPosMeasure_map
    (fullFactorCentralizerProductEquiv D Θ θ hΘ δ δX hδ).surjective

instance fullFactorCentralizerMeasure_rightInvariant (αA : Measure A)
    (μC : Measure (twistedCentralizer θ δ)) [IsMulRightInvariant αA] [IsMulRightInvariant μC]
    [SigmaFinite αA] [SigmaFinite μC] :
    IsMulRightInvariant (fullFactorCentralizerMeasure D Θ θ hΘ δ δX hδ αA μC) :=
  isMulRightInvariant_map _ _

variable [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]
  [MeasurableSpace (LeftQuotient (twistedCentralizer Θ δX))]
  [BorelSpace (LeftQuotient (twistedCentralizer Θ δX))]

/-- A compatible quotient measure for `Y` transports to one for `X`, for the ambient measure
`D_* (αA × μY)` and the centralizer measure `fullFactorCentralizerMeasure`. -/
theorem isCompatible_fullFactor (hC : IsClosed (twistedCentralizer θ δ : Set Y))
    (αA : Measure A) [IsMulRightInvariant αA] [SigmaFinite αA] [IsFiniteMeasureOnCompacts αA]
    (μY : Measure Y) [IsFiniteMeasureOnCompacts μY] [SigmaFinite μY]
    (μC : Measure (twistedCentralizer θ δ)) [IsMulRightInvariant μC] [SigmaFinite μC]
    [IsFiniteMeasureOnCompacts μC]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ)))
    (hc : IsCompatible (twistedCentralizer θ δ) μY μC ν) :
    IsCompatible (twistedCentralizer Θ δX) (Measure.map D (αA.prod μY))
      (fullFactorCentralizerMeasure D Θ θ hΘ δ δX hδ αA μC)
      (Measure.map (fullFactorOrbitQuotient D Θ θ hΘ δ δX hδ) ν) := by
  let : MeasurableSpace (LeftQuotient (fullFactorSubgroup A (twistedCentralizer θ δ))) :=
    borel _
  have : BorelSpace (LeftQuotient (fullFactorSubgroup A (twistedCentralizer θ δ))) := ⟨rfl⟩
  have h1 := fullFactorQuotientMeasure_isCompatible A (twistedCentralizer θ δ) αA μC hC μY ν hc
  have h2 := isCompatible_map_equiv D (fullFactorSubgroup A (twistedCentralizer θ δ))
    (twistedCentralizer Θ δX) (fullFactorCentralizerEquiv D Θ θ hΘ δ δX hδ) (fun _ => rfl)
    (fullFactorQuotientCongr D Θ θ hΘ δ δX hδ) (fun _ => rfl) (αA.prod μY)
    (fullFactorSubgroupMeasure A (twistedCentralizer θ δ) αA μC) _ h1
  have hmap : Measure.map (fullFactorQuotientCongr D Θ θ hΘ δ δX hδ)
      (fullFactorQuotientMeasure A (twistedCentralizer θ δ) ν) =
      Measure.map (fullFactorOrbitQuotient D Θ θ hΘ δ δX hδ) ν := by
    rw [fullFactorQuotientMeasure, Measure.map_map
      (fullFactorQuotientCongr D Θ θ hΘ δ δX hδ).continuous.measurable
      (fullFactorQuotientEquiv A (twistedCentralizer θ δ)).symm.continuous.measurable]
    rfl
  rw [← hmap]
  exact h2

end Measures

section Fubini

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
  [SecondCountableTopology A] [SecondCountableTopology Y]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]
  [BorelSpace (LeftQuotient (twistedCentralizer θ δ))]

include D in
/-- For a closed twisted orbit and a continuous compactly supported `F` on `X`, the orbital
integral of the `A`-average of `F` is the `A`-average of the orbital integrals. -/
theorem twistedOrbitalIntegral_average_fullFactor (hθc : Continuous θ)
    (hClosed : IsClosed (Set.range fun y : Y => twistedConj θ y δ))
    (αA : Measure A) [SigmaFinite αA] [IsFiniteMeasureOnCompacts αA]
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) [IsFiniteMeasureOnCompacts ν]
    [SFinite ν] (F : X → ℂ) (hF : Continuous F) (hFc : HasCompactSupport F) :
    twistedOrbitalIntegral θ δ ν (fun y => ∫ a, F (D (a, y)) ∂αA) =
      ∫ a, twistedOrbitalIntegral θ δ ν (fun y => F (D (a, y))) ∂αA := by
  have horb := isClosedEmbedding_twistedOrbitFunction_id θ hθc δ hClosed
  let orb := twistedOrbitFunction θ δ (id : Y → Y)
  have hfun : ∀ (g : Y → ℂ) (q : LeftQuotient (twistedCentralizer θ δ)),
      twistedOrbitFunction θ δ g q = g (orb q) := by
    intro g q
    induction q using Quotient.inductionOn with
    | h y => rfl
  unfold twistedOrbitalIntegral
  simp_rw [hfun]
  have hg : IsClosedEmbedding
      (fun p : LeftQuotient (twistedCentralizer θ δ) × A => D (p.2, orb p.1)) :=
    D.toHomeomorph.isClosedEmbedding.comp
      ((Homeomorph.prodComm _ _).isClosedEmbedding.comp (horb.prodMap IsClosedEmbedding.id))
  have hint : Integrable (Function.uncurry fun (q : LeftQuotient (twistedCentralizer θ δ))
      (a : A) => F (D (a, orb q))) (ν.prod αA) :=
    (hF.comp hg.continuous).integrable_of_hasCompactSupport (hFc.comp_isClosedEmbedding hg)
  exact integral_integral_swap hint

end Fubini

end FullFactor

end Langlands.TraceFormula
