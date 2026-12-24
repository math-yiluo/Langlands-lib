import Langlands.TraceFormula.Ordinary.ChamberSplitting
import Langlands.TraceFormula.Ordinary.SphericalWeights
import Langlands.TraceFormula.Ordinary.OutsideChange

/-! # Splitting the weight on outside fixed vectors by matrix coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily

open OutsideSplitting OutsideEstimate OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M : S.Levi} (A : SectionFamily.{v,w} C N)
  (U : A.LocalWeights) (D : OutsideData C) (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h)

/-- The outside coefficient on every Levi space, evaluated on the projection
of the full relative parameter. -/
def projectedRatio : Submodule ℝ D.E → ℂ := values (D.a M)
  (Satake.r D.R (D.a M) (D.adjoint M) ((C.labels M).outside σ) (D.products M σ)) (D.parameter h η)

theorem projectedRatio_eq (H : D.HeightPairing) {K : S.Levi} (i : M ≤ K) (k : K ≤ N) :
    projectedRatio D h σ η (D.a K) = D.ratio M K σ (D.parameter i (L.restrictTwist i k η)) := by
  rw [OutsideData.parameter_restrict H i k]
  rfl

/-- The face limits for the scalar family and the prime limits for the
matrix coefficients of the normalized family. The global limit is tested
only on vectors fixed by the outside compact. -/
structure ChamberData where
  scalar : Family (D.a M)
  normalized : Finset D.E → StrongDual ℝ (D.a M) →
    (A.selected M h σ.val η).E →L[ℂ] (A.selected M h σ.val η).E
  family : IsFamily (subsystem D.R (D.a N)) (D.a M) scalar
  limits : HasLimits (subsystem D.R (D.a N)) (D.a M) scalar (projectedRatio D h σ η)
  matrix : ∀ y z : (A.selected M h σ.val η).E,
    (∀ k, (A.selected M h σ.val η).ρ ((L.atLevi N).outsideInclusion k) y = y) →
    let d : Family (D.a M) := fun Q Λ => ⟪z, normalized Q Λ y⟫_ℂ
    IsFamily (subsystem D.R (D.a N)) (D.a M) d ∧
    Tendsto (fun x : D.a M => cM (subsystem D.R (D.a N)) (D.a M)
      (familyMul (D.a M) scalar d) (innerSL ℝ x)) (approach (subsystem D.R (D.a N)) (D.a M))
        (𝓝 ⟪z, A.weight M h ⟨σ.val.val, σ.val.property.1⟩ η y⟫_ℂ) ∧
    ∃ q, PrimeLimits (subsystem D.R (D.a N)) (D.a M) d q ∧
      ∀ K (i : M ≤ K) (k : K ≤ N), grouped (subsystem D.R (D.a N)) (D.a M) q (D.a K) =
        ⟪z, U M h i k σ η y⟫_ℂ

variable {A U D h σ η}

/-- A product limit in the root model gives the required splitting on a
fixed vector, after identifying the intermediate Levis with the flats. -/
theorem ChamberData.split (T : A.ChamberData U D h σ η) (H : D.HeightPairing)
    (hb : Set.BijOn D.a (Set.Icc M N) ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M)))
    (y : (A.selected M h σ.val η).E)
    (hy : ∀ k, (A.selected M h σ.val η).ρ ((L.atLevi N).outsideInclusion k) y = y) :
    A.splitWeights U D M h σ η y = A.weight M h ⟨σ.val.val, σ.val.property.1⟩ η y := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨hR, ha, _⟩ := subsystem_geometry D.roots (D.levi M) (D.above h)
  obtain ⟨hd, hw, q, hq, hg⟩ := T.matrix y z hy
  rw [ChamberSplitting.product hR ha T.family hd T.limits hq hw]
  unfold splitWeights
  erw [sum_apply, inner_sum]
  let I := Finset.univ.filter (fun K : S.Levi => M ≤ K ∧ K ≤ N)
  have hi : ∀ K : S.Levi, K ∈ I ↔ K ∈ Set.Icc M N := fun K => by simp [I]
  erw [← Finset.sum_subset (Finset.subset_univ I) (show ∀ K ∈ Finset.univ, K ∉ I →
      ⟪z, (A.intertwining U M h).piece D σ η K y⟫_ℂ = 0 from by
    intro K _ hk
    by_cases i : M ≤ K
    · have kn : ¬ K ≤ N := fun k => hk ((hi K).mpr ⟨i, k⟩)
      simp only [IntertwiningData.piece, dite_eq_left i, dite_eq_right kn]
      exact inner_zero_right z
    · simp only [IntertwiningData.piece, dite_eq_right i]
      exact inner_zero_right z)]
  refine Finset.sum_bij (fun K _ => D.a K) (fun K hK => hb.1 ((hi K).mp hK))
    (fun K hK J hJ he => hb.2.1 ((hi K).mp hK) ((hi J).mp hJ) he) ?_ ?_
  · intro X hX
    obtain ⟨K, hk, rfl⟩ := hb.2.2 hX
    exact ⟨K, (hi K).mpr hk, rfl⟩
  · intro K hK
    obtain ⟨i, k⟩ := (hi K).mp hK
    rw [hg K i k, projectedRatio_eq D h σ η H i k]
    simp only [IntertwiningData.piece, dite_eq_left i, dite_eq_left k]
    exact inner_smul_right z (U M h i k σ η y) _

theorem agreeOnFixed_of_chambers (H : D.HeightPairing)
    (hb : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
      ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M)))
    (ht : ∀ M (h : M ≤ N) (σ : C.Spherical M), ∀ᵐ η ∂P.axis h,
      Nonempty (A.ChamberData U D h σ η)) : A.AgreeOnFixed (A.splitWeights U D) := by
  intro M h σ
  filter_upwards [ht M h σ] with η hη
  exact hη.some.split H (hb M h)

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily
