import Langlands.TraceFormula.Ordinary.ChamberOperators
import Langlands.TraceFormula.Ordinary.RegularTwists

/-! # From the factorization of chamber operators to the splitting on induced sections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideRatios ChamberSplitting

namespace ChamberSplitting.Operators

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R : Finset E} {a : Submodule ℝ E} {J T : Operators a H}

theorem self_limit (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hJ : ∀ z y, IsFamily R a (J.matrix z y)) (z y : H) :
    Tendsto (fun x : a => cM R a (J.matrix z y) (innerSL ℝ x)) (approach R a)
      (𝓝 ⟪z, J.induced R a y⟫_ℂ) := by
  have hm := self_mem_leviSpaces hR ha
  rw [J.inner_induced hR ha hJ hm]
  apply (induced_limit hR ha (hJ z y) hm).congr'
  refine Eventually.of_forall fun x => Finset.sum_congr rfl fun Q hQ => ?_
  have he : extendParam a a (innerSL ℝ x) = innerSL ℝ x := by
    ext v
    change innerSL ℝ x (a.orthogonalProjectionOnto (v : E)) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [inducedFamily_eq_of_extension hR le_rfl (hJ z y) hQ hQ (Finset.Subset.refl _) _, he]

/-- A germ identity on a single vector suffices, since only the chamber
values on that vector appear in the weighted sum. -/
theorem inner_split (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hJ : ∀ z y, IsFamily R a (J.matrix z y)) (hT : ∀ z y, IsFamily R a (T.matrix z y))
    {c : Family a} {p : Submodule ℝ E → ℂ} (r : Representative R a c p)
    (z y : H) (he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics R a,
      J Q Λ y = c Q Λ • T Q Λ y) :
    ⟪z, J.induced R a y⟫_ℂ = ∑ U ∈ leviSpaces R a, p U * ⟪z, T.induced R U y⟫_ℂ := by
  have hw : Tendsto (fun x : a => cM R a (familyMul a c (T.matrix z y)) (innerSL ℝ x))
      (approach R a) (𝓝 ⟪z, J.induced R a y⟫_ℂ) := by
    apply (self_limit hR ha hJ z y).congr'
    filter_upwards [(inner_approach R a).eventually he] with x hx
    refine Finset.sum_congr rfl fun Q hQ => ?_
    simp only [familyMul, matrix, hx Q hQ, inner_smul_right]
  rw [tendsto_nhds_unique (r.mul_limit hw) (product_induced hR ha r.limits (hT z y))]
  exact Finset.sum_congr rfl fun U hU => by rw [T.inner_induced hR ha hT hU]

end ChamberSplitting.Operators

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} (A : SectionFamily.{v,w} C N)
  (D : OutsideData C)

/-- Two unweighted operator families on the selected representations, with
their chamberwise relation on outside fixed vectors at almost every twist. -/
structure ChamberFactorization where
  globalOp : ∀ M (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h),
    Operators (D.a M) (A.selected M h σ.val η).E
  normalized : ∀ M (h : M ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists h),
    Operators (D.a M) (A.selected M h σ.val η).E
  regular : ∀ M (h : M ≤ N) (σ : C.Spherical M), ∀ᵐ η ∂P.axis h,
    (∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((globalOp M h σ η).matrix z y)) ∧
    (∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((normalized M h σ η).matrix z y)) ∧
    ∀ y : (A.selected M h σ.val η).E,
      (∀ k, (A.selected M h σ.val η).ρ ((L.atLevi N).outsideInclusion k) y = y) →
      ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ (D.a M)), ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
        globalOp M h σ η Q Λ y = outsideChambers D h σ η Q Λ • normalized M h σ η Q Λ y

namespace ChamberFactorization

variable {A D} (T : A.ChamberFactorization D)

def globalWeights : A.SphericalWeights := fun M h σ η =>
  (T.globalOp M h σ η).induced (subsystem D.R (D.a N)) (D.a M)

def localWeights : A.LocalWeights := fun M h {K} _ _ σ η =>
  (T.normalized M h σ η).induced (subsystem D.R (D.a N)) (D.a K)

variable (H : D.HeightPairing)
  (hb : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M)))

include H hb

theorem split (M : S.Levi) (h : M ≤ N) (σ : C.Spherical M) :
    ∀ᵐ η ∂P.axis h, ∀ y : (A.selected M h σ.val η).E,
      (∀ k, (A.selected M h σ.val η).ρ ((L.atLevi N).outsideInclusion k) y = y) →
      A.splitWeights T.localWeights D M h σ η y = T.globalWeights M h σ η y := by
  filter_upwards [T.regular M h σ, ae_representative D h σ] with η hη hr
  obtain ⟨hJ, hT, he⟩ := hη
  obtain ⟨hR, ha, _⟩ := subsystem_geometry D.roots (D.levi M) (D.above h)
  intro y hy
  apply ext_inner_left ℂ
  intro z
  rw [globalWeights, Operators.inner_split hR ha hJ hT hr.some z y (he y hy)]
  unfold splitWeights
  erw [sum_apply, inner_sum]
  let I := Finset.univ.filter (fun K : S.Levi => M ≤ K ∧ K ≤ N)
  have hi : ∀ K : S.Levi, K ∈ I ↔ K ∈ Set.Icc M N := fun K => by simp [I]
  erw [← Finset.sum_subset (Finset.subset_univ I) (show ∀ K ∈ Finset.univ, K ∉ I →
      ⟪z, (A.intertwining T.localWeights M h).piece D σ η K y⟫_ℂ = 0 from by
    intro K _ hk
    by_cases i : M ≤ K
    · have kn : ¬ K ≤ N := fun k => hk ((hi K).mpr ⟨i, k⟩)
      simp only [IntertwiningData.piece, dite_eq_left i, dite_eq_right kn]
      exact inner_zero_right z
    · simp only [IntertwiningData.piece, dite_eq_right i]
      exact inner_zero_right z)]
  have b := hb M h
  refine Finset.sum_bij (fun K _ => D.a K) (fun K hK => b.1 ((hi K).mp hK))
    (fun K hK J hJ he => b.2.1 ((hi K).mp hK) ((hi J).mp hJ) he) ?_ ?_
  · intro X hX
    obtain ⟨K, hk, rfl⟩ := b.2.2 hX
    exact ⟨K, (hi K).mpr hk, rfl⟩
  · intro K hK
    obtain ⟨i, k⟩ := (hi K).mp hK
    rw [projectedRatio_eq D h σ η H i k]
    simp only [IntertwiningData.piece, dite_eq_left i, dite_eq_left k]
    exact inner_smul_right z (T.localWeights M h i k σ η y) _

theorem agree : (A.reweight T.globalWeights).AgreeOnFixed
    (A.splitWeights T.localWeights D) := by
  intro M h σ
  filter_upwards [T.split H hb M h σ] with η hη
  intro y hy
  rw [A.reweight_apply]
  exact hη y hy

end ChamberFactorization
end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
