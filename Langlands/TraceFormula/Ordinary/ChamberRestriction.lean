import Langlands.TraceFormula.Ordinary.SectionDescent
import Langlands.TraceFormula.Ordinary.FixedCompression

/-! # Restricting chamber operators to the outside fixed space -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary

open OutsideSplitting OutsideRatios ChamberSplitting

namespace ChamberSplitting.Operators

variable {E H V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (R : Finset E) {a : Submodule ℝ E} (U : Submodule ℝ E) (T : Operators a H)
  (i : V →ₗᵢ[ℂ] H) (A : V →L[ℂ] V)

/-- The local weight is the weak limit of a chamber sum. On each vector,
its unweighted operators agree near zero with extensions to finer chambers. -/
def ModelsWeight : Prop :=
  ∃ J : Operators U V,
    (∀ z y, Tendsto (fun x : U => cM R U (J.matrix z y) (innerSL ℝ x))
      (approach R U) (𝓝 ⟪z, A y⟫_ℂ)) ∧
    ∀ y, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ U), ∀ Q ∈ parabolics R U,
      ∃ Q' ∈ parabolics R a, Q ⊆ Q' ∧ T Q' (extendParam U a Λ) (i y) = i (J Q Λ y)

variable {R U T i A}

theorem modelsWeight_of_family [CompleteSpace V] (hR : IsRootSet R) (hU : IsLeviSpace R U)
    {J : Operators U V} (hJ : ∀ z y, IsFamily R U (J.matrix z y))
    (he : ∀ y, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ U), ∀ Q ∈ parabolics R U,
      ∃ Q' ∈ parabolics R a, Q ⊆ Q' ∧ T Q' (extendParam U a Λ) (i y) = i (J Q Λ y)) :
    ModelsWeight R U T i (J.induced R U) :=
  ⟨J, self_limit hR hU hJ, he⟩

theorem ModelsWeight.inner [CompleteSpace H] (m : ModelsWeight R U T i A)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hU : U ∈ leviSpaces R a)
    (hT : ∀ z y, IsFamily R a (T.matrix z y)) (z y : V) :
    ⟪i z, T.induced R U (i y)⟫_ℂ = ⟪z, A y⟫_ℂ := by
  obtain ⟨J, hj, he⟩ := m
  rw [T.inner_induced hR ha hT hU]
  refine tendsto_nhds_unique (induced_limit hR ha (hT (i z) (i y)) hU) ?_
  apply (hj z y).congr'
  filter_upwards [(inner_approach R U).eventually (he y)] with x hx
  refine Finset.sum_congr rfl fun Q hQ => ?_
  obtain ⟨Q', hQ', hs, hv⟩ := hx Q hQ
  have hle := ((mem_leviSpaces_iff hR ha U).mp hU).1
  rw [inducedFamily_eq_of_extension hR hle (hT (i z) (i y)) hQ hQ' hs _]
  simp only [matrix, hv, i.inner_map_map]

end ChamberSplitting.Operators

namespace LeviInputs.Level.SectionFamily.ChamberFactorization

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite

universe v w r

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} (T : A.ChamberFactorization D)
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M) (η : L.RelativeTwists (i.trans k))
  {U : WeightedOperators.{r} (L.Tests N)} (I : A.FixedModel M (i.trans k) σ.val η U)

theorem fixed_weight
    (hr : ∀ z y, IsFamily (subsystem D.R (D.a N)) (D.a M)
      ((T.normalized M (i.trans k) σ η).matrix z y))
    (hm : Operators.ModelsWeight (subsystem D.R (D.a N)) (D.a K)
      (T.normalized M (i.trans k) σ η) I.embed U.weight) (z y : U.space) :
    ⟪I.embed z, T.localWeights M (i.trans k) i k σ η (I.embed y)⟫_ℂ = ⟪z, U.weight y⟫_ℂ := by
  obtain ⟨hR, ha, -⟩ := subsystem_geometry D.roots (D.levi M) (D.above (i.trans k))
  have hK := (subsystem_geometry D.roots (D.levi K) (D.above k)).2.1
  exact hm.inner hR ha ((mem_leviSpaces_iff hR ha _).mpr ⟨D.antitone_a i, hK⟩) hr z y

end LeviInputs.Level.SectionFamily.ChamberFactorization
end Langlands.TraceFormula.Ordinary
