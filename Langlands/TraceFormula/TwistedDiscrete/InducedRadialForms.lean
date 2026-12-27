import Langlands.TraceFormula.TwistedDiscrete.RadialEigenchain
import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof
import Langlands.Stabilization.Spectral.InducedFormSmooth
import Langlands.Global.AdelicSliceOperatorAutomorphy

/-! # Radial coefficient equations on inducing forms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Archimedean Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {n : ℕ}
  [IsAffineHom G.X.hom] {𝓓 : InductionData F G}
  {L : GroupScheme (Spec (CommRingCat.of F))} [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]
  (Y : InducingParabolic 𝓓 L) {X : Fin n → smoothModel F 𝓓.d}
local notation "A" => AdelicGroupPoints F G
local notation "H" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "I∞" => 𝓘(ℝ, smoothModel F 𝓓.d)
local notation "D" => plotSmoothEnvelopingAction F G 𝓓.hsmooth 𝓓.hcalc
local notation "V" => Lp ℂ 2 Y.measure

/-- The equation for the normalized coefficients as functions on the adelic group.
The derivatives act on the infinite slices with the finite coordinate fixed. -/
def HasRadialFormChain (X : Fin n → smoothModel F 𝓓.d) (s : ℝ) (r : ℂ)
    (φ : ℕ → A → ℂ) : Prop :=
  0 < r.re ∧ (∃ N, ∀ j, N ≤ j → φ j = 0) ∧
    ∃ hφ : ∀ j, Y.IsForm (φ j), ∀ j,
      adelicSliceOperatorValue (hφ j).1.2.1 (D (ellipticElement 𝓓.hsmooth X)) =
        ((s : ℂ) + r ^ 2) • φ j - (2 * r) • φ (j + 1) + φ (j + 2)

/-- Identify the weak elliptic image from the Iwasawa restriction of the
pointwise differentiated section. -/
theorem ellipticImage_of_inducedForm {ρ : Representation ℂ A Y.Space} (hρ : Y.IsRightAction ρ)
    (hs : InducedFormSmoothStatement)
    {x z : Y.Space} {φ : A → ℂ} (hφ : Y.IsForm φ) (hx : Y.Represents x φ)
    (hz : Y.Represents z (adelicSliceOperatorValue hφ.1.2.1 (D (ellipticElement 𝓓.hsmooth X)))) :
    HasEllipticImage 𝓓.hsmooth X ρ x z := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G 𝓓.hsmooth
  let := smoothLieGroup F G 𝓓.hsmooth
  let : LieGroup I∞ (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  let σ := archimedeanAction ρ hρ.norm ιi
  obtain ⟨w, hw, hw'⟩ := hs Y hρ hφ hx
  have hwx : x ∈ smoothDomain 𝓓.hsmooth σ := hw ▸ w.property
  have he := hw' (ellipticElement 𝓓.hsmooth X) 1
  simp only [map_one, Module.End.one_apply, mul_one] at he
  have hD : (SmoothVectorManifold.envelopingAction I∞ σ (ellipticElement 𝓓.hsmooth X) w).val =
      ellipticVector 𝓓.hsmooth X σ x := by
    simp only [ellipticElement, signedSquares, Finset.sum_empty, smul_zero, sub_zero,
      map_sub, map_one, map_sum, pow_two, map_mul, LinearMap.sub_apply, Module.End.one_apply,
      LinearMap.sum_apply, Module.End.mul_apply, Submodule.coe_sub, Submodule.coe_sum,
      SmoothVectorManifold.envelopingAction_ι_tmul, one_smul, ellipticVector, ← hw]
  have hz' : z = ellipticVector 𝓓.hsmooth X σ x := by
    refine Eq.trans ?_ hD
    exact Subtype.ext (Lp.ext (hz.trans he.symm))
  have hp := ellipticValue_row X (π := σ) hρ.norm (LinearIsometry.id : Y.Space →ₗᵢ[ℂ] Y.Space)
    (fun _ _ => rfl) hwx
  exact ⟨fun y => (hp y).1, fun y => hz'.symm ▸ (hp y).2⟩

private theorem represents_recurrence {x : ℕ → Y.Space} {φ : ℕ → A → ℂ}
    (hx : ∀ j, Y.Represents (x j) (φ j)) (a b : ℂ) (j : ℕ) :
    Y.Represents (a • x j - b • x (j + 1) + x (j + 2))
      (a • φ j - b • φ (j + 1) + φ (j + 2)) := by
  let u := fun k => (x k : V)
  unfold InducingParabolic.Represents
  filter_upwards [Lp.coeFn_add (a • u j - b • u (j + 1)) (u (j + 2)),
    Lp.coeFn_sub (a • u j) (b • u (j + 1)), Lp.coeFn_smul a (u j),
    Lp.coeFn_smul b (u (j + 1)), hx j, hx (j + 1), hx (j + 2)] with y he he' ha hb hj hj' hj''
  refine he.trans ?_
  simp only [Pi.add_apply, he', Pi.sub_apply, ha, hb, Pi.smul_apply, u, hj, hj', hj'']
  rfl

/-- Lift a pointwise radial equation to the smooth Hilbert space equations. -/
theorem HasRadialFormChain.exists_sections {ρ : Representation ℂ A Y.Space} (hρ : Y.IsRightAction ρ)
    (hs : InducedFormSmoothStatement)
    {s : ℝ} {r : ℂ} {φ : ℕ → A → ℂ} (h : HasRadialFormChain Y X s r φ) :
    ∃ x : ℕ → Y.Space, HasRadialEigenchain 𝓓.hsmooth X ρ s r x ∧
      ∀ j, Y.IsSection (x j) (φ j) := by
  obtain ⟨hr, ⟨N, hN⟩, hφ, he⟩ := h
  choose x hx using fun j => (inducedRealization F G Y).1 _ (hφ j)
  have hrep (j : ℕ) := (hx j).2.2.2
  refine ⟨x, ⟨hr, ⟨N, ?_⟩, ?_⟩, hx⟩
  · intro j hj
    apply Subtype.ext
    apply Lp.ext
    refine (hrep j).trans ?_
    rw [hN j hj]
    exact (Lp.coeFn_zero _ _ _).symm
  · intro j
    apply ellipticImage_of_inducedForm Y hρ hs (hφ j) (hrep j)
    rw [he j]
    exact represents_recurrence Y hrep _ _ _

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
