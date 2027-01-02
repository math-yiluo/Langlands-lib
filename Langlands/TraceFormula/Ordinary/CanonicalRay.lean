import Langlands.TraceFormula.Ordinary.LocalNormalization
import Langlands.TraceFormula.Ordinary.CanonicalBlock

/-! # Integrability from finite blocks of the forward operators -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

open Langlands.GMFamily Filter MeasureTheory
open scoped Classical Topology

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.LocalNormalization

open OutsideSplitting ChamberSplitting WeightedCharacter ParabolicFactorization.RegularDomain

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} (Z : LocalNormalization D N) (T : A.ParabolicFactorization D)
  (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

local notation "P₀" => D.positive M ∩ subsystem D.R (D.a N)

/-- On a transverse ray in the intermediate Levi, realize the canonical
operator on height-twisted smooth sections using unnormalized forward blocks. -/
structure CanonicalRay where
  height : A.HeightModel (i.trans k) ⟨σ.val.val, σ.val.property.1⟩
  ray : ChamberRay (subsystem D.R (D.a N)) (D.a K)
  blocks : ∀ y : (A.selected M (i.trans k) σ.val 1).sections,
    ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
    CanonicalBlock (D.parameter (i.trans k)) ((Z.domain T).keep M (i.trans k) σ)
      (fun η u => forwardFactor (D.a M) P₀ (Z.factors M (i.trans k) σ)
        (D.parameter (i.trans k) η) Q (extendParam (D.a K) (D.a M) (u • ray.dir)))
      (fun η u => densityShift (D.a M) P₀ (Z.factors M (i.trans k) σ)
        (D.parameter (i.trans k) η) Q (extendParam (D.a K) (D.a M) (u • ray.dir))) y.val
      (fun η u => (height.unitary η).symm (T.normalized M (i.trans k) σ η Q
        (extendParam (D.a K) (D.a M) (u • ray.dir)) (height.unitary η y.val)))

namespace CanonicalRay

variable {Z T i k σ}

def normalized (b : Z.CanonicalRay T i k σ) : (Z.domain T).NormalizedRay i k σ := by
  have h := Z.phase T (i.trans k) σ
  let d := h.rayFactors ((Z.domain T).measurable M (i.trans k) σ) (positive D M N) b.ray
  refine NormalizedRay.ofBlocks (Z.domain T) i k σ b.height b.ray d ?_
  intro y Q hQ
  refine h.normalize Q (fun u => extendParam (D.a K) (D.a M) (u • b.ray.dir)) ?_ ?_
    (b.blocks y Q hQ)
  · simp only [← coe_extendParamL]
    fun_prop
  · rw [zero_smul, ← coe_extendParamL, map_zero]

variable (R : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M), Z.CanonicalRay T i k σ)
  (hb : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M)))
  (V : ∀ M h, A.CompactModel M h) (hp : ∀ M, (C.component M).FiniteProfiles t)
  (f : L.Tests N)

def testBlocks : TestBlocks (Z.domain T).restrict.chambers.localWeights D f :=
  NormalizedRay.testBlocks hb (fun M K i k σ => (R M K i k σ).normalized) V hp f

include R hb V hp in
/-- The full term uses the original family even on the exceptional set. -/
theorem integrable (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)
    (c : A.CasimirAction D (i.trans k) σ) (H : D.HeightPairing) :
    Integrable (D.fullTerm i k σ
      ((A.intertwining T.chambers.localWeights M (i.trans k)).localTrace f i k σ))
      (P.axis (i.trans k)) := by
  have ht := (testBlocks R hb V hp f).integrable i k σ c (V M _) (hp M) H
  refine ht.congr ?_
  filter_upwards [(Z.domain T).full M (i.trans k) σ] with η hη
  unfold OutsideData.fullTerm IntertwiningData.localTrace
  congr 1
  have he : (Z.domain T).restrict.chambers.localWeights M (i.trans k) i k σ η =
      T.chambers.localWeights M (i.trans k) i k σ η := by
    exact congrArg (fun g => Operators.induced g (subsystem D.R (D.a N)) (D.a K))
      ((Z.domain T).normalized_eq _ _ hη)
  exact congrArg ((A.system.atLevel M (i.trans k) σ.val η).pairing f) he

end CanonicalRay
end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.LocalNormalization
