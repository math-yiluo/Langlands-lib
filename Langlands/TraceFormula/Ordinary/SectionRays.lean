import Langlands.TraceFormula.Ordinary.RegularChambers
import Langlands.TraceFormula.Ordinary.HeightAction
import Langlands.TraceFormula.Ordinary.ChamberRay

/-! # Chamber estimates on height-twisted sections -/

noncomputable section

set_option maxHeartbeats 4000000

open Langlands.GMFamily Filter MeasureTheory Metric
open scoped Classical InnerProductSpace Topology

namespace Langlands.TraceFormula.Ordinary

/-- Transfer disk estimates across a measurable cutoff, using only the
germs on the retained set. -/
def RayControl.cut {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {p : X → Y} {f g : X → ℝ → ℂ} (A : RayControl p f)
    {s : Set X} (hs : MeasurableSet s)
    (he : ∀ x ∈ s, f x =ᶠ[𝓝 0] g x) (hz : ∀ x ∉ s, g x = 0) :
    RayControl p g where
  radius := A.radius
  pos := A.pos
  inverse := A.inverse
  extension x := if x ∈ s then A.extension x else 0
  germ x := by
    by_cases hx : x ∈ s
    · rw [ite_eq_left hx]
      exact (he x hx).symm.trans (A.germ x)
    · rw [ite_eq_right hx, hz x hx]
      exact EventuallyEq.rfl
  analytic x := by
    split
    · exact A.analytic x
    · exact analyticOnNhd_const
  bound := A.bound
  growth := A.growth
  estimate x z h := by
    split
    · exact A.estimate x z h
    · simpa using (norm_nonneg _).trans (A.estimate x z h)
  value t := s.indicator (A.value t)
  measurable t := (A.measurable t).indicator hs
  agrees x := by
    by_cases hx : x ∈ s
    · simpa only [Set.indicator_of_mem hx] using (A.agrees x).trans (he x hx)
    · simp only [Set.indicator_of_notMem hx, hz x hx]
      exact EventuallyEq.rfl

namespace LeviInputs.Level.SectionFamily.ParabolicFactorization.RegularDomain

open OutsideSplitting OutsideRatios ChamberSplitting

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner OutsideData.finite
  OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C} {M K N : S.Levi}
  {A : SectionFamily.{v,w} C N} {T : A.ParabolicFactorization D}
  (U : T.RegularDomain) (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M)

/-- Entries of the individual normalized chambers admit controlled germs on
the common regular set along a single generic ray for the interval. -/
structure SectionRays where
  height : A.HeightModel (i.trans k) ⟨σ.val.val, σ.val.property.1⟩
  ray : ChamberRay (subsystem D.R (D.a N)) (D.a K)
  control : ∀ x y : (A.selected M (i.trans k) σ.val 1).sections,
    ∀ Q ∈ parabolics (subsystem D.R (D.a N)) (D.a M),
    ∃ f, Nonempty (RayControl (D.parameter (i.trans k)) f) ∧
      ∀ η ∈ U.keep M (i.trans k) σ, f η =ᶠ[𝓝 0] fun s : ℝ =>
        ⟪height.unitary η x.val, T.normalized M (i.trans k) σ η Q
          (extendParam (D.a K) (D.a M) (s • ray.dir)) (height.unitary η y.val)⟫_ℂ

namespace SectionRays

variable {U i k σ} (X : U.SectionRays i k σ)
  (hb : ∀ M : S.Levi, M ≤ N → Set.BijOn D.a (Set.Icc M N)
    ↑(leviSpaces (subsystem D.R (D.a N)) (D.a M)))

include hb in
theorem entries (x y : (A.selected M (i.trans k) σ.val 1).sections) :
    ControlledScalar (D.parameter (i.trans k)) (fun η =>
      ⟪X.height.unitary η x.val, U.restrict.chambers.localWeights M (i.trans k) i k σ η
        (X.height.unitary η y.val)⟫_ℂ) := by
  obtain ⟨hR, ha, _⟩ := subsystem_geometry D.roots (D.levi M) (D.above (i.trans k))
  have hK : D.a K ∈ leviSpaces (subsystem D.R (D.a N)) (D.a M) :=
    (hb M (i.trans k)).mapsTo (show K ∈ Set.Icc M N from ⟨i, k⟩)
  apply X.ray.controlled_operator hR ha hK (U.restrict.normalized M (i.trans k) σ)
    (U.family_all (i.trans k) σ) (fun η => X.height.unitary η x.val)
    (fun η => X.height.unitary η y.val)
  intro Q hQ
  obtain ⟨f, ⟨hf⟩, he⟩ := X.control x y Q hQ
  refine ⟨hf.cut (U.measurable M (i.trans k) σ) ?_ ?_⟩
  · intro η hη
    rw [U.normalized_eq (i.trans k) σ hη]
    exact he η hη
  · intro η hη
    funext s
    simp [restrict, hη]

def bounds : PictureBounds U.restrict.chambers.localWeights D i k σ :=
  X.height.bounds U.restrict.chambers.localWeights D (X.entries hb)

def testBlocks (R : ∀ M K (i : M ≤ K) (k : K ≤ N) (σ : C.Spherical M),
    U.SectionRays i k σ) (V : ∀ M h, A.CompactModel M h)
    (hp : ∀ M, (C.component M).FiniteProfiles t) (f : L.Tests N) :
    TestBlocks U.restrict.chambers.localWeights D f :=
  PictureBounds.testBlocks (fun M K i k σ => (R M K i k σ).bounds hb) V hp f

end SectionRays
end LeviInputs.Level.SectionFamily.ParabolicFactorization.RegularDomain
end Langlands.TraceFormula.Ordinary
