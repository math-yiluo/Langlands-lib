import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylJacquetGap
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardInducedJacquetExponentGap

/-! # Uniform compression on the unitary orbit of a discrete series -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV w

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Aubert.General Langlands.Plancherel Langlands.Jacquet
open Langlands.BruhatTits.DynamicUnipotentContainment
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

/-- Uniform spectral gap on the common kernel of the unitary Jacquet quotients
at distinct branch eigenvalues. Individual and joint lifting on fixed vectors
also apply at collisions. -/
def WeylOrbitCompressionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G), IsMaximalSplitTorus i →
    ∀ (p : SemistandardSpectralIndex i) (rp : CocharacterPresentation hG p)
      (hc : torusCentralizer i ≤ p.levi) (A : CommGroupScheme (Spec (CommRingCat.of F)))
      (a : A.toGrp ⟶ (chosenLeviModel p).scheme) (ha : IsSplitComponent a)
      [((chosenLeviModel p).splitCenter a).Normal]
      [MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
      [BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter a)]
      (mu : Measure (levi p ⧸ (chosenLeviModel p).splitCenter a)) [mu.IsHaarMeasure]
      (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)),
    IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter a)
      ((chosenLeviModel p).splitCenter_le_center a ha) π.obj.representation mu →
    ∀ (t : Fˣ), Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0) →
    ∀ (z : Subgroup.center (levi p)), ((z : levi p) : rationalPoints G) = cocharPoint rp.hom t →
    let W := SemistandardWeylConjugacyQuotient i p.toLevi p.toLevi hc
    let δ := HaarModulus.closedRestrictCharacter (radical p) (isClosed_radical p)
      (levi p) (decomposition p).levi_le_normalizer
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (B : UnitaryOrbitRepresentative (chosenLeviModel p).normCharacters π)
        (Nbar : Subgroup (rationalPoints G)) (K : OpenSubgroup (rationalPoints G))
        (hK : IsCompact (K : Set (rationalPoints G))),
      IsIwahoriContraction K (radical p) (levi p) Nbar ((z : levi p) : rationalPoints G) →
      let E := (normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj B.val.obj
      let σ := normalizedActionOfModulus E.representation (radical p) (levi p)
        (decomposition p).levi_le_normalizer δ
      let T := (inverseHalfCharacter δ (z : levi p) : ℂ) •
        compressedAction E.representation E.isSmooth K hK ((z : levi p) : rationalPoints G)
      let L := K.toSubgroup.comap (levi p).subtype
      ∀ [Fintype W] (Y : W → Type w) [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)]
        (τ : ∀ v, Representation ℂ (levi p) (Y v)) (eig : W → ℂˣ)
        (f : ∀ v, σ.IntertwiningMap (τ v)),
      (∀ v, (τ v).IsIrreducible) → (∀ v, f v ≠ 0) → (∀ v, ‖(eig v : ℂ)‖ = 1) →
      (∀ v y, τ v (z : levi p) y = (eig v : ℂ) • y) →
      let H := fun v (x : fixedVectors E.representation K.toSubgroup) =>
        f v (Jacquet.mk E.representation (radical p) (x : E))
      (∀ v x, H v (T x) = (eig v : ℂ) • H v x) ∧
      (∀ v x, H v x ∈ fixedVectors (τ v) L) ∧
      (∀ v y, y ∈ fixedVectors (τ v) L → ∃ x, H v x = y) ∧
      (∀ v w, (¬ ∃ e : (τ v).Equiv (τ w), ∀ x, f w x = e (f v x)) →
        ∀ y ∈ fixedVectors (τ v) L, ∀ b ∈ fixedVectors (τ w) L, ∃ x, H v x = y ∧ H w x = b) ∧
      (Function.Injective eig → ∀ eigen : ℂ, ∀ x : fixedVectors E.representation K.toSubgroup,
        (∀ v, H v x = 0) → x ≠ 0 → T x = eigen • x → ‖eigen‖ ≤ ρ)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
