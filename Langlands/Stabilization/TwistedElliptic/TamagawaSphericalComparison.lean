import Langlands.Stabilization.TwistedElliptic.TamagawaHeckePowers
import Langlands.Global.AdelicLocalCharacterNorm
import Langlands.Representation.Hecke.UnimodularStar

/-! # Variation over a local Hecke algebra in the simple trace formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity Analysis.OperatorIdeals
open Hecke.HeckeAlgebra

universe u

namespace TraceDensity

/-- A single local Hecke function whose convolution square with its adjoint
has Laurent moments at the identity. -/
def HasSphericalMoments (L : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] : Prop :=
  ∃ (ν : Measure L) (_ : ν.IsHaarMeasure) (K : OpenSubgroup L) (hK : IsCompact (K : Set L))
    (b : Corner ν K hK), ν (K : Set L) = 1 ∧ (∫ x, ‖b x‖ ∂ν) ≤ 1 ∧
      HasLaurentMoments (fun k => (((star b * b) ^ k) 1).re)

/-- Operator realization and trace expansion throughout a local Hecke corner.
The local action `R` may send the corner unit to a projection. -/
def GaugeLevel.HasCornerTrace {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}
    (a : GaugeLevel A d) (D : Set (AdelicGroupPoints F A))
    {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [ν.IsHaarMeasure]
    (K : OpenSubgroup L) (hK : IsCompact (K : Set L)) (r : Corner ν K hK → ℝ) : Prop :=
  let dm := (a.m.map Subtype.val).restrict D
  ∃ (R T : Corner ν K hK → Lp ℂ 2 dm →L[ℂ] Lp ℂ 2 dm)
    (g : Corner ν K hK → C_c(AdelicGroupPoints F A, ℂ)),
    (∀ b, R (star b) = star (R b) ∧ ‖R b‖ ≤ ∫ x, ‖b x‖ ∂ν) ∧
    (∀ b c, R (b * c) = R b * R c ∧ T (b * c) = T b * R c ∧ T (b * c) = R b * T c) ∧
    ∀ b, IsTraceClass (T b) ∧ (g b 1).re = (b 1).re ∧
      (operatorTrace (T b)).re = a.t * (b 1).re + r b ∧
      ∀ φ : Lp ℂ 2 dm, (T b φ : AdelicGroupPoints F A → ℂ) =ᵐ[dm] fun x =>
        ∫ y, (∑' q : rationalSubgroup F A, g b (x⁻¹ * q.val * y)) * φ y ∂dm

end TraceDensity

/-- Local spherical moment data can be obtained outside any finite set of places. -/
def AuxiliarySphericalMomentsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine A.X.left], IsSimplyConnected A → ¬ IsQuasiSplit A →
    ∃ᶠ v : FinitePlace F in cofinite, HasSphericalMoments (PlaceGroupPoints F A (.inr v))

/-- The simple trace comparison with arbitrary variation in one finite local factor. -/
def GoodPlaceTraceComparisonStatement : Prop :=
  NumberFieldHassePrincipleStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine A.X.left] {d : ℕ} (a : GaugeLevel A d), IsSimplyConnected A → ¬ IsQuasiSplit A →
    a.ProductNormalized →
    (∀ {B : GroupScheme (Spec (CommRingCat.of F))} {j : ℕ} (b : GaugeLevel B j),
      j < d → IsSimplyConnected B → b.ProductNormalized → b.t = 1) →
    ∀ (Q : QuasiSplitInnerForm A) {e : ℕ} (a₀ : GaugeLevel Q.model e),
    a₀.ProductNormalized →
    ∀ (D : Set (AdelicGroupPoints F A)) (D₀ : Set (AdelicGroupPoints F Q.model)),
    IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val) →
    IsFundamentalDomain (rationalSubgroup F Q.model) D₀ (a₀.m.map Subtype.val) →
    ∀ᶠ v : FinitePlace F in cofinite,
    ∀ (ν : Measure (PlaceGroupPoints F A (.inr v))) [ν.IsHaarMeasure]
      (K : OpenSubgroup (PlaceGroupPoints F A (.inr v)))
      (hK : IsCompact (K : Set (PlaceGroupPoints F A (.inr v)))),
      ν (K : Set _) = 1 → ∃ r : Corner ν K hK → ℝ,
        a.HasCornerTrace D ν K hK r ∧ a₀.HasCornerTrace D₀ ν K hK r

/-- Restrict a matched pair of operator families to powers of a single positive element. -/
def SphericalComparisonReductionStatement : Prop :=
  AuxiliarySphericalMomentsStatement.{u} → GoodPlaceTraceComparisonStatement.{u} →
    KottwitzHeckePowersStatement.{u}

end Langlands.Stabilization.TwistedElliptic
