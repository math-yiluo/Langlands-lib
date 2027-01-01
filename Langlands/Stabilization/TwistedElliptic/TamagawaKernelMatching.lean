import Langlands.Stabilization.TwistedElliptic.TamagawaSphericalComparison
import Langlands.Global.AdelicLocalInclusion

/-! # Matching nonidentity diagonals with one variable local factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity Analysis.OperatorIdeals
open HarmonicAnalysis (SchwartzBruhat)

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ}
  {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

/-- A normalized factor away from one place, with trace class required only
for the kernels obtained by inserting compact open subgroup indicators. -/
def GaugeLevel.IsAwayFactor (a : GaugeLevel A d) (D : Set (AdelicGroupPoints F A))
    (p : AdelicGroupPoints F A →ₜ* L) (j : L →ₜ* AdelicGroupPoints F A)
    (w : AdelicGroupPoints F A → ℂ) : Prop :=
  let dm := (a.m.map Subtype.val).restrict D
  Continuous w ∧ w 1 = 1 ∧
  (∀ g l, w (j l * g) = w g ∧ w (g * j l) = w g) ∧
  (∀ b : SchwartzBruhat L, HasCompactSupport (fun g => w g * b (p g))) ∧
  ∀ (K : OpenSubgroup L), IsCompact (K : Set L) →
    let f := fun g => w g * (K : Set L).indicator (fun _ => (1 : ℂ)) (p g)
    ∀ T : Lp ℂ 2 dm →L[ℂ] Lp ℂ 2 dm,
      (∀ φ : Lp ℂ 2 dm, (T φ : AdelicGroupPoints F A → ℂ) =ᵐ[dm] fun x =>
        ∫ y, (∑' q : rationalSubgroup F A, f (x⁻¹ * q.val * y)) * φ y ∂dm) →
      IsTraceClass T

/-- Real contribution of the nonidentity diagonal for a pure tensor. -/
def GaugeLevel.awayRemainder (a : GaugeLevel A d) (D : Set (AdelicGroupPoints F A))
    (p : AdelicGroupPoints F A →ₜ* L) (w : AdelicGroupPoints F A → ℂ) (b : L → ℂ) : ℝ :=
  ∫ x in D, traceRemainder (F := F) (A := A) (fun g => (w g * b (p g)).re) x
    ∂(a.m.map Subtype.val)

end TraceDensity

/-- Matching away factors and nonidentity diagonals for local test functions,
without any operators giving a local action. -/
def GoodPlaceKernelMatchingStatement : Prop :=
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
    letI : IsAffine Q.model.X.left := by
      let := a₀.reductive.isAffineHom
      exact isAffine_of_isAffineHom Q.model.X.hom
    ∀ᶠ v : FinitePlace F in cofinite,
    ∃ (i : PlaceGroupPoints F A (.inr v) ≃ₜ* PlaceGroupPoints F Q.model (.inr v))
      (w : AdelicGroupPoints F A → ℂ) (w₀ : AdelicGroupPoints F Q.model → ℂ),
      let p := atPlace F A (.inr v)
      let p₀ := (i.symm : PlaceGroupPoints F Q.model (.inr v) →ₜ* _).comp (atPlace F Q.model (.inr v))
      a.IsAwayFactor D p (ofPlaceContinuous F A (.inr v)) w ∧
      a₀.IsAwayFactor D₀ p₀ ((ofPlaceContinuous F Q.model (.inr v)).comp i) w₀ ∧
      ∀ b : SchwartzBruhat (PlaceGroupPoints F A (.inr v)),
        a.awayRemainder D p w b = a₀.awayRemainder D₀ p₀ w₀ b

/-- From matching scalar diagonals and trace class at subgroup indicators
to the two actions and both convolution laws on every corner. -/
def GoodPlaceKernelReductionStatement : Prop :=
  GoodPlaceKernelMatchingStatement.{u} → GoodPlaceTraceComparisonStatement.{u}

end Langlands.Stabilization.TwistedElliptic
