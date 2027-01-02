import Langlands.Stabilization.TwistedElliptic.TamagawaKernelMatching
import Langlands.Global.PrimitiveAdelicHeight

/-! # Separating rational fibres in a nonidentity diagonal -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity
open HarmonicAnalysis (SchwartzBruhat)

universe u

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {L : Type u} [Group L] [TopologicalSpace L]
  {Z : Type u}

/-- On conjugates of principal points, the local label can be read off from a
rational vector whose adelic image depends continuously on the argument. -/
def HasRationalLabels (p : AdelicGroupPoints F A →ₜ* L) (c : L → Z) : Prop :=
  ∃ (n : ℕ) (J : AdelicGroupPoints F A → Fin n → Adeles F) (r : (Fin n → F) → Z),
    Continuous J ∧ ∀ (q : rationalSubgroup F A) (x : AdelicGroupPoints F A),
      ∃ t, J (x⁻¹ * q.val * x) = PrimitiveAdelicHeight.rational F n t ∧
        c (p (x⁻¹ * q.val * x)) = r t

/-- Real diagonal in a single local fibre, with the identity term removed. -/
def fibreDiagonal (p : AdelicGroupPoints F A →ₜ* L) (w : AdelicGroupPoints F A → ℂ)
    (c : L → Z) (b : SchwartzBruhat L) (z : Z) : AdelicGroupPoints F A → ℝ :=
  traceRemainder (F := F) (A := A) (fun g =>
    ({z} : Set Z).indicator (fun _ => (w g * b (p g)).re) (c (p g)))

end TraceDensity

/-- A local invariant with rational labels gives a finite integrable decomposition
of the nonidentity contribution for every Schwartz–Bruhat test. -/
def GoodPlaceFibreExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {A : GroupScheme (Spec (CommRingCat.of F))} {d : ℕ} (a : GaugeLevel A d),
    IsSemisimple A → ∀ (D : Set (AdelicGroupPoints F A)),
    IsFundamentalDomain (rationalSubgroup F A) D (a.m.map Subtype.val) →
    ∀ {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
      [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
      (p : AdelicGroupPoints F A →ₜ* L) (j : L →ₜ* AdelicGroupPoints F A),
    (∀ l, p (j l) = l) → ∀ w, a.IsAwayFactor D p j w →
    ∀ {Z : Type u} [TopologicalSpace Z] [TotallySeparatedSpace Z] (c : L → Z),
    Continuous c → HasRationalLabels p c → ∀ b : SchwartzBruhat L,
      (Function.support (fibreDiagonal p w c b)).Finite ∧
      (∀ z, IntegrableOn (fibreDiagonal p w c b z) D (a.m.map Subtype.val)) ∧
      HasSum (fun z => ∫ x in D, fibreDiagonal p w c b z x ∂(a.m.map Subtype.val))
        (a.awayRemainder D p w b)

end Langlands.Stabilization.TwistedElliptic
