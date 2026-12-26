import Langlands.Stabilization.TwistedElliptic.InnerTransport
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosed
import Langlands.Stabilization.TwistedElliptic.EnlargementInner

/-! # Box comparisons for transport to an adelic inner stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u

namespace Enlargement.Inner

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} (Y : P.Inner D) (x : WidePoints P.H)

/-- Geometric data for one comparison, independent of the measures. -/
structure TransportTest where
  n : ℕ
  ρ : MatrixRepresentation Y.B (Fin n)
  τ : MatrixRepresentation P.H (Fin n)
  s : Finset (Place F)
  e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s
  U : Place F → ℝ → Set (AdelicGroupPoints F Y.B)
  V : Place F → ℝ → Set (AdelicGroupPoints F P.H)
  a : Place F → ℝ
  matched : Y.Matched ρ τ
  away : Y.OutsideMap x s e
  ratios : ∀ p ∈ s, RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ (U p) (V p) (a p) p

namespace TransportTest

variable {Y x} (t : Y.TransportTest x)

/-- Product of the local trace density ratios on the exceptional set. -/
def factor : ℝ := ∏ p ∈ t.s, t.a p

/-- Mass of the stabilizer box divided by that of the rational box. -/
def quotient (m : Measure (Y.stabilizer x)) (di : AdelicMeasure P.I)
    (C : Set (outside (Y.stabilizer x) t.s)) (r : ℝ) : ℝ :=
  ((m.map Subtype.val) (box t.s (Subtype.val '' C) t.U r)).toReal /
    ((di.map (AdelicGroupPoints.map F P.I P.H P.i))
      (box t.s (Subtype.val '' (t.e '' C)) t.V r)).toReal

/-- All compact outside neighbourhoods give the indicated limit for this test. -/
def HasLimit (m : Measure (Y.stabilizer x)) (di : AdelicMeasure P.I) (l : ℝ) : Prop :=
  ∀ C : Set (outside (Y.stabilizer x) t.s), IsCompact C → C ∈ 𝓝 1 →
    Tendsto (t.quotient m di C) (𝓝[>] 0) (𝓝 l)

end TransportTest
end Enlargement.Inner

/-- Existence of matched representations, an outside identification and local chart pairs. -/
def InnerTransportTestsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (Y : P.Inner D) (x : WidePoints P.H), P.Admissible D x →
      Nonempty (Y.TransportTest x)

/-- For arbitrary left Haar measures one positive scalar accounts for every comparison. -/
def InnerTransportDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (Y : P.Inner D) (x : WidePoints P.H), P.Admissible D x →
    ∀ (m : Measure (Y.stabilizer x)) (di : AdelicMeasure P.I),
      m.IsHaarMeasure → di.IsHaarMeasure →
      ∃ c : ℝ, 0 < c ∧ ∀ t : Y.TransportTest x, t.HasLimit m di (c * t.factor)

/-- The geometric and density inputs, with the connected normalization, suffice
for the full special transport statement. -/
def InnerTransportReductionStatement : Prop :=
  EnlargementInnerStatement.{u} → InnerStabilizerClosedStatement.{u} →
    ConnectedTamagawaStatement.{u} → InnerTransportTestsStatement.{u} →
    InnerTransportDensityStatement.{u} → SpecialTransportStatement.{u}

end Langlands.Stabilization.TwistedElliptic
