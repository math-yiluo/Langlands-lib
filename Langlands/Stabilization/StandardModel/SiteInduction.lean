import Langlands.Stabilization.StandardModel.LeviProjection
import Langlands.Stabilization.StandardModel.LeviTrace
import Langlands.Stabilization.StandardModel.LevelResolution

/-! # From the lower packet decomposition to the proper spectral expansion -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.StandardModel
open Global HeckeSpectrum LevelSums
universe u v k r i l
namespace SiteInduction

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi X V K)
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (T : Set J.pairs) (f : X.Level S)
    {W M : Type} [Fintype W] (Y : WeylRegrouping.Lifts.{u,v} W)
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ)

/-- Rational class and lower packet for each parameter lift, Levi parameter
in its orbit and regular Weyl element. -/
structure Lower where
  pair : Regular Y d → H.family.Pair
  order : ∀ p, weylOrder (AdelicGroupPoints.rationalSubgroup F X.G)
    (H.family.levi (pair p).1).MF = Nat.card (Y.Γ p.1)
  determinant : ∀ p, |(H.family.levi (pair p).1).classDet (pair p).2.val| =
    (d p.2.2.val : ℝ)
  packet : ∀ p : Regular Y d, LeviProjection.Packet.{i} T (r₀ p.2.2.val)
    (ε p.2.2.val) (a p.2.2.val)

variable {H J T Y d r₀ ε a} (D : Lower.{u,v,k,r,i} H J T Y d r₀ ε a)

/-- Copies of the retained representations over a proper regular class. -/
abbrev Lower.Occurrence (j : H.family.Pair) :=
  Σ p : {p // D.pair p = j}, Σ n : (D.packet p.val).I, Fin ((D.packet p.val).mult n)

def Lower.raw (j : H.family.Pair) (b : T) (z : D.Occurrence j) : ℂ :=
  (D.packet z.1.val).raw z.2.1 b

/-- The decomposition concerns the selected proper operator itself at each
label, before integration over the height frequencies. -/
def Lower.Realizes : Prop :=
  ∀ (j : H.family.Pair) (b : T), Nonempty (LeviTrace.Decomposition.{0,r,max u v i,l}
    (volume : Measure V) (fun p => (piDisc (J.label b.val) X.U.K S H.B (H.terms S)
      (H.test (includeLevel f)) p).proper j) (D.raw j b))

end SiteInduction

def SiteInductionStatement : Prop :=
  LeviTraceStatement.{0,r,max u v i,l} → LeviProjectionStatement.{i,0} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : Type k} (H : HeckeLevi X V K)
    {S : Finset (FinitePlace F)} (J : HeckeJoint X S) (T : Set J.pairs) (f : X.Level S)
    {W M : Type} [Fintype W] [Fintype M] (Y : WeylRegrouping.Lifts.{u,v} W)
    (d : W → ℕ) (r₀ : W → ℂ) (ε a : W → M → ℂ) (D : SiteInduction.Lower.{u,v,k,r,i} H J T Y d r₀ ε a),
    D.Realizes.{u,v,k,r,i,l} f → Nonempty (LevelResolution.Induced H J T f Y d r₀ ε a)

end Langlands.Stabilization.StandardModel
