import Langlands.TraceFormula.AdelicLocalTwistTransport
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! Local determination of adelic twisted orbits after finitely many changes. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

/-- Suppose the local classes of `x` outside `s` are those of a point with
closed adelic orbit. Local conjugacy then detects membership in the orbit
of `x`, and closed local orbits on `s` suffice for closedness globally. -/
def AdelicTwistedOrbitLocalGlobal : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
    (τ : Aut G) (z x : AdelicGroupPoints k G) (s : Finset (Place k)),
    IsClosed (TwistedOrbit (adelicAut k τ) z) →
    (∀ v ∉ s, IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k v))
      (atPlace k G v z) (atPlace k G v x)) →
    (∀ y : AdelicGroupPoints k G, y ∈ TwistedOrbit (adelicAut k τ) x ↔
      ∀ v, IsTwistedConjugate ⊤ (G.affinePointsTarget τ.asIso.hom (placeCompletion k v))
        (atPlace k G v x) (atPlace k G v y)) ∧
    ((∀ v ∈ s, IsClosed (Set.range fun a : PlaceGroupPoints k G v =>
      twistedConj (G.affinePointsTarget τ.asIso.hom (placeCompletion k v)) a
        (atPlace k G v x))) → IsClosed (TwistedOrbit (adelicAut k τ) x))

end Langlands.TraceFormula
