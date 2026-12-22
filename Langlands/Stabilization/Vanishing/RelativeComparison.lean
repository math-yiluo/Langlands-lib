import Langlands.Endoscopy.LocalDuality.AbelianH1
import Mathlib.Analysis.Complex.Basic

/-! # Three relative torus invariants for a translated endoscopic parameter -/

noncomputable section
open Langlands.Endoscopy Langlands.Endoscopy.TwistedConjugacy
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.StableOrbit

namespace Langlands.Stabilization.Vanishing

universe u v

/-- Geometric points and complex dual points in coordinates for local duality. -/
structure PairedTorus (Γ : Type u) [Group Γ] [TopologicalSpace Γ] where
  pts : Type u
  [group : CommGroup pts]
  [action : MulDistribMulAction Γ pts]
  dual : Type u
  [dualGroup : CommGroup dual]
  [dualAction : MulDistribMulAction Γ dual]
  pair : LocallyConstantH1 Γ pts →* (fixedGroup Γ dual →* ℂˣ)

attribute [instance] PairedTorus.group PairedTorus.action PairedTorus.dualGroup PairedTorus.dualAction

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

/-- Functoriality of local duality under a torus homomorphism. -/
structure PairingMap (T U : PairedTorus Γ) where
  push : T.pts →* U.pts
  equiv : ∀ (σ : Γ) (t : T.pts), push (σ • t) = σ • push t
  pull : fixedGroup Γ U.dual →* fixedGroup Γ T.dual
  natural : ∀ a b, T.pair a (pull b) = U.pair (mapContinuousH1Hom push equiv a) b

/-- The cochain in the simply connected torus and a lift of the dual point
on the torus dual to the adjoint torus. -/
structure TorusLeg (Γ : Type u) [Group Γ] where
  sc : Type u
  [group : CommGroup sc]
  v : Γ → sc
  dual : Type u
  [dualGroup : CommGroup dual]
  [dualAction : MulDistribMulAction Γ dual]
  k : dual

attribute [instance] TorusLeg.group TorusLeg.dualGroup TorusLeg.dualAction

/-- Coordinates on a quotient torus for two pairs. The two cochains need
only make a cocycle after passage to the quotient. -/
structure RelativeInvariant (X Y : TorusLeg Γ) where
  U : PairedTorus Γ
  left : X.sc →* U.pts
  right : Y.sc →* U.pts
  cocycle : Cocycle Γ U.pts
  continuous : IsLocallyConstant cocycle.val
  represents : ∀ σ, cocycle.val σ = (left (X.v σ))⁻¹ * right (Y.v σ)
  lift : X.dual × Y.dual →* U.dual
  point : fixedGroup Γ U.dual
  point_eq : point.val = lift (X.k, Y.k)

variable {X Y W : TorusLeg Γ}

namespace RelativeInvariant

variable (r : RelativeInvariant X Y)

abbrev invClass := lcClass r.cocycle r.continuous

def value := r.U.pair r.invClass r.point

end RelativeInvariant

/-- The three maps into the quotient of the product of three covering tori,
and the restrictions of its dual point. The last condition says that the
common central translation is killed in the dual quotient. -/
structure TripleInvariant (a : RelativeInvariant X Y) (b : RelativeInvariant Y W)
    (c : RelativeInvariant X W) where
  U : PairedTorus Γ
  i : PairingMap a.U U
  j : PairingMap b.U U
  k : PairingMap c.U U
  left : ∀ x, i.push (a.left x) = k.push (c.left x)
  middle : ∀ y, i.push (a.right y) = j.push (b.left y)
  right : ∀ w, j.push (b.right w) = k.push (c.right w)
  lift : X.dual × Y.dual × W.dual →* U.dual
  equiv : ∀ (σ : Γ) (x : X.dual) (y : Y.dual) (w : W.dual), lift (σ • x, σ • y, σ • w) = σ • lift (x, y, w)
  restrict : ∀ t : fixedGroup Γ U.dual, t.val = lift (X.k, Y.k, W.k) →
    (i.pull t).val = a.lift (X.k, Y.k) ∧ (j.pull t).val = b.lift (Y.k, W.k) ∧
      (k.pull t).val = c.lift (X.k, W.k)
  diagonal : ∀ σ : Γ, lift ((σ • X.k) / X.k, (σ • Y.k) / Y.k, (σ • W.k) / W.k) = 1

/-- Projection from the relative torus to the first adjoint torus. The
central element of the dual Levi maps to the first coordinate in the dual. -/
structure AdjointProjection (c : RelativeInvariant X W) (Z : Type v) [CommGroup Z] where
  T : PairedTorus Γ
  proj : PairingMap c.U T
  adj : X.sc →* T.pts
  left : ∀ x, proj.push (c.left x) = adj x
  right : ∀ w, proj.push (c.right w) = 1
  zT : Z →* fixedGroup Γ T.dual
  torus : T.dual ≃* X.dual
  embed : ∀ z, (proj.pull (zT z)).val = c.lift (torus (zT z).val, 1)
  v : Cocycle Γ T.pts
  continuous : IsLocallyConstant v.val
  represents : ∀ σ, v.val σ = adj (X.v σ)

variable {Z : Type v} [CommGroup Z] {c : RelativeInvariant X W}

/-- The adjoint Levi frame, its Kottwitz map restricted to `Z`, and
compatibility with the pairing for the adjoint torus. -/
structure FramePairing (p : AdjointProjection c Z) where
  L : Type u
  [group : Group L]
  [action : MulDistribMulAction Γ L]
  incl : p.T.pts →* L
  equiv : ∀ (σ : Γ) (t : p.T.pts), incl (σ • t) = σ • incl t
  u : Cocycle Γ L
  continuous : IsLocallyConstant u.val
  h : L
  change : ∀ σ, incl (p.v.val σ) = h * u.val σ * (σ • h)⁻¹
  kot : LocallyConstantH1 Γ L → (Z →* ℂˣ)
  natural : ∀ t z, p.T.pair t (p.zT z) = kot (mapContinuousH1 incl equiv t) z

attribute [instance] FramePairing.group FramePairing.action

/-- Translation on the first dual torus in (9.10). -/
def AdjointProjection.Shift (p : AdjointProjection c Z) (z : Z) (t : fixedGroup Γ c.U.dual) : Prop :=
  t.val = c.lift (X.k * p.torus (p.zT z).val, W.k)

/-- Transitivity at the mixed point (9.11), the frame computation and the
shifted relative pairing with the ordering of (9.9). -/
def RelativeComparisonStatement {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {X Y W : TorusLeg Γ} (a : RelativeInvariant X Y) (b : RelativeInvariant Y W)
    (c : RelativeInvariant X W) (_d : TripleInvariant a b c) {Z : Type v} [CommGroup Z]
    (p : AdjointProjection c Z) (f : FramePairing p) : Prop :=
  c.value = a.value * b.value ∧
  mapContinuousH1 f.incl f.equiv (lcClass p.v p.continuous) = lcClass f.u f.continuous ∧
  ∀ z t, p.Shift z t → c.U.pair c.invClass t =
    (f.kot (lcClass f.u f.continuous) z)⁻¹ * a.value * b.value

end Langlands.Stabilization.Vanishing
