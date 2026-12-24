import Langlands.Stabilization.Local.DualTwist
import Langlands.Endoscopy.Data.Basic
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-! # The split sharp parameter of a toral elliptic datum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped Classical

namespace Langlands.Stabilization.Spectral

open Endoscopy Endoscopy.Data Endoscopy.Parameter Endoscopy.Nonstandard Local.DualTwist

universe w

namespace Sharp

variable {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}

/-- Coordinates for I.2.7 in a split matrix presentation adapted to `N`.
`aut` lifts conjugation by the twisted element. `connected` is the
connectedness input for its fixed subgroup on the simply connected cover. -/
structure SplitLift (N : EndoscopicDatum L a) where
  B : BasedDatum.{0,0,0}
  twist : basedAutomorphisms B.datum B.base
  torus : DualTorus B →* ComplexGL L.n
  reflects : ∀ t, torus t ∈ center L.toMatrixLGroup → t ∈ dualCentre B
  neutral_mem : ∀ t ∈ neutral B twist, torus t ∈ N.dual
  SC : Type
  [group : Group SC]
  [topology : TopologicalSpace SC]
  cover : SC →* ComplexGL L.n
  continuous : Continuous cover
  dual : ∀ y, cover y ∈ L.dual
  aut : MulAut SC
  lift : ∀ y, N.s * cover y = cover (aut y) * N.s
  connected : IsPreconnected {y | aut y = y}
  scTorus : ScTorus B →* SC
  project_torus : ∀ t, cover (scTorus t) = torus (scProjection B t)
  pinned : ∀ t, aut (scTorus t) = scTorus (scAction B twist t)
  z : W → dualCentre B
  x : W → SC
  defect : W → scCentre B
  section_mem : ∀ w, (torus (z w).val * cover (x w), w) ∈ N.group
  equation : ∀ w, aut (x w) = scTorus (defect w).val * x w

attribute [instance] SplitLift.group SplitLift.topology

variable {N : EndoscopicDatum L a}

/-- The image of `(z(w), a_sc(w))` in the sharp dual centre. -/
def SplitLift.parameter (H : SplitLift N) (w : W) : Local.DualTwist.Sharp H.B H.twist :=
  QuotientGroup.mk' (relation H.B H.twist).range
    (⟨project H.B H.twist (H.z w).val, _, (H.z w).property, rfl⟩, H.defect w)

end Sharp

/-- The toral obstruction in X.6.1(iii). A trivial parameter puts the
matrix part of every element of the datum in its dual group. For a
commutative elliptic dual group the ambient simple system is then empty. -/
def SharpTorusStatement : Prop :=
  ∀ {W : Type w} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
    {N : EndoscopicDatum L a} (H : Sharp.SplitLift N),
    (∀ w, H.parameter w = 1) →
    (∀ g ∈ N.group, g.1 ∈ N.dual) ∧
    (N.IsElliptic → (∀ s ∈ N.dual, ∀ t ∈ N.dual, s * t = t * s) → IsEmpty H.B.simple)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpTorusStatement
