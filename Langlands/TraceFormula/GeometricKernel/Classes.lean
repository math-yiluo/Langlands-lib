import Langlands.TraceFormula.TwistedParabolic.LeviStatement
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.MatrixRepresentationRationalPoints

/-! # Conjugacy classes of the quasi-semisimple part in a rational twisted chart -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Endoscopy.SimultaneousTransfer Global TwistedParabolic

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Unipotence on all finite dimensional algebraic matrix representations. -/
def IsUnipotentSection (u : rationalPoints G) : Prop :=
  ∀ (r : ℕ) (ρ : MatrixRepresentation G (Fin r)),
    IsNilpotent ((ρ.rationalMatrix u : Matrix (Fin r) (Fin r) F) - 1)

/-- In left coordinates the decomposition reads
`d δ₀ = u (s δ₀) = (s δ₀) u` with `s δ₀` quasi-semisimple. -/
def IsSemisimplePart (θ : G ≅ G) (d s : rationalPoints G) : Prop :=
  TwistedSemisimple θ s ∧ ∃ u : rationalPoints G, IsUnipotentSection u ∧
    d = u * s ∧ d = s * rationalPoints.mapEquiv θ u

variable [NumberField F]

/-- The rational elements whose quasi-semisimple part is rationally conjugate
in the twisted space to `s δ₀`, embedded in the adeles in the left chart. -/
def coarseClass (θ : G ≅ G) (s : rationalPoints G) : Set (AdelicGroupPoints F G) :=
  {x | ∃ d g : rationalPoints G, principal F G d = x ∧
    IsSemisimplePart θ d (g⁻¹ * s * rationalPoints.mapEquiv θ g)}

/-- Index by sets of rational elements to count each class only once. -/
abbrev Classes (θ : G ≅ G) :=
  ↥(coarseClass θ '' {s : rationalPoints G | TwistedSemisimple θ s})

end Langlands.TraceFormula.GeometricKernel
