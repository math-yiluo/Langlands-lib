import Langlands.Stabilization.Spectral.SharpProjection
import Langlands.Stabilization.Spectral.AdelicStability
import Langlands.Global.AdelicLocalInclusion
import Mathlib.Topology.Algebra.RestrictedProduct.Basic

/-! # Automorphic sharp characters at a fixed level -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme Endoscopy.SimultaneousTransfer

universe w

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

abbrev Local (D : AdelicTwist F G) (u : Place F) := Points (D.localTwist u)

abbrev Adeles (D : AdelicTwist F G) (K : ∀ u, Subgroup (Local D u)) :=
  Πʳ u, [Local D u, K u]

/-- The restriction of the fixed adelic character in local rational coordinates. -/
def omega (D : AdelicTwist F G) (u : Place F) :=
  Circle.toUnits.comp (D.omega.comp ((AdelicGroupPoints.ofPlace F G u).comp
    (AdelicTwist.localPoints G u).toMonoidHom))

/-- Local presentations of the sharp groups with their rational and adelic
maps, and the open compacts used to form the restricted product. -/
structure GlobalAction (D : AdelicTwist F G) where
  diagram : Place F → Diagram.{0,0,w}
  action : ∀ u, LocalAction (D.localTwist u) (diagram u)
  topology : ∀ u, TopologicalSpace (Local D u)
  groupTopology : ∀ u, @IsTopologicalGroup (Local D u) (topology u) _
  K : ∀ u, Subgroup (Local D u)
  openK : ∀ u, @IsOpen _ (topology u) (K u : Set (Local D u))
  compactK : ∀ v, @IsCompact _ (topology (.inr v)) (K (.inr v) : Set (Local D (.inr v)))
  fromG : AdelicGroupPoints F G →* Adeles D K
  coord : ∀ x u, fromG x u = rational (D.localTwist u)
    ((AdelicTwist.localPoints G u).symm (AdelicGroupPoints.atPlace F G u x))
  diagonal : Points D.theta.asIso →* Adeles D K
  injective : Function.Injective diagonal
  square : ∀ x, diagonal (rational D.theta.asIso x) =
    fromG (AdelicGroupPoints.rational F G (GaloisPointComparison.rationalCoeffEquiv F G x))

namespace GlobalAction

variable {D : AdelicTwist F G} (A : GlobalAction D)

abbrev H := Adeles D A.K

abbrev single (u : Place F) : Local D u →* A.H :=
  RestrictedProduct.mulSingleMonoidHom A.K u

/-- The outside compact with trivial displayed coordinates. -/
def Away (V : Finset (Place F)) (k : A.H) : Prop :=
  (∀ u ∈ V, k u = 1) ∧ ∀ u ∉ V, k u ∈ A.K u

/-- X.6.3(1), written by clearing the outside coordinates using a
single rational sharp point. -/
def Large (V : Finset (Place F)) : Prop :=
  ∀ x : A.H, ∃ d, ∀ u ∉ V, (A.diagonal d)⁻¹ u * x u ∈ A.K u

/-- Local continuity in the restricted product presentation. -/
def LocallyContinuous (χ : A.H →* ℂˣ) : Prop :=
  ∀ u, @Continuous _ _ (A.topology u) _ (χ.comp (A.single u))

/-- The automorphic characters extending `ω`, unramified off `V`. -/
def C (V : Finset (Place F)) :=
  {χ : A.H →* ℂˣ // A.LocallyContinuous χ ∧ χ.comp A.fromG = Circle.toUnits.comp D.omega ∧
    (∀ d, χ (A.diagonal d) = 1) ∧ ∀ k, A.Away V k → χ k = 1}

variable {V : Finset (Place F)}

abbrev component (χ : A.C V) (u : Place F) := χ.val.comp (A.single u)

end GlobalAction

end Sharp

open Sharp

/-- Finiteness of the extensions and uniqueness at a sufficiently large
set of places in MW X.6.3. -/
def SharpGlobalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} (A : GlobalAction.{w} D)
    (V U : Finset (Place F)),
    (∀ u, Finite (Extension (D.localTwist u) (Sharp.omega D u))) ∧
    (∀ χ : A.C V, ∀ u, (A.component χ u).comp (rational (D.localTwist u)) = Sharp.omega D u) ∧
    (∀ χ : A.C V, ∀ u ∉ V, A.K u ≤ (A.component χ u).ker) ∧
    (V ⊆ U → A.Large V → A.Large U) ∧
    (V ⊆ U → A.Large U →
      Function.Injective (fun χ : A.C V => fun u : U => A.component χ u)) ∧
    (V ⊆ U → A.Large U → Finite (A.C V))

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpGlobalStatement
