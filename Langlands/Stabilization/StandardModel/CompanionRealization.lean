import Langlands.Stabilization.StandardModel.CompanionTrace
import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Unitary.CommutingFixedVector
import Langlands.Global.AdelicGroupProduct

/-! # Realization of the companion traces on a given induced space -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Analysis
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.StandardModel

open Global

universe z

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : AdelicGroupPoints F G →* (V →L[ℂ] V))

namespace CompanionRealization

/-- Restrict to the vectors fixed by the given finite level before integrating tests. -/
def fixed (L : OpenSubgroup (FiniteAdelicGroupPoints F G)) : Submodule ℂ V :=
  fixedIn (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) ⊤
    (ofFinite F G '' (L : Set _))

variable (L : OpenSubgroup (FiniteAdelicGroupPoints F G))

theorem invariant (g : InfiniteAdelicGroupPoints F G) (x : fixed π L) :
    π (ofInfinite F G g) x.val ∈ fixed π L := by
  refine ⟨Submodule.mem_top, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have he : π (ofFinite F G k) x.val = x.val := x.property.2 _ ⟨k, hk, rfl⟩
  change (π (ofFinite F G k) * π (ofInfinite F G g)) x.val = _
  rw [← map_mul, ← (factors_commute F G g k).eq, map_mul, mul_apply_eq_comp, he]

/-- The archimedean action on the finite-level fixed space. -/
def level : InfiniteAdelicGroupPoints F G →* (fixed π L →L[ℂ] fixed π L) :=
  invariantSubmoduleRepresentation (π.comp (ofInfinite F G).toMonoidHom)
    (fixed π L) (invariant π L)

end CompanionRealization

variable [CompleteSpace V]

/-- Actual integrated operators for the given representation, with a common
finite-dimensional range at every Hecke bound. -/
structure CompanionRealization (D : HeckeData F G) (σ : HeckeData.Symmetries F G)
    (M : HaarData (AdelicGroupPoints F G)) (π : AdelicGroupPoints F G →* (V →L[ℂ] V)) where
  continuous : IsContinuousRepresentation π
  act : D.symmetric σ → V →L[ℂ] V
  integrable : ∀ f : D.symmetric σ, ∀ x : V, by
    letI := M.measurable
    exact Integrable (fun g => f.val g • π g x) M.vol
  integrated : ∀ f : D.symmetric σ, ∀ x, act f x = by
    letI := M.measurable
    exact ∫ g, f.val g • π g x ∂M.vol
  traceClass : ∀ f, IsTraceClass (act f)
  bounded : ∀ b : D.Bound, ∃ S : Submodule ℂ V, FiniteDimensional ℂ S ∧
    ∀ f : D.symmetric σ, D.HasBound b f.val → ∀ x, act f x ∈ S

variable {π} {D : HeckeData F G} {σ : HeckeData.Symmetries F G}
    {M : HaarData (AdelicGroupPoints F G)}

/-- Attach the supplied normalized intertwiner on exactly the given Hilbert space. -/
def CompanionRealization.companion (B : CompanionRealization D σ M π) (R : V →L[ℂ] V)
    (hR : ∀ x, R (R x) = x) (hc : ∀ g, Commute R (π g)) : CompanionAction.{z} M (D.symmetric σ) where
  induction :=
    { V := V
      π := π
      continuous := B.continuous
      act := B.act
      integrable := B.integrable
      integrated := B.integrated
      traceClass := B.traceClass }
  R := R
  involution := hR
  commutes := hc

/-- Admissibility at the finite levels gives trace-class integration and
uniform finite ranges for the symmetric tests with trivial central subgroup. -/
def CompanionRealizationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} (M : HaarData (AdelicGroupPoints F G))
    {V : Type z} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : AdelicGroupPoints F G →* (V →L[ℂ] V)),
    D.X = ⊥ → IsContinuousRepresentation π →
    (∀ L : OpenSubgroup (FiniteAdelicGroupPoints F G), L ≤ D.Kf →
      Langlands.Archimedean.IsAdmissible (CompanionRealization.level π L) D.K) →
    Nonempty (CompanionRealization D σ M π)

end Langlands.Stabilization.StandardModel
