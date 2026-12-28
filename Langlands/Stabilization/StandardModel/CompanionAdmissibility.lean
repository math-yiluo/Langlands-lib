import Langlands.Stabilization.Global.HeckeSphericalTensor
import Langlands.Representation.Archimedean.HilbertSubmoduleAction
import Langlands.Representation.Unitary.CommutingFixedVector
import Langlands.Global.AdelicGroupProduct

/-! # Admissibility at finite levels and the range of companion tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Analysis
open Langlands.Archimedean

namespace Langlands.Stabilization.StandardModel

open Global

universe z

namespace FiniteLevel

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {M : HaarData (AdelicGroupPoints F G)} {Q : Submodule ℂ (AdelicGroupPoints F G → ℂ)}
    (U : TestAction.{z} M Q) (L : OpenSubgroup (FiniteAdelicGroupPoints F G))

/-- Vectors fixed by the image of a finite level. -/
def vectors : Submodule ℂ U.V := fixedIn U.algebraic ⊤ (ofFinite F G '' (L : Set _))

theorem invariant (g : InfiniteAdelicGroupPoints F G) (x : vectors U L) :
    U.π (ofInfinite F G g) x.val ∈ vectors U L := by
  refine ⟨Submodule.mem_top, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  have he : U.π (ofFinite F G k) x.val = x.val := x.property.2 _ ⟨k, hk, rfl⟩
  change (U.π (ofFinite F G k) * U.π (ofInfinite F G g)) x.val = _
  rw [← map_mul, ← (factors_commute F G g k).eq, map_mul,
    mul_apply_eq_comp, he]

/-- The infinite adelic group acting on the fixed vectors. -/
def action : InfiniteAdelicGroupPoints F G →* (vectors U L →L[ℂ] vectors U L) :=
  invariantSubmoduleRepresentation (U.π.comp (ofInfinite F G).toMonoidHom)
    (vectors U L) (invariant U L)

end FiniteLevel

/-- Admissibility of the archimedean action at each finite level below the
specified compact open subgroup gives a common finite-dimensional space of
outputs for every bound of the symmetric Hecke algebra. -/
def CompanionAdmissibilityStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : HeckeData.Symmetries F G} {M : HaarData (AdelicGroupPoints F G)}
    (U : TestAction.{z} M (D.symmetric σ)),
    (∀ L : OpenSubgroup (FiniteAdelicGroupPoints F G), L ≤ D.Kf →
      Langlands.Archimedean.IsAdmissible (FiniteLevel.action U L) D.K) →
    ∀ b : D.Bound, ∃ S : Submodule ℂ U.V, FiniteDimensional ℂ S ∧
      ∀ f : D.symmetric σ, D.HasBound b f.val → ∀ x, U.act f x ∈ S

end Langlands.Stabilization.StandardModel
