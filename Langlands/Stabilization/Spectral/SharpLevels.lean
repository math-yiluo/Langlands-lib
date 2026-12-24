import Langlands.Stabilization.Spectral.SharpSupport
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! # Changing the displayed places in the sharp decomposition -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical RestrictedProduct

namespace Langlands.Stabilization.Spectral

open Global GroupScheme

universe w z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G}

abbrev GlobalAction.Factor (A : GlobalAction D) (u : Place F) := (A.diagram u).source.Q

abbrev GlobalAction.Factors (A : GlobalAction D) (V : Finset (Place F)) :=
  ∀ u : V, A.Factor u

variable {A : GlobalAction.{w} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {V U : Finset (Place F)}

/-- Display the old factors and put the chosen unit at each new place. -/
def GlobalAction.enlarge (one : ∀ u, A.Factor u) (U : Finset (Place F)) (f : A.Factors V) :
    A.Factors U :=
  fun u => if h : u.val ∈ V then f ⟨u.val, h⟩ else one u

/-- Pure tensors of local invariant tests in an adelic test space. The
local unit hypotheses are those used for the support assertion of X.6.2.
The equations on `tensor` describe the unprojected restricted product. -/
structure TensorSystem (T : TraceAction A M) (ram : Finset (Place F)) where
  transfer : ∀ u, LocalTransfer (A.action u) (Sharp.omega D u)
  reps : ∀ u, (A.action u).Representatives
  unit : ∀ u, A.Factor u
  spherical : ∀ u ∉ ram, ∃ K, ∃ I : Subgroup (transfer u).W,
    (A.action u).IsUnit K (unit u) ∧
      (LocalAction.Preserves K (A.K u) ∨ (transfer u).UnitTransfer I (A.K u) (unit u))
  tensor : ∀ V : Finset (Place F), MultilinearMap ℂ (fun u : V => A.Factor u) M
  equivariant : ∀ {V}, ram ⊆ V → ∀ (f : A.Factors V) (u : V) a,
    T.act (A.single u a) (tensor V f) =
      tensor V (Function.update f u ((A.action u).act a (f u)))
  outside : ∀ {V}, ram ⊆ V → ∀ (f : A.Factors V) k, A.Away V k →
    T.act k (tensor V f) = tensor V f
  refine_level : ∀ {V U}, ram ⊆ V → V ⊆ U → ∀ f : A.Factors V,
    tensor U (GlobalAction.enlarge unit U f) = tensor V f

namespace TensorSystem

variable {T : TraceAction A M} {ram : Finset (Place F)} (B : TensorSystem T ram)

def project (ξ : Characters D V) (f : A.Factors V) : A.Factors V :=
  fun u => (A.action u).project (B.reps u) (ξ u) (f u)

/-- Use the local components of a global character at the displayed
places, possibly including places outside its level. -/
def globalProject (χ : A.C V) (f : A.Factors U) : A.Factors U :=
  fun u => (Fintype.card (A.action u).Q : ℂ)⁻¹ •
    ∑ q, (A.component χ u ((B.reps u).val q) : ℂ) •
      (A.action u).act ((B.reps u).val q) (f u)

def value (f : A.Factors V) : ℂ := T.trace (B.tensor V f)

end TensorSystem
end Sharp

open Sharp

/-- MW X.6.3, the support lemma at an arbitrary level, the finite
decomposition at a large level, and insertion of projected units. -/
def SharpLevelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {A : GlobalAction.{w} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] {T : TraceAction A M}
    {ram : Finset (Place F)} (B : TensorSystem T ram) {V U : Finset (Place F)},
    ram ⊆ V → V ⊆ U → A.Large U → ∀ f : A.Factors V,
    Finite (A.C V) ∧
    (∀ ξ : Characters D V, (¬ ∃ χ : A.C V, GlobalAction.Extends χ ξ) →
      B.value (B.project ξ f) = 0) ∧
    (A.Large V →
      B.value f = ∑' χ : A.C V, B.value (B.globalProject χ f)) ∧
    (A.Large V → ∀ χ : A.C V,
      B.value (B.globalProject χ f) =
        B.value (B.globalProject χ (GlobalAction.enlarge B.unit U f)))

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpLevelsStatement
