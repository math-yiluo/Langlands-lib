import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.TraceFormula.Ordinary.ComponentLocal
import Langlands.Stabilization.Geometric.CentralCharacter
import Langlands.Stabilization.Geometric.Descent.Hyperspecial
import Langlands.Stabilization.Spectral.AdelicSpectralLabel

/-! # The ordinary discrete distribution on a global K-group -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Geometric Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary

universe w

variable {F : Type} [Field F] [NumberField F] (G : GlobalKGroup F)

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteComponent.haar

local instance componentAffineHom (C : Component F) : IsAffineHom C.G.X.hom :=
  C.reductive.isAffineHom

local instance componentFintype : Fintype G.Index := by
  let := G.finite
  exact Fintype.ofFinite _

/-- A common central induced torus and character, with the component presentations
of its adelic, norm-one and rational images. -/
structure DiscreteSystem where
  Z : GlobalCentralTorus G
  ζ : Z.Character
  unitary : ζ.IsUnitary
  component : ∀ i : G.Index, DiscreteComponent.{w} F (G.component i).G
  image : ∀ i, (component i).A.Z = (Z.embedAdeles i).range
  character : ∀ i (z : AdelicGroupPoints F Z.Z.toGrp) (hz : Z.embedAdeles i z ∈ (component i).A.Z),
    ((component i).A.ζ ⟨Z.embedAdeles i z, hz⟩ : ℂ) = (ζ.character z : ℂ)
  normOne : ∀ i z, Z.embedAdeles i z ∈ normOneSubgroup F (G.component i).G ↔
    z ∈ normOneSubgroup F Z.Z.toGrp
  rational : ∀ i z, Z.embedAdeles i z ∈ AdelicGroupPoints.rationalSubgroup F (G.component i).G ↔
    z ∈ AdelicGroupPoints.rationalSubgroup F Z.Z.toGrp

/-- Disjoint union of the norm-one duals of the connected components. -/
abbrev DiscreteClass := Σ i : G.Index, UnitaryClass.{0,0} (normOneSubgroup F (G.component i).G)

variable {G} (D : DiscreteSystem.{w} G)

/-- The coefficient at a tagged global class. -/
def aDisc (π : DiscreteClass G) : ℂ := (D.component π.1).data.aDisc π.2

namespace DiscreteSystem

/-- A common place set and hyperspecial subgroups for the outside unit tests.
The finite-place levels are also used for the spherical spectral labels. -/
structure Level where
  V : Finset (Place F)
  arch : ∀ v : NumberField.InfinitePlace F, Sum.inl v ∈ V
  finite : Finset (Langlands.Global.FinitePlace F)
  finite_spec : ∀ v, v ∈ finite ↔ Sum.inr v ∈ V
  test : ∀ i, (D.component i).A.Level
  places : ∀ i, (test i).V = V
  levels : ∀ i, AdelicLevels F (G.component i).G
  outside : ∀ i, (test i).K.map (awaySubgroup F (G.component i).G (test i).V).subtype =
    TwistedDiscrete.CanonicalSelectedTrace.outside (G := (G.component i).G) (levels i).L finite
  hyperspecial : ∀ i v, v ∉ finite → Descent.IsHyperspecial (G := (G.component i).G) v
    ((levels i).L v).toSubgroup
  torus : ∀ v : Langlands.Global.FinitePlace F, Subgroup (PlaceGroupPoints F D.Z.Z.toGrp (.inr v))
  torus_hyperspecial : ∀ v, v ∉ finite → Descent.IsHyperspecial (G := D.Z.Z.toGrp) v (torus v)
  unramified : ∀ v, v ∉ finite → ∀ z ∈ torus v, D.ζ.atPlace (.inr v) z = 1

/-- The actual support, with each irreducible tagged by its component. -/
abbrev Support (t : ℝ) := Σ i, (D.component i).support t

/-- The full unitary radius fibre with the specified character. -/
abbrev Fibre (t : ℝ) := Σ i, {π // π ∈ (D.component i).data.atRadius t ∧
  π.HasCharacter (D.component i).A.onKernel}

def tag {t : ℝ} (π : D.Support t) : DiscreteClass G := ⟨π.1, π.2.val⟩

theorem mem_support (π : DiscreteClass G) (t : ℝ) :
    π.2 ∈ (D.component π.1).support t ↔
      (π.2 ∈ (D.component π.1).data.atRadius t ∧ aDisc D π ≠ 0) ∧
        π.2.HasCharacter (D.component π.1).A.onKernel := Iff.rfl

namespace Level

variable {D} (L : D.Level)

/-- The local component tuples and global components index the same finite sum. -/
def indices : G.Index ≃ G.Indices L.V :=
  Equiv.ofBijective (G.indices L.V) ⟨G.oneToOne L.V L.arch, G.onto L.V⟩

/-- The finite direct sum, in product coordinates. -/
abbrev Tests := ∀ i, (L.test i).space

/-- Character on the unit extension of the test in the indicated component. -/
def value (π : DiscreteClass G) (f : L.Tests) : ℂ :=
  π.2.character (D.component π.1).dg ((L.test π.1).lift (f π.1)).val

/-- Scalar estimates for the actual lifts in all components. -/
def Estimated (t : ℝ) (f : L.Tests) : Prop :=
  ∀ i, (D.component i).Estimated t ((L.test i).lift (f i))

end Level
end DiscreteSystem

variable (L : D.Level) (t : ℝ)

/-- Ordinary discrete trace on the central Hecke space at a fixed radius. -/
def discreteAt (f : L.Tests) : ℂ :=
  ∑ i : G.Index, (D.component i).discreteAt t (L.test i) (f i)

private theorem sum_components {I : Type} [Fintype I] {S : I → Type*}
    (a : (Σ i, S i) → ℂ) (b : I → ℂ) (h : ∀ i, HasSum (fun j => a ⟨i, j⟩) (b i)) :
    HasSum a (∑ i, b i) := by
  refine (hasSum_fintype b).sigma_of_hasSum h (Summable.of_norm ?_)
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun i => (h i).summable.norm, (hasSum_fintype _).summable⟩

/-- Absolute character expansion, retaining exactly the nonzero coefficients. -/
theorem discreteAt_expansion (f : L.Tests) (he : L.Estimated t f) :
    HasSum (fun π : D.Support t => aDisc D (D.tag π) * L.value (D.tag π) f)
      (discreteAt D L t f) :=
  sum_components _ _ fun i => (D.component i).expansion t (L.test i) (f i) (he i)

theorem discreteAt_summable_norm (f : L.Tests) (he : L.Estimated t f) :
    Summable (fun π : D.Support t => ‖aDisc D (D.tag π) * L.value (D.tag π) f‖) :=
  (discreteAt_expansion D L t f he).summable.norm

/-- The expansion extended by zero on the rest of the unitary fibre. -/
theorem discreteAt_expansion_all (f : L.Tests) (he : L.Estimated t f) :
    HasSum (fun π : D.Fibre t => aDisc D ⟨π.1, π.2.val⟩ * L.value ⟨π.1, π.2.val⟩ f)
      (discreteAt D L t f) :=
  sum_components _ _ fun i => (D.component i).expansion_all t (L.test i) (f i) (he i)

theorem discreteAt_compare (L' : D.Level) {f : L.Tests} {g : L'.Tests}
    (h : ∀ i, ((L.test i).adelic (f i)).val = ((L'.test i).adelic (g i)).val) :
    discreteAt D L t f = discreteAt D L' t g :=
  Finset.sum_congr rfl fun i _ => (D.component i).compare t (L.test i) (L'.test i) (h i)

/-- Evaluation on arbitrary admissible lifts, one for each component. -/
theorem discreteAt_lift (f : L.Tests) (he : L.Estimated t f)
    (g : ∀ i, (D.component i).A.D.normOne) (hg : ∀ i, (D.component i).Estimated t (g i))
    (hl : ∀ i, (D.component i).A.project (g i) = ((L.test i).adelic (f i)).val) :
    discreteAt D L t f = ∑ i, (D.component i).projected t (g i) :=
  Finset.sum_congr rfl fun i _ =>
    (D.component i).discreteAt_eq t (L.test i) (f i) (he i) (g i) (hg i) (hl i)

end Langlands.TraceFormula.Ordinary
