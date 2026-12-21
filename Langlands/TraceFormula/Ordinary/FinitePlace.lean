import Langlands.Representation.Hecke.CentralCharacterTest
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical

/-! # Ordinary tests and the nonarchimedean central-character spaces -/

noncomputable section

open TopologicalSpace Function Matrix
open scoped NNReal

namespace Langlands.TraceFormula.Ordinary

universe u v w

/-- A function space with the final topology of its pieces before passage to the
locally convex vector topology. -/
structure TestModel (X : Type u) where
  carrier : Submodule ℂ (X → ℂ)
  finalTopology : TopologicalSpace carrier

namespace TestModel

variable {X : Type u} (D : TestModel X)

/-- Tests with their own topology, independent of the pointwise topology. -/
def Tests : Type u := D.carrier

instance : AddCommGroup D.Tests := inferInstanceAs (AddCommGroup D.carrier)
instance : Module ℂ D.Tests := inferInstanceAs (Module ℂ D.carrier)
instance : Module ℝ D.Tests := inferInstanceAs (Module ℝ D.carrier)
instance : IsScalarTower ℝ ℂ D.Tests := inferInstanceAs (IsScalarTower ℝ ℂ D.carrier)
instance : FunLike D.Tests X ℂ where
  coe f := (f : D.carrier).val
  coe_injective _ _ h := Subtype.ext h

variable {D}

@[ext] theorem ext {f g : D.Tests} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem mem (f : D.Tests) : (f : X → ℂ) ∈ D.carrier := (f : D.carrier).property

variable (D)

def test (f : X → ℂ) (hf : f ∈ D.carrier) : D.Tests := (⟨f, hf⟩ : D.carrier)

@[simp] theorem test_apply (f : X → ℂ) (hf : f ∈ D.carrier) (x : X) : D.test f hf x = f x := rfl

def values : D.Tests →ₗ[ℂ] (X → ℂ) := D.carrier.subtype

/-- The finest locally convex vector topology coarser than the final topology. -/
instance topology : TopologicalSpace D.Tests :=
  sInf {t : TopologicalSpace D.Tests | D.finalTopology ≤ t ∧
    @IsTopologicalAddGroup D.Tests t _ ∧ @ContinuousSMul ℂ D.Tests _ _ t ∧
    @LocallyConvexSpace ℝ D.Tests _ _ _ _ t}

instance : IsTopologicalAddGroup D.Tests := isTopologicalAddGroup_sInf fun _ h => h.2.1
instance : ContinuousSMul ℂ D.Tests := continuousSMul_sInf fun _ h => h.2.2.1
instance : LocallyConvexSpace ℝ D.Tests := .sInf fun _ h => h.2.2.2

theorem final_le : D.finalTopology ≤ D.topology := le_sInf fun _ h => h.1

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [t : TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [LocallyConvexSpace ℝ V]

theorem continuous_iff (T : D.Tests →ₗ[ℂ] V) :
    Continuous T ↔ D.finalTopology ≤ induced T t := by
  rw [continuous_iff_le_induced]
  exact ⟨le_trans D.final_le, fun h => sInf_le ⟨h, isTopologicalAddGroup_induced T,
    continuousSMul_induced T, LocallyConvexSpace.induced (T.restrictScalars ℝ)⟩⟩

/-- The identity on functions is injective and continuous with dense range. -/
def DenseInclusion (C : TestModel X) : Prop :=
  ∃ T : D.Tests →L[ℂ] C.Tests, (∀ f x, T f x = f x) ∧ Injective T ∧ DenseRange T

end TestModel

variable {G : Type u} [Group G]

/-- The inverse central character law. -/
def equivariantSpace (Z : Subgroup G) (ζ : Z →* Circle) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ z : Z, ∀ x, f (z.val * x) = (ζ z : ℂ)⁻¹ * f x}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    intro z x
    simp only [Pi.add_apply, hf z x, hg z x, mul_add]
  smul_mem' c f hf := by
    intro z x
    simp only [Pi.smul_apply, smul_eq_mul, hf z x, mul_left_comm c]

variable [TopologicalSpace G]

/-- The image of the nonzero set is contained in a compact set of the quotient. -/
def CompactModulo (Z : Subgroup G) (f : G → ℂ) : Prop :=
  ∃ S : Set (G ⧸ Z), IsCompact S ∧ ∀ x, f x ≠ 0 → QuotientGroup.mk x ∈ S

open HarishChandraSchwartz

/-- Logarithmic height and spherical weight on the quotient group. -/
structure FiniteWeights (Q : Type u) [Group Q] [TopologicalSpace Q] where
  Ξ : Q → ℝ
  σ : Q → ℝ
  positive : ∀ q, 0 < Ξ q
  nonnegative : ∀ q, 0 ≤ σ q
  continuousXi : Continuous Ξ
  continuousHeight : Continuous σ
  compact : ∀ R, IsCompact {q | σ q ≤ R}
  level : OpenSubgroup Q
  invariant : ∀ a ∈ level, ∀ b ∈ level, ∀ q, σ (a * q * b) = σ q

/-- Realize the weights by the compact integral of the Iwasawa half-modulus and
the log of the entry norm of a closed linear embedding and its inverse. -/
def FiniteWeights.ofIwasawa {Q : Type u} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MeasurableSpace Q] [BorelSpace Q] {P K : Subgroup Q} [CompactSpace K]
    (hPK : IsIwasawaPair P K) (δ : P →* ℝ≥0ˣ) (hδ : ∀ p : P, (p : Q) ∈ K → δ p = 1)
    (hK : IsOpen (K : Set Q)) {F : Type v} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
    {ι : Type w} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (τ : Q →* GL ι F) (hτ : Topology.IsClosedEmbedding τ) : FiniteWeights Q where
  Ξ := xi hPK δ
  σ := height τ
  positive := xi_pos hδ hK
  nonnegative := height_nonneg τ
  continuousXi := continuous_xi hδ hK
  continuousHeight := continuous_height τ hτ.continuous
  compact := isCompact_height_le τ hτ
  level := ⟨heightSubgroup τ, isOpen_heightSubgroup τ hτ.continuous⟩
  invariant _ ha _ hb := height_mul_mul τ ha hb

variable (Z : Subgroup G) [Z.Normal] (ζ : Hecke.SmoothUnitaryCharacter Z)

/-- The nonarchimedean Hecke space with its finest locally convex topology. -/
def finiteHecke : TestModel G where
  carrier := Hecke.CentralCharacterTest.submodule Z ζ
  finalTopology := ⊥

/-- Identification before equipping the Hecke space with its test topology. -/
def finiteHeckeEquiv : (finiteHecke Z ζ).Tests ≃ₗ[ℂ] Hecke.CentralCharacterTest Z ζ :=
  LinearEquiv.refl ℂ (Hecke.CentralCharacterTest Z ζ)

variable (W : FiniteWeights (G ⧸ Z))

/-- Both weights are constant on central cosets. -/
abbrev pullXi : G → ℝ := W.Ξ ∘ QuotientGroup.mk
abbrev pullHeight : G → ℝ := W.σ ∘ QuotientGroup.mk

/-- The subspace of a fixed level cut out by the central character. -/
def finiteLevel (U : CompactOpenSubgroup G) : Submodule ℂ (Level (pullXi Z W) (pullHeight Z W) U) :=
  (equivariantSpace Z ζ.toMonoidHom).comap
    (levelSubmodule (pullXi Z W) (pullHeight Z W) U.toSubgroup).subtype

def finiteSchwartzFunctions : Submodule ℂ (G → ℂ) :=
  equivariantSpace Z ζ.toMonoidHom ⊓ schwartzSubmodule (pullXi Z W) (pullHeight Z W)

/-- A fixed-level inclusion, before passage to the locally convex limit. -/
def finiteLevelMap (U : CompactOpenSubgroup G) :
    finiteLevel Z ζ W U →ₗ[ℂ] finiteSchwartzFunctions Z ζ W where
  toFun f := ⟨f.val, f.property, levelSubmodule_le_schwartzSubmodule _ _ U
    ⟨f.val.isBiInvariant, f.val.nu_lt_top⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inductive limit of the equivariant levels with Harish-Chandra seminorms. -/
def finiteSchwartz : TestModel G where
  carrier := finiteSchwartzFunctions Z ζ W
  finalTopology := ⨆ U : CompactOpenSubgroup G, coinduced (finiteLevelMap Z ζ W U) inferInstance

/-- The canonical continuous linear map from a single equivariant level. -/
def finiteLevelInclusion (U : CompactOpenSubgroup G) :
    finiteLevel Z ζ W U →L[ℂ] (finiteSchwartz Z ζ W).Tests where
  toLinearMap := finiteLevelMap Z ζ W U
  cont := by
    rw [continuous_iff_coinduced_le]
    exact le_trans (le_iSup_of_le U le_rfl) (TestModel.final_le (finiteSchwartz Z ζ W))

/-- The inclusion and density assertion for a nonarchimedean group. -/
def FinitePlaceDensityStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (Z : Subgroup G) [Z.Normal] [IsClosed (Z : Set G)], Z ≤ Subgroup.center G →
    ∀ (ζ : Hecke.SmoothUnitaryCharacter Z) (W : FiniteWeights (G ⧸ Z)),
      (∀ f : Hecke.CentralCharacterTest Z ζ, ∀ U : OpenSubgroup G,
        ∃ K : CompactOpenSubgroup G, K.1 ≤ U ∧ IsBiInvariant K.toSubgroup f) ∧
      (finiteHecke Z ζ).DenseInclusion (finiteSchwartz Z ζ W)

end Langlands.TraceFormula.Ordinary
