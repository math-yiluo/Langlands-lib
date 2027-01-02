import Langlands.TraceFormula.TwistedDiscrete.InducedLeviSection
import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Global.AdelicImaginaryInducedAction

/-! # Level blocks in the completed induced representation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G}

/-- The infinite factor of the chosen adelic compact. -/
abbrev InductionData.archCompact (D : InductionData F G) :=
  D.K.comap (ofInfinite F G).toMonoidHom

/-- Ambient labels, independent of the parabolic. Occurrence imposes the
isotypic condition on `π` and forces `τ` to be an irreducible coefficient space. -/
structure SpectralType (D : InductionData F G) (M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] where
  π : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F M))
  τ : Submodule ℂ (D.archCompact → ℂ)

namespace InducingParabolic

variable (X : InducingParabolic D M) (ρ : Representation ℂ (AdelicGroupPoints F G) X.Space)

/-- The closed span of inducing forms with all normalized Levi restrictions in `π`. -/
def leviTypePart (π : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F M))) : Submodule ℂ X.Space :=
  (Submodule.span ℂ {v : X.Space | ∃ φ, ∃ hφ : X.IsForm φ,
    X.Represents v φ ∧ ∀ k : D.K, X.leviSection hφ k ∈ π}).topologicalClosure

/-- Restriction of the action to the archimedean compact. -/
abbrev archAction : Representation ℂ D.archCompact X.Space :=
  ρ.comp ((ofInfinite F G).toMonoidHom.comp D.archCompact.subtype)

/-- Matrix coefficients distinguish inequivalent compact types without
choosing a copy or a basis in any one parabolic. -/
def archCoefficients (W : Submodule ℂ X.Space) : Submodule ℂ (D.archCompact → ℂ) :=
  Submodule.span ℂ {f | ∃ v w : W, f = fun k => ⟪(v : X.Space), X.archAction ρ k w⟫_ℂ}

/-- All copies of the compact type with the specified space of matrix coefficients. -/
def archTypePart (τ : Submodule ℂ (D.archCompact → ℂ)) : Submodule ℂ X.Space :=
  (sSup {W : Submodule ℂ X.Space | IsIrreducibleSubrepresentation (X.archAction ρ) W ∧
    FiniteDimensional ℂ W ∧ X.archCoefficients ρ W = τ}).topologicalClosure

/-- The full level block for the pair of labels, including every multiplicity. -/
def jointBlock (K : OpenSubgroup (FiniteAdelicGroupPoints F G)) (j : SpectralType D M) :
    Submodule ℂ X.Space :=
  fixedIn ρ (X.leviTypePart j.π ⊓ X.archTypePart ρ j.τ) (finiteLevel K : Set _)

/-- Only nonzero blocks for actual discrete Levi isotypes are counted. -/
abbrev OccurringType (K : OpenSubgroup (FiniteAdelicGroupPoints F G)) :=
  {j : SpectralType D M // j.π ∈ isotypicParts
    (canonicalL2RightAction F M centralSplitTorusCharacter X.r.isCompatible.levi.isConnectedReductive)
    (norm_canonicalL2RightAction X.r.isCompatible.levi.isConnectedReductive) ∧
    X.jointBlock ρ K j ≠ ⊥}

/-- The nonzero joint level submodule. -/
abbrev levelBlock (K : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (j : X.OccurringType ρ K) : Submodule ℂ X.Space := X.jointBlock ρ K j.val

/-- Dimension with all automorphic and compact multiplicities included.
Finite dimensionality is required when interpreting this number. -/
def levelDimension (K : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (j : X.OccurringType ρ K) : ℝ := Module.finrank ℂ (X.levelBlock ρ K j)

end InducingParabolic

/-- Orthogonal decomposition at a fixed compact open level. The blocks are
independent of the imaginary parameter, as are the fixed spaces at this level. -/
def InducedLevelBlocksStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M)
    (ρ : RealCharacterParameter F X.P → Representation ℂ (AdelicGroupPoints F G) X.Space),
    IsImaginaryInducedAction X ρ →
    ∀ (K : OpenSubgroup (FiniteAdelicGroupPoints F G)), IsCompact (K : Set (FiniteAdelicGroupPoints F G)) →
    finiteLevel K ≤ D.K →
    Countable (X.OccurringType (ρ 0) K) ∧
    (Pairwise fun i j => X.levelBlock (ρ 0) K i ⟂ X.levelBlock (ρ 0) K j) ∧
    (∀ j, FiniteDimensional ℂ (X.levelBlock (ρ 0) K j)) ∧
    (∀ j, ∀ v ∈ X.levelBlock (ρ 0) K j, ∃ φ, ∃ hφ : X.IsForm φ,
      X.Represents v φ ∧ ∀ k : D.K, X.leviSection hφ k ∈ j.val.π) ∧
    (∀ ν k, k ∈ D.K → ρ ν k = ρ 0 k) ∧
    ∀ ν, (⨆ j, X.levelBlock (ρ 0) K j).topologicalClosure =
      fixedIn (ρ ν) ⊤ (finiteLevel K : Set _)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
