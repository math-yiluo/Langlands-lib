import Langlands.Stabilization.Spectral.AdelicStability
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparation

/-! # Stability of each part at fixed infinitesimal and outside characters -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete Shimura Shimura.LevelHecke AdelicTwist.Stability

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- Local functionals used to recognize stably null factors, for example
stable characters at infinity and stable orbital integrals at finite places. -/
abbrev LocalRows (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) :=
  ∀ u : Place F, Set ((PlaceGroupPoints F G u → ℂ) → ℂ)

/-- Local spectral detection is needed only on factors of actual test products. -/
def AdelicTwist.Stability.DetectedBy (A : D.Stability) (K : AdelicLevels F G)
    (rows : LocalRows F G) : Prop :=
  ∀ (V : Finset (FinitePlace F)) (h : ∀ u : Place F, PlaceGroupPoints F G u → ℂ)
    (f : D.Test), Decomposed K V h f → f.val ≠ 0 →
    ∀ u ∈ places V, A.Null u (h u) ↔ ∀ r ∈ rows u, r (h u) = 0

/-- Products of local transformations which act by scalars on the specified
rows. Finite-place factors are unchanged. -/
def RowTransform (rows : LocalRows F G) (h k : ∀ u : Place F, PlaceGroupPoints F G u → ℂ) : Prop :=
  (∀ p : FinitePlace F, k (.inr p) = h (.inr p)) ∧
  ∀ w : NumberField.InfinitePlace F,
    ∃ T : (PlaceGroupPoints F G (.inl w) → ℂ) → (PlaceGroupPoints F G (.inl w) → ℂ),
      k (.inl w) = T (h (.inl w)) ∧ ∀ r ∈ rows (.inl w), ∃ z : ℂ, ∀ x, r (T x) = z * r x

namespace AdelicSpectrum

variable (S : AdelicSpectrum.{v,w} D K ram I)

/-- The tuple of individual twisted traces on a test. -/
def values (f : D.Test) (i : I) : ℂ := (S.rep i).character f

/-- Spectral image of finite linear combinations of the indicated tests. -/
def valueSpan (E : Set D.Test) : Submodule ℂ (I → ℂ) := Submodule.span ℂ (S.values '' E)

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- Peaking on bounded Hermitian parameters. Each multiplier is realizable on
tests and its action on product traces is a finite combination of products
with local scalar actions on the detecting rows. -/
def RowPeaks [IsAffineHom G.X.hom] (N : AdelicSpectralNorms D) (rows : LocalRows F G) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ν : InfChar, D.IsHermitian ν → N.realSize ν ≤ R →
    ∃ m : InfChar → ℂ, S.AdmitsMultiplier Set.univ m ∧ m ν = 1 ∧
      (∀ ξ : InfChar, D.IsHermitian ξ → N.realSize ξ ≤ R → ξ ≠ ν → ‖m ξ‖ < 1) ∧
      ∀ V, ram ⊆ V → ∀ h (f : D.Test), Decomposed K V h f → f.val ≠ 0 →
        (fun i => m (S.infinitesimal i) * S.values f i) ∈
          S.valueSpan {g | g.val ≠ 0 ∧ ∃ k, Decomposed K V k g ∧ RowTransform rows h k}

/-- Outside insertion on a single product. Its trace vector is in the span
of products with the original displayed factors and arbitrary extra factors. -/
def OutsideInsertion (V : Finset (FinitePlace F)) : Prop :=
  ∀ h (f : D.Test), Decomposed K V h f → f.val ≠ 0 →
    ∀ b : LevelHeckeAlgebra ℂ (K.away V).subgroup, ∃ g : D.Test,
      S.values g ∈ S.valueSpan {t | ∃ W, V ⊆ W ∧ ∃ k, Decomposed K W k t ∧
        ∀ u ∈ places V, k u = h u} ∧
      ∀ (i : I) (c : K.Character V), (S.rep i).HasSphericalLabel K V c →
        (S.rep i).integrated g = c b • (S.rep i).integrated f

end AdelicSpectrum

/-- MW X.5.5(i) with local spectral detection and test-transform inputs.
Reassembly at a given set of places requires only the semi-finite decomposition. -/
def StablePartsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (A : D.Stability) (N : AdelicSpectralNorms D)
    (a : I → ℂ) (V : Finset (FinitePlace F)), ram ⊆ V → S.UnramifiedOff a V →
    (∀ rows, A.DetectedBy K rows → S.RowPeaks N rows → S.OutsideInsertion V →
      S.IsStableSemiFinite A N a → ∀ ν c, A.StableAt K V (S.trace (S.part a V ν c))) ∧
    (S.IsSemiFinite N a → (∀ ν c, A.StableAt K V (S.trace (S.part a V ν c))) →
      A.StableAt K V (S.trace a))

end Langlands.Stabilization.Spectral
