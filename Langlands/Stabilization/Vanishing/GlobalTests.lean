import Langlands.Stabilization.Vanishing.RelevantTuples
import Langlands.Stabilization.Geometric.DistributionBasis

/-! # Height restriction and stable indices for global Levi forms -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}

/-- Evaluate one block of a decomposable test at the indicated components and points.
All infinite places are evaluated together. -/
def blockValue (B : PlaceTests F) (arch : ∀ w, Sum.inl w ∈ V)
    (j : ∀ v : V, (B v.val).I) (x : ∀ v : V, ((B v.val).C (j v)).points) :
    ∀ b : blocks V, B.Local b.val → ℂ
  | ⟨none, _⟩, f => (f (fun w => j ⟨.inl w, arch w⟩)).val (fun w => x ⟨.inl w, arch w⟩)
  | ⟨some p, h⟩, f =>
    let v : V := ⟨.inr p, (some_mem_blocks V p).mp h⟩
    (f (j v)).val (x v)

/-- Test functions on the central height domain, presented by restriction
from the source of canonical transfer. -/
structure GlobalTests (J : SourceTests S ζ V) (T : GeometricTests ζ V) where
  good : J.ordinary.GoodOutside V
  integral : J.levels.IntegralOutside V
  restrict : J.Test →ₗ[ℂ] T.space
  onto : Function.Surjective restrict
  product : ∀ (f : ∀ b : blocks V, (J.levels.tests ζ).Local b.val) (x : Z.Domain V),
    (restrict (PiTensorProduct.tprod ℂ f)).val x =
      ∏ b, blockValue (J.levels.tests ζ) T.arch x.1 x.2.val b (f b)

namespace GlobalTests
variable {J : SourceTests S ζ V} {T : GeometricTests ζ V} (P : GlobalTests J T)

/-- A linear section for evaluating forms initially given on unrestricted tests. -/
def extend : T.space →ₗ[ℂ] J.Test :=
  (LinearMap.exists_rightInverse_of_surjective P.restrict
    (LinearMap.range_eq_top.mpr P.onto)).choose
end GlobalTests

variable {G : GlobalKGroup F} {Z₁ : GlobalCentralTorus G} {χ : Z₁.Character}
  {T₁ : GeometricTests χ V}

/-- Spectral coordinates on the test space with the same stable quotient as
in the geometric basis. The character space and both bases are input. -/
structure SpectralBasis (D : DistributionBasis χ V T₁) where
  characters : Submodule ℂ (T₁.space →ₗ[ℂ] ℂ)
  irreducibles : Type
  parameters : Type
  invariant : Module.Basis irreducibles ℂ characters
  endoscopic : Module.Basis parameters ℂ characters
  stableSpan : ∀ d : characters, D.stablyNull ≤ LinearMap.ker d.val ↔
    d ∈ Submodule.span ℂ (endoscopic '' {ψ | D.stablyNull ≤ LinearMap.ker (endoscopic ψ).val})

/-- Stable spectral basis in the chosen endoscopic coordinates. -/
def SpectralBasis.Φ {D : DistributionBasis χ V T₁} (B : SpectralBasis D) : Set B.parameters :=
  {ψ | D.stablyNull ≤ LinearMap.ker (B.endoscopic ψ).val}

/-- Both stable domains for a fixed auxiliary extension. -/
structure StableIndices (χ : Z₁.Character) (V : Finset (Place F)) where
  tests : GeometricTests χ V
  geometric : DistributionBasis χ V tests
  span : geometric.StableSpan
  spectral : SpectralBasis geometric

namespace InducedDatum
variable {C : ZCover S} {J : SourceTests S ζ V} (A : InducedDatum J C)

/-- Source and target realization of finite transfer. The product formula for
restriction to the height domain is evaluated at the designated tuple of
local indices. Surjectivity of restriction is a separate hypothesis.
Restriction is followed by passage to the stable quotient. -/
structure Transfer (h : A.group.IsRelevant) where
  hypotheses : (A.data h).Hypotheses
  good : (A.data h).exceptional ⊆ V
  relevel : J.Test →ₗ[ℂ] A.setup.source.At V
  orbital : ∀ p f, (A.data h).ordinary.family.orbitalAt (blocks V) (J.blockPoints p)
      (relevel f) = J.orbital p f
  tests : GeometricTests A.setup.targetCharacter V
  restrict : A.setup.target.At V →ₗ[ℂ] tests.space
  onto : Function.Surjective restrict
  product : ∀ (f : ∀ b : blocks V, A.setup.target.Local b.val)
      (x : A.setup.central.torus.domain V (fun v => A.setup.aux.localIndex v.val)),
    (restrict (PiTensorProduct.tprod ℂ f)).val ⟨_, x⟩ =
      ∏ b, blockValue A.setup.target tests.arch (fun _ => ()) x.val b (f b)
  stablyNull : Submodule ℂ tests.space
  height : (A.data h).stable.family.AtQ (blocks V) →ₗ[ℂ] tests.space ⧸ stablyNull
  commute : ∀ f, height ((A.data h).stable.family.classAt (blocks V) f) =
    stablyNull.mkQ (restrict f)

variable {A} {h : A.group.IsRelevant}

/-- Canonical transfer of an extended test to the stable height quotient. -/
def Transfer.toStable (B : A.Transfer h) : J.Test →ₗ[ℂ] B.tests.space ⧸ B.stablyNull :=
  B.height.comp (((A.data h).transferAt B.hypotheses V).comp
    (((A.data h).ordinary.family.classAt (blocks V)).comp B.relevel))

end InducedDatum

end Langlands.Stabilization.Vanishing
