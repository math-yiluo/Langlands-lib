import Langlands.TraceFormula.Ordinary.CompactTestDensity
import Langlands.TraceFormula.Ordinary.CompactProfiles
import Langlands.TraceFormula.Ordinary.NormalizedSystem
import Langlands.TraceFormula.Ordinary.FiniteTerm
import Langlands.Global.ArthurTruncationRapidDecayProof
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Automorphic.GroupSchemeNormOneAtlas

/-! # Trace class and character expansion from the archimedean choices -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.CompactIwasawa Langlands.Stabilization.Geometric Langlands.Analysis
open Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete.ProperLevi

universe w
variable {F : Type} [Field F] [NumberField F]

section
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

/-- Smooth compact tests act compactly on the full discrete spectrum. -/
theorem canonicalCompactTests (hG : IsConnectedReductive G) : CanonicalCompactTests hG := by
  let := hG.isAffineHom
  obtain ⟨T, i, -, hi, -⟩ := cocharacterMaximalSplitTorus F G (Dynamic.trivialCocharacter G)
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨K, hK, hpos⟩ :=
    exists_parabolicIwasawaCompact_positiveTorusCompatible F G T i ν hG hi hν
  let hs := hG.smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F G hs
  obtain ⟨_, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  obtain ⟨N, r, hN, hr, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ hρ hs hcalc
  let D : InductionData F G := ⟨hG, K, hK.1, N, r, hr, _, hs, hcalc⟩
  exact canonicalCompactTests_of_iwasawa (D := D) hi hν hK hpos hN (normOneLieAtlas F G hG)

variable [IsAffineHom G.X.hom] (C : DiscreteComponent.{w} F G)

theorem DiscreteComponent.compactDiscreteTests : C.CompactDiscreteTests :=
  ⟨canonicalCompactTests C.data.induction.hG,
    fun i => canonicalCompactTests (C.data.geometry.P i.1).r.isCompatible.levi.isConnectedReductive⟩

theorem DiscreteComponent.finiteProfiles (hC : HasCocharacterBasis C.data.frame)
    (hK : IsMaximalCompact C.A.D.K) (t : ℝ) : C.FiniteProfiles t :=
  C.finiteProfiles_of_compactDiscreteTests hC hK C.compactDiscreteTests t

end

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom componentFintype DiscreteComponent.haar

variable {G : GlobalKGroup F}

/-- Each component uses a Cartan real form spanned by cocharacter directions
and a maximal compact at the infinite places for its Hecke tests. -/
def DiscreteSystem.IsStandardAtInfinity (D : DiscreteSystem.{w} G) : Prop :=
  ∀ i, HasCocharacterBasis (D.component i).data.frame ∧ IsMaximalCompact (D.component i).A.D.K

namespace DiscreteSystem.IsStandardAtInfinity

variable {D : DiscreteSystem.{w} G} (h : D.IsStandardAtInfinity)

include h

theorem finiteProfiles (t : ℝ) (i : G.Index) : (D.component i).FiniteProfiles t :=
  (D.component i).finiteProfiles (h i).1 (h i).2 t

theorem traceClass (t : ℝ) (i : G.Index) (j : (D.component i).data.family.ι)
    (g : (D.component i).A.D.normOne) :
    IsTraceClass (((D.component i).data.family.term j).compression
      ((D.component i).data.atRadius t) (D.component i).dg g.val) :=
  (D.component i).term_traceClass t j (h.finiteProfiles t i j) g

theorem estimatedLift (t : ℝ) (g : D.Lifts) (i : G.Index) :
    (D.component i).Estimated t (g i) :=
  (D.component i).estimated_of_finiteProfiles t (h.finiteProfiles t i) (g i)

theorem estimated (L : D.Level) (t : ℝ) (f : L.Tests) : L.Estimated t f :=
  D.estimated_of_finiteProfiles t (h.finiteProfiles t) L f

variable (L : D.Level) (t : ℝ) (f : L.Tests)

theorem expansion :
    HasSum (fun π : D.Support t => aDisc D (D.tag π) * L.value (D.tag π) f)
      (discreteAt D L t f) :=
  discreteAt_expansion D L t f (h.estimated L t f)

theorem summable_norm :
    Summable (fun π : D.Support t => ‖aDisc D (D.tag π) * L.value (D.tag π) f‖) :=
  (h.expansion L t f).summable.norm

theorem expansion_all :
    HasSum (fun π : D.Fibre t => aDisc D ⟨π.1, π.2.val⟩ * L.value ⟨π.1, π.2.val⟩ f)
      (discreteAt D L t f) :=
  discreteAt_expansion_all D L t f (h.estimated L t f)

theorem lift (g : D.Lifts)
    (hl : ∀ i, (D.component i).A.project (g i) = ((L.test i).adelic (f i)).val) :
    discreteAt D L t f = ∑ i, (D.component i).projected t (g i) :=
  discreteAt_lift D L t f (h.estimated L t f) g (h.estimatedLift t g) hl

theorem normalizedLift_eq (b : D.Profiles) (g : D.Lifts)
    (hl : ∀ i, (D.component i).A.project (g i) = ((L.test i).adelic (f i)).val) :
    L.normalizedLift t b g = discreteAt D L t f :=
  L.normalizedLift_eq t b f (h.estimated L t f) g (h.estimatedLift t g) hl

theorem normalizedAt_eq (b : D.Profiles) : L.normalizedAt t b f = discreteAt D L t f :=
  L.normalizedAt_eq t b f (h.estimated L t f)

end DiscreteSystem.IsStandardAtInfinity
end Langlands.TraceFormula.Ordinary
