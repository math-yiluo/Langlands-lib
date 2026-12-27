import Langlands.TraceFormula.Ordinary.ConstantTermDefect
import Langlands.TraceFormula.Ordinary.ResidualBasisMass
import Langlands.Global.ArthurTruncationRapidDecayProof
import Langlands.Global.ArthurCuspidalRepresentativeBounds
import Langlands.Global.ArthurTruncationCutoffCovariance

/-! # Compact discrete operators from constant terms of a residual eigenbasis -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.AdelicSiegelFactors Langlands.CompactIwasawa
open Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

universe w
variable {F : Type} [Field F] [NumberField F]

section

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG

/-- One total residual eigenfamily at each level. Lists of exponents and degree
bounds may vary with the level and the eigenvalue window. -/
def ResidualBasisConstantTerms (K : Subgroup H) : Prop :=
  ∃ (d r : ℕ) (hs : SmoothOfRelativeDimension d G.X.hom) (rho : MatrixRepresentation G (Fin r))
    (B : Subgroup H∞) (n : ℕ) (Y : Fin n → smoothModel F d) (J : Finset (Fin n)),
    IsClosedSubgroup rho ∧ IsCompact (B : Set H∞) ∧ AdaptedFrame hs B Y J ∧
    ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
    ∃ (I : Type) (e : I → E) (s : I → ℝ), Orthonormal ℂ e ∧
      fixedIn π₀ (discretePart π₀) (NormalizedDiscrete.finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
        (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
      (∀ j, 1 ≤ s j ∧ e j ∈ residualEigenblock hG hs Y U (s j)) ∧
      ∀ L : ℝ, 1 ≤ L → CommonConstantTerms hG hi hν K hs rho
        (fun j : {j // ‖(s j : ℂ)‖ ≤ L} => e j.val)

theorem canonicalCompactTests_of_residualBasisConstantTerms {K : Subgroup H}
    (hK : IsParabolicIwasawaCompact F G (Standard.parabolicScheme i ν ∅)
      (Standard.parabolicHom i ν ∅) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hc : ResidualBasisConstantTerms hG hi hν K) : CanonicalCompactTests hG := by
  obtain ⟨d, r, hs, rho, B, n, Y, J, hr, hB, hY, hb⟩ := hc
  obtain ⟨D, -⟩ := relativeRootReflectionExistence F G hG T i hi
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  have hKs (P : ArthurTruncation.StandardIndex hG hi ν) :
      IsIwasawaCompact (Standard.parabolicHom i ν P.roots) K :=
    Idempotence.isIwasawaCompact_standard hG hi hν hK.isIwasawaCompact
      (fun _ h => (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp P.property h))
  apply canonicalCompactTests_of_finiteResidualRows hG hY hB
  intro U hU L hL
  obtain ⟨I, e, s, he, hd, hv, hct⟩ := hb U hU
  let p (j : I) := ‖(s j : ℂ)‖ ≤ L
  have : Finite {j // p j} := finite_eigenfamily_of_commonConstantTerms hG hi hν D
    hK.isIwasawaCompact hρ hK.1 hKs hpos hr hU (hasFrameKernels_of_span hs hY.1 hU)
    (he.comp _ (Subtype.val_injective (p := p))) (L := L)
    (fun j => ⟨s j.val, j.property, (hv j.val).2.1⟩) (hct L hL)
  refine finiteDimensional_of_finite_coordinates _ e p ?_ ?_
  · exact iSup_le fun _ _ hx => hd ⟨hx.2.1, hx.1⟩
  · intro j hj
    refine iSup_le fun t x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    have hrow : SmoothEigenrow hs (normOneTangent hs hG ∘ Y) π₀ (e j) (s j) := (hv j).2.1.2
    exact hrow.orthogonal (norm_canonicalL2RightAction hG) hx.2.2
      (fun hit => hj (show ‖(s j : ℂ)‖ ≤ L by rw [hit]; exact t.property))

/-- Choose a chamber and require the basis condition for its maximal Iwasawa compacts. -/
def ResidualConstantTerms : Prop :=
  ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G)
    (hj : IsMaximalSplitTorus j) (v : cocharacterLattice S) (hv : IsGenericCocharacter j v),
    let _ := hj.isSplitSubtorus.mono
    ∀ K : Subgroup H, IsParabolicIwasawaCompact F G (Standard.parabolicScheme j v ∅)
      (Standard.parabolicHom j v ∅) K → ResidualBasisConstantTerms hG hj hv K

variable {hG}

theorem ResidualConstantTerms.compactTests (h : ResidualConstantTerms hG) :
    CanonicalCompactTests hG := by
  obtain ⟨S, j, hj, v, hv, hb⟩ := h
  let _ := hj.isSplitSubtorus.mono
  obtain ⟨K, hK, hpos⟩ := exists_parabolicIwasawaCompact_positiveTorusCompatible F G S j v hG hj hv
  exact canonicalCompactTests_of_residualBasisConstantTerms hG hj hv hK hpos (hb K hK)

variable (D : DiscreteComponent.{w} F G)

/-- Only Levis that contribute a regular Weyl class enter this hypothesis. -/
def DiscreteComponent.ResidualConstantTermBounds : Prop :=
  ResidualConstantTerms D.data.induction.hG ∧
    ∀ j : D.data.Pair, ResidualConstantTerms (D.data.geometry.P j.1).r.isCompatible.levi.isConnectedReductive

theorem DiscreteComponent.ResidualConstantTermBounds.compactDiscreteTests
    (h : D.ResidualConstantTermBounds) : D.CompactDiscreteTests :=
  ⟨h.1.compactTests, fun j => (h.2 j).compactTests⟩

end

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable {G : GlobalKGroup F} (D : DiscreteSystem.{w} G)

theorem DiscreteSystem.estimated_of_residualConstantTerms
    (hC : ∀ i, HasCocharacterBasis (D.component i).data.frame)
    (hK : ∀ i, IsMaximalCompact (D.component i).A.D.K)
    (ht : ∀ i, (D.component i).ResidualConstantTermBounds)
    (t : ℝ) (L : D.Level) (f : L.Tests) : L.Estimated t f :=
  D.estimated_of_compactDiscreteTests hC hK (fun i => (ht i).compactDiscreteTests) t L f

end Langlands.TraceFormula.Ordinary
