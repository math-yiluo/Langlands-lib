import Langlands.TraceFormula.Ordinary.ConstantTermDimension
import Langlands.TraceFormula.Ordinary.StrictOrbitFiniteness
import Langlands.TraceFormula.Ordinary.ProperOrbitLists
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Automorphic.GroupSchemeNormOneAtlas

/-! Residual compactness via bounded convolution identities and split orbit dimensions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace Classical
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurTruncation
open Langlands.Global.AdelicSiegelFactors Langlands.CompactIwasawa
open Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete TwistedDiscrete.ProperLevi

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (D : InductionData F G) {n : ℕ}

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter D.hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic D.hG
local notation "S" => FinitePlotSmoothRationalFunctions F G

/-- A total orthonormal residual eigenfamily with automorphic representatives.
On bounded windows require a common growth exponent, dimension bound for
proper constant term orbits and bounded reproduction by finitely many tests. -/
def ResidualEigenbasisBounds (X : Fin n → smoothModel F D.d) : Prop :=
  ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
  ∃ (I : Type) (e : I → E) (s : I → ℝ) (f : I → S), Orthonormal ℂ e ∧
    fixedIn π₀ (discretePart π₀) (NormalizedDiscrete.finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
    (∀ j, 1 ≤ s j ∧ e j ∈ residualEigenblock D.hG D.hsmooth X U (s j) ∧
      RepresentsEigenrow D X U (e j) (s j) (f j)) ∧
    ∀ L : ℝ, 1 ≤ L → ∃ (R : ℝ) (k b : ℕ) (h : Fin k → H → ℂ) (B : ℝ),
      (∀ l, IsAdelicTestFunction F G (h l)) ∧ ∀ j, s j ≤ L →
        HasUniformGrowthExponent F G D.rho D.hsmooth D.hcalc R (f j) ∧
        ConstantTermDimensionBound fam b (evaluate F G (f j).val) ∧
        ∃ w : Fin k → ℂ, (∀ l, ‖w l‖ ≤ B) ∧ ∀ x,
          ∑ l, w l * rightConvolution F G (h l) (evaluate F G (f j).val) x =
            evaluate F G (f j).val x

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν

variable {D} {X : Fin n → smoothModel F D.d} {a : ℕ}

theorem canonicalCompactTests_of_residualEigenbasisBounds
    (hK : IsParabolicIwasawaCompact F G (Standard.parabolicScheme i ν ∅)
      (Standard.parabolicHom i ν ∅) D.K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j D.K)
    (hr : 0 < D.N) (atlas : NormOneLieAtlas F G D.hsmooth a) {J : Finset (Fin n)}
    (hX : AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) X J)
    (h : ResidualEigenbasisBounds 𝓕 D X) : CanonicalCompactTests D.hG := by
  let _ := hi.isSplitSubtorus.mono
  obtain ⟨A, -⟩ := relativeRootReflectionExistence F G D.hG T i hi
  have hρ := bijective_restrictToTorus_minimal F G T i ν D.hG hi hν
  obtain ⟨g⟩ := LocalFinitenessGroupDatum.nonempty D.hG hi hν
  have hKs (P : ArthurTruncation.StandardIndex D.hG hi ν) :
      IsIwasawaCompact (Standard.parabolicHom i ν P.roots) D.K :=
    Idempotence.isIwasawaCompact_standard D.hG hi hν hK.isIwasawaCompact
      (fun _ h => (mem_simpleFinset D.hG hi).mp (Finset.mem_powerset.mp P.property h))
  apply canonicalCompactTests_of_finiteResidualRows D.hG hX
    D.hmax.isMaximalCompact_comap_ofInfinite.1
  intro U hU L hL
  obtain ⟨I, e, s, f, he, hd, hv, hw⟩ := h U hU
  obtain ⟨R, k, b, u, B, hu, hw⟩ := hw L hL
  let p (j : I) := ‖(s j : ℂ)‖ ≤ L
  have : Finite {j // p j} := by
    apply finite_of_strictOrbitFamily D.hG hi hν A hK.isIwasawaCompact hρ atlas D.hcalc
      hr D.hrho U.toSubgroup g D.hmax hKs hpos U.isOpen hU
      (he.comp _ (Subtype.val_injective (p := p)))
    refine ⟨R, k, b, b, u, B, hu, fun j => ?_⟩
    obtain ⟨hs, _, hf⟩ := hv j.val
    have hsL : s j.val ≤ L := by
      simpa only [p, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hs)] using j.property
    obtain ⟨hg, hb, w, hB, heq⟩ := hw j.val hsL
    have hφ := (mem_ellipticForms_of_representative 𝓕 hf hs hsL).1
    have hfix : IsFixedByFiniteSubgroup F G U.toSubgroup (f j.val) := fun l hl =>
      Subtype.ext (Subtype.ext (Subtype.ext (funext (hf.2.2.2.1 l hl))))
    exact ⟨⟨f j.val, hfix, hg⟩, w, hf.restrict.2, hB, heq, hφ,
      strictOrbitBound_of_dimension D.hG hi hν g D.hmax hK.isIwasawaCompact D.hrho hφ hb⟩
  refine finiteDimensional_of_finite_coordinates _ e p ?_ ?_
  · exact iSup_le fun _ _ hx => hd ⟨hx.2.1, hx.1⟩
  · intro j hj
    refine iSup_le fun t x hx => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_
    have hrow : SmoothEigenrow D.hsmooth (normOneTangent D.hsmooth D.hG ∘ X) π₀ (e j) (s j) :=
      (hv j).2.1.1.2
    exact hrow.orthogonal (norm_canonicalL2RightAction D.hG) hx.2.2
      (fun hit => hj (show ‖(s j : ℂ)‖ ≤ L by rw [hit]; exact t.property))

/-- Choose the compact, a positive-size matrix embedding, the Lie atlas and
an adapted frame before invoking the eigenbasis bounds. -/
theorem canonicalCompactTests_of_eigenbasisBounds (hG : IsConnectedReductive G)
    (h : ∀ D : InductionData F G, 0 < D.N → IsParabolicIwasawaCompact F G
      (Standard.parabolicScheme i ν ∅) (Standard.parabolicHom i ν ∅) D.K →
      ∀ {m : ℕ} (Y : Fin m → smoothModel F D.d) (J : Finset (Fin m)),
        AdaptedFrame D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) Y J →
        ResidualEigenbasisBounds (StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν) D Y) :
    CanonicalCompactTests hG := by
  obtain ⟨K, hK, hpos⟩ := exists_parabolicIwasawaCompact_positiveTorusCompatible F G T i ν hG hi hν
  obtain ⟨N, rho, hrho⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  have hcalc := adelicDifferentialCommutator_of_smooth F G hG.smoothDimension_spec
  obtain ⟨r, ρ, hr, hρ, -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho
    hG.smoothDimension_spec hcalc
  let A : InductionData F G := ⟨hG, K, hK.1, r, ρ, hρ, hG.smoothDimension, hG.smoothDimension_spec, hcalc⟩
  obtain ⟨m, Y, J, hY⟩ := exists_adaptedFrame A.hsmooth hG hK.1.isMaximalCompact_comap_ofInfinite
  exact canonicalCompactTests_of_residualEigenbasisBounds (D := A) hi hν hK hpos hr
    (normOneLieAtlas F G hG) hY (h A hr hK Y J hY)

end Langlands.TraceFormula.Ordinary
