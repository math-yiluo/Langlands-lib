import Langlands.TraceFormula.Ordinary.JointCenterBound
import Langlands.TraceFormula.Ordinary.CanonicalSmoothingGrowth
import Langlands.TraceFormula.Ordinary.ResidualEigenbasisBounds

/-! Finiteness of orthonormal families reproduced by one smooth convolution. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
  (D : InductionData F G)

local notation "H" => AdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter D.hG
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Q" => NormOneRationalQuotient F G
local notation "mQ" => normOneRationalQuotientHaarMeasure F G

/-- A compact-finite vector in one irreducible summand, reproduced by a
bounded scalar multiple of the specified test operator. -/
def IsReproducedFiniteVector (t : CompactTest F G) (B : ℝ) (x : E) : Prop :=
  (∃ W : Submodule ℂ E, IsIrreducibleSubrepresentation π₀ W ∧
    x ∈ W ⊓ canonicalL2FiniteSubmodule D.hG D.K) ∧
  ∃ c : ℂ, ‖c‖ ≤ B ∧ c • canonicalL2IntegratedAction D.hG t.val t.integrable x = x

variable {D} {x : Lp ℂ 2 (canonicalMeasure F G)} {f : FinitePlotSmoothRationalFunctions F G}

/-- The equality of quotient vectors lifts pointwise to their continuous representatives. -/
theorem RealizesFiniteVector.reproduce (hf : RealizesFiniteVector D x f)
    (t : CompactTest F G) {c : ℂ}
    (hc : c • canonicalL2IntegratedAction D.hG t.val t.integrable x = x) :
    ∀ g, c * rightConvolution F G t.val (evaluate F G f.val) g = evaluate F G f.val g := by
  have hcont := (isAdelicSmoothFunction_canonicalL2Smoothing D.hG D.hsmooth t.property x).1
  have heq : c • canonicalL2Smoothing t.val x = evaluate F G f.val := by
    apply eq_of_ae_eq_out D.hG (hcont.const_smul c) hf.1.2.1.1 _ hf.2.1
    · refine Filter.EventuallyEq.trans ?_ hf.2.2
      conv_rhs => rw [← hc]
      exact ((Lp.coeFn_smul c _).trans
        ((canonicalL2IntegratedAction_ae_eq D.hG t.val t.integrable x).const_smul c)).symm
    · intro a ha g
      simp only [Pi.smul_apply, canonicalL2Smoothing_mul t.val x a ha]
  rw [canonicalL2Smoothing_eq_rightConvolution D.hG hf.2.1 hf.2.2] at heq
  exact fun g => congrFun heq g

/-- The canonical quotient identification restricts the same function to the norm-one group. -/
theorem RealizesFiniteVector.restrict (hf : RealizesFiniteVector D x f) :
    (canonicalNormOnePullback D.hG x : Q → ℂ) =ᵐ[mQ] normOneRationalRestriction (evaluate F G f.val) := by
  refine (canonicalNormOnePullback_ae D.hG x).trans ?_
  refine ((measurePreserving_canonicalNormOneQuotientHomeomorph F G D.hG).quasiMeasurePreserving.ae_eq_comp
    hf.2.2).trans ?_
  filter_upwards with q
  change evaluate F G f.val ((canonicalNormOneQuotientHomeomorph F G D.hG) q).out =
    evaluate F G f.val q.out.val
  have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F G) q.out = q := Quotient.out_eq q
  conv_lhs => rw [← hq]
  rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]
  exact out_mk_eq hf.2.1 q.out.val

omit [IsAffineHom G.X.hom] in
private theorem exists_level (t : CompactTest F G) :
    ∃ L : OpenSubgroup Hf, IsCompact (L : Set Hf) ∧
      ∀ l ∈ L, ∀ g : H, t.val (ofFinite F G l * g) = t.val g := by
  obtain ⟨U, ho, hu⟩ := t.property.2.2
  obtain ⟨V, hv⟩ := FiniteAdelicGroupPoints.exists_isCompact_openSubgroup F G
  let L : OpenSubgroup Hf := ⟨U, ho⟩
  exact ⟨V ⊓ L, hv.inter_right L.isClosed, fun l hl => hu l hl.2⟩

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν

include hi hν in
/-- A fixed test operator admits only finite orthonormal families of
compact-finite eigenvectors in individual irreducible summands with
uniformly bounded inverse eigenvalues. -/
theorem finite_of_reproducedFiniteVectors
    (hK : IsParabolicIwasawaCompact F G (Standard.parabolicScheme i ν ∅)
      (Standard.parabolicHom i ν ∅) D.K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j D.K)
    (hr : 0 < D.N) {a : ℕ} (atlas : NormOneLieAtlas F G D.hsmooth a)
    (t : CompactTest F G) (B : ℝ) {I : Type} {e : I → E}
    (he : Orthonormal ℂ e) (h : ∀ j, IsReproducedFiniteVector D t B (e j)) : Finite I := by
  let _ := hi.isSplitSubtorus.mono
  obtain ⟨A, -⟩ := relativeRootReflectionExistence F G D.hG T i hi
  have hρ := bijective_restrictToTorus_minimal F G T i ν D.hG hi hν
  obtain ⟨g⟩ := LocalFinitenessGroupDatum.nonempty D.hG hi hν
  have hKs (P : ArthurTruncation.StandardIndex D.hG hi ν) :
      IsIwasawaCompact (Standard.parabolicHom i ν P.roots) D.K :=
    Idempotence.isIwasawaCompact_standard D.hG hi hν hK.isIwasawaCompact
      (fun _ h => (mem_simpleFinset D.hG hi).mp (Finset.mem_powerset.mp P.property h))
  obtain ⟨U, hU, hu⟩ := exists_level t
  obtain ⟨b, hb⟩ := exists_constantTermDimensionBound_of_center D.hsmooth D.hcalc 𝓕
  obtain ⟨R, hR⟩ := exists_uniformGrowthExponent_of_canonicalSmoothing D.hG D.rho
    D.hsmooth D.hcalc hr D.hrho
  apply finite_of_strictOrbitFamily D.hG hi hν A hK.isIwasawaCompact hρ atlas
    D.hcalc hr D.hrho U.toSubgroup g D.hmax hKs hpos U.isOpen hU he
  refine ⟨R, 1, b, b, fun _ => t.val, B, fun _ => t.property, fun j => ?_⟩
  obtain ⟨⟨W, hW, hx⟩, c, hc, hrep⟩ := h j
  obtain ⟨f, hf⟩ := exists_realizesFiniteVector D hW hx
  let φ := evaluate F G f.val
  have heq := hf.reproduce t hrep
  have hsum (x : H) : ∑ _l : Fin 1, c * rightConvolution F G t.val φ x = φ x := by
    simpa using heq x
  have hg := hR f (isCanonicalSmoothing_of_reproduction D.hG hf.2.1 hf.2.2
    (k := 1) (u := fun _ => t.val) (fun _ => t.property) (fun _ => c) hsum)
  have hfix : IsFixedByFiniteSubgroup F G U.toSubgroup f := by
    intro l hl
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun y => ?_)))
    change φ (y * ofFinite F G l) = φ y
    refine (heq _).symm.trans (Eq.trans ?_ (heq y))
    rw [rightConvolution_mul_right, ← map_inv, funext (hu l⁻¹ (U.inv_mem hl))]
  let : IsIso ((𝓕).p (𝓕).top) := (𝓕).isIso_topParabolic
  have hφ := isSquareIntegrableInducedForm_of_isIso (p := (𝓕).p (𝓕).top)
    ((𝓕).isCompatible (𝓕).top).levi D.hG
    ((𝓕).isUnipotentRadical (𝓕).top) D.hmax.1 hf.1
    (fun a ha => hf.2.1 a ((show canonicalSubgroup F G ≤ canonicalRationalSubgroup F G from le_sup_left) ha))
    ((Lp.memLp (e j)).ae_eq hf.2.2)
  exact ⟨⟨f, hfix, hg⟩, fun _ => c, hf.restrict, fun _ => hc, hsum, hφ,
    strictOrbitBound_of_dimension D.hG hi hν g D.hmax hK.isIwasawaCompact D.hrho hφ
      (hb _ (hf.smoothRational D hW hx))⟩

end Langlands.TraceFormula.Ordinary
