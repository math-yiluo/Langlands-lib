import Langlands.TraceFormula.MultiPlace.ProductIntegration
import Langlands.TraceFormula.MultiPlace.UnitaryOccurrence
import Langlands.Representation.Unitary.CompactProductOccurrenceProof
import Langlands.TraceFormula.IsotypicTrace.RestrictAction
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.Global.InfiniteAdelicModularCharacter
import Langlands.Global.AdelicGroupProduct

/-! # Archimedean occurrence from compact adelic convolutions -/

noncomputable section

universe u uE

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Archimedean

namespace Langlands.TraceFormula.MultiPlace
set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "InfPoints" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G

omit [LocallyOfFiniteType G.X.hom] in
/-- The archimedean factor splits from a commuting finite factor. -/
theorem exists_infiniteSplit (g : A) :
    ∃ x c, g = ofInfinite F G x * c ∧ ∀ y, ofInfinite F G y * c = c * ofInfinite F G y := by
  refine ⟨infinite F G g, ofFinite F G (finite F G g), ?_, fun y =>
    (factors_commute F G y (finite F G g)).eq⟩
  rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul, pair_projections]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 1000000 in
/-- An adelic action with compact continuous convolutions has a closed irreducible
archimedean subrepresentation. -/
theorem exists_infiniteOccurrence [Nontrivial E]
    (act : AdelicGroupPoints F G →* (E →L[ℂ] E))
    (hactn : ∀ g x, ‖act g x‖ = ‖x‖)
    (hactc : ∀ x, Continuous fun g => act g x)
    (μInf : Measure InfPoints) [μInf.IsHaarMeasure] (nu : Measure A) [nu.IsHaarMeasure]
    (hcompact : ∀ (f : C_c(A, ℂ)) (hf : Integrable (f : A → ℂ) nu),
      IsCompactOperator (Analysis.integratedIsometricAction nu act hactn
        (fun x => (hactc x).aestronglyMeasurable) f hf)) :
    ∃ W : Submodule ℂ E, W ≠ ⊥ ∧ IsClosed (W : Set E) ∧
      (∀ (g : InfPoints) (x : E), x ∈ W → act (ofInfinite F G g) x ∈ W) ∧
      ∀ Q : Submodule ℂ E, Q ≤ W → IsClosed (Q : Set E) →
        (∀ (g : InfPoints) (x : E), x ∈ Q → act (ofInfinite F G g) x ∈ Q) → Q = ⊥ ∨ Q = W := by
  let : MeasurableSpace Gf := borel Gf
  let : BorelSpace Gf := ⟨rfl⟩
  let D := (split F G).symm
  obtain ⟨nuFin, hnuFin, hmap⟩ := exists_productHaar D μInf nu
  let localAct := act.comp (ofInfinite F G).toMonoidHom
  let finiteAct := act.comp (ofFinite F G).toMonoidHom
  have hlocalActi (g : InfPoints) (x y : E) : inner ℂ (localAct g x) (localAct g y) = inner ℂ x y :=
    (LinearMap.norm_map_iff_inner_map_map (localAct g)).mp (hactn _) x y
  have hfiniteActi (g : Gf) (x y : E) : inner ℂ (finiteAct g x) (finiteAct g y) = inner ℂ x y :=
    (LinearMap.norm_map_iff_inner_map_map (finiteAct g)).mp (hactn _) x y
  have hlocalActc (x : E) : Continuous fun g => localAct g x := (hactc x).comp (ofInfinite F G).continuous
  have hfiniteActc (x : E) : Continuous fun g => finiteAct g x := (hactc x).comp (ofFinite F G).continuous
  apply Analysis.compactProductOccurrence μInf nuFin localAct finiteAct hlocalActi hfiniteActi hlocalActc hfiniteActc
    (fun g h => (factors_commute F G g h).map act)
  intro f hf b hb
  let k (p : InfPoints × Gf) := f p.1 * b p.2
  have hkc : Continuous k := (f.continuous.comp continuous_fst).mul (b.continuous.comp continuous_snd)
  have hks : HasCompactSupport k := by
    refine (f.hasCompactSupport.prod b.hasCompactSupport).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ (isClosed_closure.prod isClosed_closure)
    intro p hp
    have h : f p.1 * b p.2 ≠ 0 := hp
    exact ⟨subset_closure fun h0 => h (by rw [show f p.1 = 0 from h0, zero_mul]),
      subset_closure fun h0 => h (by rw [show b p.2 = 0 from h0, mul_zero])⟩
  let w : C_c(A, ℂ) := ⟨⟨k ∘ D.symm, hkc.comp D.symm.continuous⟩,
    hks.comp_homeomorph D.symm.toHomeomorph⟩
  have hw : Integrable w nu := w.continuous.integrable_of_hasCompactSupport w.hasCompactSupport
  have hwD : (w : A → ℂ) ∘ D = k := by
    funext p
    change k (D.symm (D p)) = k p
    rw [D.symm_apply_apply]
  have hcorrect := integrate_equiv D (μInf.prod nuFin) nu hmap act hactn hactc w
  rw [hwD] at hcorrect
  have hprod := integrate_prod μInf nuFin (act.comp D.toMonoidHom) (fun p => hactn (D p))
    (fun x => (hactc x).comp D.continuous) f b
  have hfinal : integrate nu act hactn (fun x => (hactc x).aestronglyMeasurable) w =
      (integrate μInf localAct (fun x => hactn (ofInfinite F G x))
        (fun x => (hlocalActc x).aestronglyMeasurable) f).comp
      (integrate nuFin finiteAct (fun x => hactn (ofFinite F G x))
        (fun x => (hfiniteActc x).aestronglyMeasurable) b) := hcorrect.trans hprod
  simp only [integrate, hf, hb, hw, ↓reduceDIte] at hfinal
  exact hfinal ▸ hcompact w hw

end Langlands.TraceFormula.MultiPlace
