import Langlands.TraceFormula.TwistedDiscrete.EigenrowDisplacement
import Langlands.TraceFormula.TwistedDiscrete.NormOneSpectrum
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Representation.Unitary.IntegratedKernelLocalApproximation

/-! # Averaging low-energy rows on the canonical automorphic quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ
local notation "Γ" => canonicalRationalSubgroup F G
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- The canonical right action factors through the norm-one projection. -/
theorem canonical_action_projection (g : H) (v : E) : π₀ (normOneEnd hG g) v = π₀ g v := by
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG g
  have hc := canonicalSubgroup_le_center F G a.property
  have hm : a.val ∈ Γ := (le_sup_left : canonicalSubgroup F G ≤ Γ) a.property
  have ht (q : LeftCosetSpace Γ) : LeftCosetSpace.rightTranslate Γ a.val q = q := by
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    rw [LeftCosetSpace.rightTranslate_mk, Subgroup.mem_center_iff.mp hc x]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨a.val, hm⟩ x
  have he (x : E) : π₀ a.val x = x := by
    apply Lp.ext
    refine (coeFn_rationalQuotientL2RightTranslate F G _
      (canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG) a.val x).trans ?_
    exact Filter.Eventually.of_forall fun q => congrArg (x : LeftCosetSpace Γ → ℂ) (ht q)
  change g = a.val * normOneEnd hG g at ha
  conv_rhs => rw [ha, map_mul, Module.End.mul_apply, he]

/-- A product of frame flows with a bound on total time, followed by an
arbitrary element of the specified finite level. -/
def frameBall (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (U : OpenSubgroup Hf) (δ : ℝ) : Set H :=
  {g | ∃ (c : Fin n → ℝ → M), (∀ i, DirectionalFlow hs (X i) (c i)) ∧
    ∃ l : List (Fin n × ℝ), (l.map fun p => |p.2|).sum ≤ δ ∧
    ∃ k ∈ finiteLevel U, g = ofInfinite F G (l.map fun p => c p.1 p.2).prod * k}

/-- Agreement with the right regular representation on the norm-one group.
This allows a unitary central twist of the action. -/
def AgreesOnNormOne (ρ : Representation ℂ H E) : Prop :=
  ∀ g ∈ normOneSubgroup F G, ∀ y, ρ g y = π₀ g y

variable {hG} {ρ : Representation ℂ (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {y : Lp ℂ 2 (canonicalMeasure F G)} {s : ℂ}

theorem Datum.agreesOnNormOne {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] (B : Datum hG A) : AgreesOnNormOne hG B.action := by
  intro g hg x
  rw [Datum.action, characterTwist_apply, B.normOne g hg, Circle.coe_one, one_smul]

/-- The ordinary smoothing operator can be used even when the spectral rows
come from a twisted action. -/
theorem AgreesOnNormOne.frameBall_le (ha : AgreesOnNormOne hG ρ)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hU : IsCompact (U : Set Hf))
    (hy : ‖y‖ = 1) {R : ℝ} (hsR : ‖s‖ ≤ R)
    (h : y ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) ρ U s)
    {δ : ℝ} {g : H} (hg : g ∈ frameBall hs X U δ) :
    ‖π₀ g y - y‖ ≤ Real.sqrt R * δ := by
  obtain ⟨c, hc, l, hl, k, hk, rfl⟩ := hg
  have hnorm : k ∈ normOneSubgroup F G := compactSubgroup_le_normOneSubgroup F G
    (finiteLevel U) (finiteLevel_compact hU) hk
  have hk' : π₀ k y = y := (ha k hnorm y).symm.trans (h.1.2 k hk)
  have he : SmoothEigenrow hs (normOneTangent hs hG ∘ X) ρ y s := h.2
  have hb (p : Fin n × ℝ) : ‖π₀ (ofInfinite F G (c p.1 p.2)) y - y‖ ≤ Real.sqrt R * |p.2| := by
    have hm (a : M) : ρ (ofInfinite F G (normOneInf hG a)) y = π₀ (ofInfinite F G a) y := by
      refine (congrArg (fun g => ρ g y) ((normOneInf_smooth hs hG).2 a).symm).trans ?_
      exact (ha _ (RestrictionSplitCentre.canonicalNormOneProjection hG (ofInfinite F G a)).property y).trans
        (canonical_action_projection hG _ y)
    rw [← hm]
    exact he.displacement hρ hy hsR (i := p.1) ((hc p.1).project hG) p.2
  rw [map_mul, Module.End.mul_apply, hk']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg R))
  clear hl
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, map_one, Module.End.one_apply,
      sub_self, norm_zero, mul_zero, le_refl]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons, mul_add]
    exact (norm_move_mul_le (norm_canonicalL2RightAction hG) y _ _).trans (add_le_add (hb p) ih)

/-- A probability density supported in a frame ball approximates every unit
eigenrow of absolute eigenvalue at most `R` to within `√R δ` in Hilbert norm. -/
theorem AgreesOnNormOne.average_le (ha : AgreesOnNormOne hG ρ)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hU : IsCompact (U : Set Hf))
    (hy : ‖y‖ = 1) {R : ℝ} (hsR : ‖s‖ ≤ R)
    (h : y ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) ρ U s)
    {δ : ℝ} (f : H → ℝ) (hf : Integrable f dg) (hp : ∀ g, 0 ≤ f g) (hm : ∫ g, f g ∂dg = 1)
    (hsupp : Function.support f ⊆ frameBall hs X U δ) :
    ‖canonicalL2IntegratedAction hG (fun g => (f g : ℂ)) hf.ofReal y - y‖ ≤ Real.sqrt R * δ :=
  integratedIsometricAction_sub_le_of_nonnegative dg (canonicalL2BoundedRightAction hG)
    (fun g x => norm_canonicalL2RightAction hG g x)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
    f hf hp hm y _ (fun _ hg => ha.frameBall_le hρ hU hy hsR h (hsupp hg))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
