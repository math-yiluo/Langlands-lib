import Langlands.TraceFormula.Ordinary.BoundedTranslationSystem
import Langlands.TraceFormula.Ordinary.MaximalOrbits
import Langlands.Global.AdelicPositiveTorusSplitComponentProof
import Langlands.Global.AdelicLocalFinitenessProductBridge

/-! From decaying constant-term orbits to bounded translation equations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (g : LocalFinitenessGroupDatum fam.i fam.ν)

local notation "H" => AdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "pt" => AdelicGroupPoints.map F fam.T.toGrp G fam.i
local notation "atP" => fun J => AdelicGroupPoints.map F (fam.P J) G (fam.p J)

/-- Each label is strictly smaller in modulus than the half modulus on every
positive step indexed by a simple root omitted from the parabolic. -/
def StrictOrbitBound (J : Idx) (b p : ℕ) (φ : H → ℂ) : Prop :=
  ∃ (lam : Fin b → ComplexCharacterParameter F (fam.P J)) (f : Fin b → H → ℂ),
    (∀ l, fam.HasPolynomialOrbit J (lam l) p (f l)) ∧ fam.constantTerm J φ = ∑ l, f l ∧
    ∀ (α : Δ), α.val ∉ J.val → ∀ x ∈ fam.positiveSplitComponent J,
      atP J x = pt (g.t α) → ∀ l,
        ‖parameterPower F (fam.P J) (lam l) x‖ < ‖fam.halfModulus J x‖

/-- Lift any step corresponding to an omitted root to the positive split component. -/
theorem exists_orbitStep (J : Idx) (α : Δ) (ha : α.val ∉ J.val) :
    ∃ x ∈ fam.positiveSplitComponent J, atP J x = pt (g.t α) := by
  have hg := g.isLocalFinitenessGroupData
  refine positiveTorusSplitComponent F G fam J (g.t α) (hg.2.1 α) ?_
  intro β hβ
  exact hg.2.2.1 α ⟨β, J.property hβ⟩ (fun he => ha ((congrArg Subtype.val he) ▸ hβ))

variable {b p : ℕ} {φ : AdelicGroupPoints F G → ℂ}

/-- Repeat the value of each character `p + 1` times in the list of roots. -/
theorem StrictOrbitBound.translation (J : Idx) (h : StrictOrbitBound fam g J b p φ)
    (α : Δ) (ha : α.val ∉ J.val) (x : fam.positiveSplitComponent J)
    (hx : atP J x = pt (g.t α)) :
    ∃ u : Fin (b * (p + 1)) → ℂ, (∀ l, ‖u l‖ ≤ ‖fam.halfModulus J x‖) ∧
      IsTranslationPolynomialSolution (pt (g.t α)) (∏ l, (Polynomial.X - Polynomial.C (u l)))
        (fam.constantTerm J φ) := by
  obtain ⟨lam, f, hf, hφ, hlt⟩ := h
  let root := fun l => parameterPower F (fam.P J) (lam l) x
  let r := fun q : Fin b × Fin (p + 1) => root q.1
  let e : Fin b × Fin (p + 1) ≃ Fin (b * (p + 1)) := finProdFinEquiv
  refine ⟨r ∘ e.symm, fun l => (hlt α ha x x.property hx (e.symm l).1).le, ?_⟩
  have he : (∏ l, (Polynomial.X - Polynomial.C ((r ∘ e.symm) l))) =
      ∏ l, (Polynomial.X - Polynomial.C (root l)) ^ (p + 1) := by
    rw [← e.prod_comp (fun l => (Polynomial.X - Polynomial.C ((r ∘ e.symm) l))),
      Fintype.prod_prod_type]
    simp [r]
  rw [he, hφ, ← hx]
  exact isTranslationPolynomialSolution_sum_prod Finset.univ _ _ f fun l _ =>
    fam.isTranslationPolynomialSolution_pow_of_polynomialOrbit J (hf l) x

variable {d r : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {rho : MatrixRepresentation G (Fin r)}
  (hcalc : AdelicDifferentialCommutator F G hs) (hr : 0 < r) (hrho : IsClosedSubgroup rho)
  (L : Subgroup (FiniteAdelicGroupPoints F G)) (K : Subgroup (AdelicGroupPoints F G))
  (hK : IsCompact (K : Set (AdelicGroupPoints F G))) {I : Type}

local notation "Q" => NormOneRationalQuotient F G
local notation "mQ" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "P₁" => canonicalNormOnePullback fam.connectedReductive
local notation "Growth" => fun R => UniformGrowthFrechetSpace F G rho hs hcalc hr hrho R L
local notation "valAt" => fun R => UniformGrowthFrechetSpace.toFun F G rho hs hcalc hr hrho R L
local notation "Sq" => IsSquareIntegrableInducedForm K hK rho hs hcalc
  (fam.p fam.top) (fam.iU fam.top) (fam.l fam.top)

/-- Common bounds on the growth, convolution identities and proper constant-term
orbits of square-integrable representatives. The orbit labels may vary freely
subject to strict decay on the fixed steps. -/
def StrictOrbitFamily (e : I → E) : Prop :=
  ∃ (R : ℝ) (k b p : ℕ) (h : Fin k → H → ℂ) (B : ℝ),
    (∀ l, IsAdelicTestFunction F G (h l)) ∧ ∀ j, ∃ (f : Growth R) (w : Fin k → ℂ),
      (P₁ (e j) : Q → ℂ) =ᵐ[mQ] normOneRationalRestriction (valAt R f) ∧
      (∀ l, ‖w l‖ ≤ B) ∧
      (∀ x, ∑ l, w l * rightConvolution F G (h l) (valAt R f) x = valAt R f x) ∧
      Sq (valAt R f) ∧ ∀ J : Idx, J ≠ fam.top → StrictOrbitBound fam g J b p (valAt R f)

theorem centralStep_invariant (hφ : Sq φ) (l : Fin g.r) (x : H) : φ (pt (g.z l) * x) = φ x := by
  have hg := g.isLocalFinitenessGroupData
  obtain ⟨y, hy, heq⟩ := positiveTorusSplitComponent F G fam fam.top (g.z l) (hg.2.2.2.2.2.1 l)
    fun β hβ => hg.2.2.2.2.2.2.1 l ⟨β, hβ⟩
  rw [← heq, fam.positive_mul_of_splitCentre_mul fam.top (x := 0) (f := φ) _ y hy x,
    parameterPower, map_zero, LinearMap.zero_apply, Complex.exp_zero, one_mul]
  intro a ha t
  have he := hφ.2.1 a ha t
  rw [fam.halfModulusParameter_top_eq_zero] at he
  exact he

/-- The half moduli of the finitely many chosen maximal-parabolic steps bound
all roots in the translation system, independently of the family index. -/
theorem StrictOrbitFamily.translationSystem {e : I → E}
    (hf : StrictOrbitFamily fam g hcalc hr hrho L K hK e) :
    BoundedTranslationSystem fam.connectedReductive hcalc hr hrho L g e := by
  let _ := g.isAffine
  let _ := g.isClosedImmersion
  obtain ⟨R, k, b, p, h, B, hh, hf⟩ := hf
  have omitted (α : Δ) : α.val ∉ (omitRoot fam α).val := fun h => h.2 rfl
  choose a ha heq using fun α : Δ => exists_orbitStep fam g (omitRoot fam α) α (omitted α)
  let M : Δ → ℝ := fun α => ‖fam.halfModulus (omitRoot fam α) (a α)‖
  have : Finite Δ := fam.finite_simpleRoots.to_subtype
  obtain ⟨C, hC⟩ := (Set.finite_range M).bddAbove
  refine ⟨R, k, b * (p + 1), h, max B C, hh, ?_⟩
  intro j
  obtain ⟨f, w, hj, hw, hw', hsquare, horb⟩ := hf j
  choose u hu hsol using fun α : Δ =>
    StrictOrbitBound.translation fam g (omitRoot fam α)
      (horb _ (omitRoot_lt_top α).ne) α (omitted α) ⟨a α, ha α⟩ (heq α)
  refine ⟨f, w, u, hj, fun l => (hw l).trans (le_max_left _ _),
    fun α l => (hu α l).trans ((hC (Set.mem_range_self α)).trans (le_max_right _ _)),
    hw', ?_, centralStep_invariant fam g hcalc K hK hsquare⟩
  intro α
  rw [fam.subgroupConstantTerm_eq_constantTerm (g.u α) (omitRoot fam α)
    (g.isLocalFinitenessGroupData.1 α)]
  exact hsol α

end Langlands.TraceFormula.Ordinary
