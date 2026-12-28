import Langlands.TraceFormula.Ordinary.FiniteTypeTruncations
import Langlands.Global.AdelicLocalFinitenessProof
import Langlands.Global.AdelicLocalFinitenessGroupData
import Langlands.Global.AdelicEisensteinSystemDominationReduction
import Langlands.Automorphic.GroupSchemeUniformGrowthFrechetInclusion

/-! Bounded families of convolution and translation equations. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Classical TensorProduct
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis.SeveralComplex

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d r a : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {rho : MatrixRepresentation G (Fin r)}

local notation "Δ" => simpleRelativeRoots i ν
local notation "Q" => NormOneRationalQuotient F G
local notation "mQ" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "P₁" => canonicalNormOnePullback hG

open scoped Manifold
open Langlands.Analysis.Meromorphic

variable (atlas : NormOneLieAtlas F G hs a) (hcalc : AdelicDifferentialCommutator F G hs)
  (hr : 0 < r) (hrho : IsClosedSubgroup rho) (L : Subgroup (FiniteAdelicGroupPoints F G))

local notation "Growth" => fun R => UniformGrowthFrechetSpace F G rho hs hcalc hr hrho R L
local notation "valAt" => fun R => UniformGrowthFrechetSpace.toFun F G rho hs hcalc hr hrho R L
local notation "H" => AdelicGroupPoints F G
local notation "pt" => AdelicGroupPoints.map F T.toGrp G i

variable (g : LocalFinitenessGroupDatum i ν) {I : Type}

/-- A fixed finite list of tests reproduces each growth representative by a bounded
linear combination of convolutions. The constant terms at maximal parabolics satisfy
translation equations with uniformly bounded numbers and sizes of roots. -/
def BoundedTranslationSystem (e : I → E) : Prop :=
  letI := g.isAffine
  letI := g.isClosedImmersion
  ∃ (R : ℝ) (k b : ℕ) (h : Fin k → H → ℂ) (B : ℝ),
    (∀ l, IsAdelicTestFunction F G (h l)) ∧ ∀ j, ∃ (f : Growth R) (w : Fin k → ℂ) (u : Δ → Fin b → ℂ),
      (P₁ (e j) : Q → ℂ) =ᵐ[mQ] normOneRationalRestriction (valAt R f) ∧
      (∀ l, ‖w l‖ ≤ B) ∧ (∀ α l, ‖u α l‖ ≤ B) ∧
      (∀ x, ∑ l, w l * rightConvolution F G (h l) (valAt R f) x = valAt R f x) ∧
      (∀ α, IsTranslationPolynomialSolution (pt (g.t α))
        (∏ l, (Polynomial.X - Polynomial.C (u α l))) (subgroupConstantTerm F (g.u α) (valAt R f))) ∧
      ∀ l x, valAt R f (pt (g.z l) * x) = valAt R f x

section Equations

variable {Y : Type} {k num n : ℕ} (zdim : ℕ) (tests : Fin k → AdelicGroupPoints F G → ℂ)
  (idx : (Fin k ⊕ (Y × Fin num)) ≃ Fin n)

local notation "Ω" => (⊤ : TopologicalSpace.Opens (Fin n → ℂ))

private def equations : LocalFinitenessData F G Y zdim n Ω where
  Idx := Unit
  m := fun _ => k
  h := fun _ => tests
  b := fun _ l s => s.val (idx (.inl l))
  c := fun _ _ => 1
  degree := fun _ => num
  D := fun (α : Y) (s : Ω) =>
    ∏ l : Fin num, (Polynomial.X - Polynomial.C (s.val (idx (Sum.inr (α, l)))))
  centralDegree := fun _ => 1
  centralD := fun _ _ => Polynomial.X - Polynomial.C 1

private theorem coeff_factor (l : Fin n) (j : ℕ) :
    Differentiable ℂ (fun s : Fin n → ℂ => (Polynomial.X - Polynomial.C (s l)).coeff j) := by
  cases j with
  | zero =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero]
    exact (differentiable_const _).sub (differentiable_apply l)
  | succ j =>
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, Nat.succ_ne_zero, ite_false]
    exact differentiable_const _

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem equations_admissible (hh : ∀ l, IsAdelicTestFunction F G (tests l)) :
    (equations zdim tests idx).IsAdmissible := by
  refine ⟨fun _ l => hh l, fun _ l => isHolomorphicOn_opens_of_differentiable
      (differentiable_apply (idx (.inl l))),
    fun _ => isHolomorphicOn_opens_of_differentiable (differentiable_const (1 : ℂ)),
    fun _ => ⟨(), one_ne_zero⟩, fun α s => ?_, fun α j => ?_, fun _ _ => ?_, fun _ _ => ?_⟩
  · simp only [equations]
    refine ⟨Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _, ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
    simp
  · exact isHolomorphicOn_opens_of_differentiable
      (differentiable_coeff_finset_prod Finset.univ
        (fun (l : Fin num) (s : Fin n → ℂ) => Polynomial.X - Polynomial.C (s (idx (.inr (α, l)))))
        (fun l => coeff_factor (idx (.inr (α, l)))) j)
  · exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _, by simp [equations]⟩
  · exact isHolomorphicOn_opens_of_differentiable (differentiable_const _)

end Equations


include hi hν in
/-- The joint parameter of coefficients and roots ranges in a compact ball, and
local finiteness provides the required systems around all points of this ball. -/
theorem BoundedTranslationSystem.finiteType
    (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G)))
    {e : I → E} (hsys : BoundedTranslationSystem hG hcalc hr hrho L g e) :
    ∃ (n : ℕ) (C : Set (⊤ : TopologicalSpace.Opens (Fin n → ℂ)))
      (x : I → (⊤ : TopologicalSpace.Opens (Fin n → ℂ))),
      HasFiniteTypeRepresentatives (s := n) hG hcalc hr hrho L C x e := by
  let _ := g.isAffine
  let _ := g.isClosedImmersion
  obtain ⟨R, k, b, h, B, hh, hf⟩ := hsys
  choose f w u he hw hu hconv hct hz using hf
  have hfin : Set.Finite Δ := (ArthurRelative.finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)
  let _ := hfin.fintype
  let Y := (Fin k ⊕ (↥Δ × Fin b))
  let n := Fintype.card Y
  let idx : Y ≃ Fin n := Fintype.equivFin Y
  let U₀ : TopologicalSpace.Opens (Fin n → ℂ) := ⊤
  let inc : (Fin n → ℂ) → U₀ := fun s => ⟨s, trivial⟩
  let param : I → Y → ℂ := fun j => Sum.elim (w j) (fun l => u j l.1 l.2)
  let x : I → U₀ := fun j => inc (param j ∘ idx.symm)
  have hinc : Continuous inc := continuous_id.subtype_mk _
  refine ⟨n, inc '' (Metric.closedBall 0 (max 0 B)), x,
    (isCompact_closedBall _ _).image hinc, ?_, ?_⟩
  · intro j
    refine ⟨param j ∘ idx.symm, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 B)]
    intro l
    change ‖param j (idx.symm l)‖ ≤ _
    cases idx.symm l with
    | inl i => exact (hw j i).trans (le_max_right _ _)
    | inr p => exact (hu j p.1 p.2).trans (le_max_right _ _)
  intro p _
  let X := equations g.r h idx
  obtain ⟨U, hU, hp, R₀, hR₀⟩ := uniformGrowthLocalFiniteness F G T i ν hG hi hν
    g.Ua g.u g.t g.r g.z g.isLocalFinitenessGroupData rho hr hrho hs hcalc n U₀ X
    (equations_admissible g.r h idx hh) L ho hc p
  let S := max R R₀
  refine ⟨U, S, _, hU, hp, hR₀ S (le_max_right _ _), ?_⟩
  intro j _
  let f' : Growth S := UniformGrowthFrechetSpace.inclusion F G rho hs hcalc hr hrho
    (le_max_left R R₀) (le_refl L) (f j)
  refine ⟨f', ⟨?_, ?_, ?_⟩, he j⟩
  · intro _ y
    change ∑ l, param j (idx.symm (idx (.inl l))) * rightConvolution F G (h l) (valAt R (f j)) y =
      1 * valAt R (f j) y
    simp only [Equiv.symm_apply_apply, one_mul]
    exact hconv j y
  · intro α
    change IsTranslationPolynomialSolution (pt (g.t α))
      (∏ l : Fin b, (Polynomial.X - Polynomial.C (param j (idx.symm (idx (.inr (α, l)))))))
      (subgroupConstantTerm F (g.u α) (valAt R (f j)))
    simp only [Equiv.symm_apply_apply]
    exact hct j α
  · intro l y
    change ∑ q ∈ Finset.range ((Polynomial.X - Polynomial.C (1 : ℂ)).natDegree + 1),
      (Polynomial.X - Polynomial.C (1 : ℂ)).coeff q * valAt R (f j) (pt (g.z l) ^ q * y) = 0
    rw [Polynomial.natDegree_X_sub_C]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one]
    have heq := hz j l y
    dsimp only at heq
    rw [heq]
    simp [Polynomial.coeff_one]

include hK hρ atlas in
/-- Bounded parameters in the translation system and the varying orbit bounds
imply finiteness of an orthonormal family. -/
theorem finite_of_boundedTranslationSystem
    (hmax : IsMaximalCompactSubgroup F G K)
    (hKs : ∀ J : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G)))
    (v : V T) (hv : ∀ β ∈ Δ, 0 < eval T β v) {e : I → E} (he : Orthonormal ℂ e)
    (hdata : VaryingConstantTerms hG hi hν D K hs rho v e)
    (hsys : BoundedTranslationSystem hG hcalc hr hrho L g e) : Finite I := by
  obtain ⟨n, C, x, hf⟩ := BoundedTranslationSystem.finiteType hG hi hν hcalc hr hrho L g ho hc hsys
  exact finite_of_finiteTypeRepresentatives (s := n) hG hi hν D hK hρ atlas hcalc hr hrho L
    hmax hKs hpos ho hc v hv he hdata hf

end Langlands.TraceFormula.Ordinary
