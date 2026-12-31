import Langlands.Analysis.GramTransfer
import Langlands.TraceFormula.TwistedDiscrete.RelativeTailGram

/-! # One contraction for all proper truncation tails -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical ComplexConjugate InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre
open Langlands.Stabilization.Spectral Langlands.Archimedean
open scoped NNReal

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open ProperLevi

open ContinuousLinearMap

section Transfer

variable {E H I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A realization of the complementary projection on specified rows. The norm
bound also forces the map to vanish on the truncated subspace. -/
def IsComplementTransfer (U : Submodule ℂ E) [CompleteSpace U]
    (e : I → E) (y : I → H) (A : E →L[ℂ] H) : Prop :=
  (∀ z, ‖A z‖ ≤ ‖z - U.starProjection z‖) ∧
  (∀ j, A (e j) = y j) ∧ ∀ j, adjoint A (y j) = e j - U.starProjection (e j)

theorem exists_complementTransfer (U : Submodule ℂ E) [CompleteSpace U]
    (e : I → E) (y : I → H)
    (hg : ∀ j k, ⟪e j, e k - U.starProjection (e k)⟫_ℂ = ⟪y j, y k⟫_ℂ) :
    ∃ A, IsComplementTransfer U e y A := by
  let x := fun i => e i - U.starProjection (e i)
  have hh (j k : I) : ⟪x j, x k⟫_ℂ = ⟪y j, y k⟫_ℂ := by
    rw [← hg, show x j = e j - U.starProjection (e j) from rfl, inner_sub_left,
      U.sub_starProjection_mem_orthogonal (e k) _ (U.starProjection_apply_mem (e j)), sub_zero]
  let A := gramTransfer ℂ x y
  have he (z : E) : A z = A (z - U.starProjection z) := by
    have hz : A (U.starProjection z) = 0 :=
      gramTransfer.zero_of_orthogonal x y fun i =>
        Submodule.starProjection_inner_eq_zero (e i) _ (U.starProjection_apply_mem z)
    rw [map_sub, hz, sub_zero]
  refine ⟨A, fun z => ?_, fun j => ?_, gramTransfer.adjoint_apply hh⟩
  · rw [he z]
    exact gramTransfer.contract x y _
  · rw [he (e j)]
    exact gramTransfer.apply hh j

variable {U : Submodule ℂ E} [CompleteSpace U] {e : I → E} {y : I → H} {A : E →L[ℂ] H}

theorem IsComplementTransfer.contract (h : IsComplementTransfer U e y A) (z : E) : ‖A z‖ ≤ ‖z‖ := by
  apply (h.1 z).trans
  rw [← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

theorem IsComplementTransfer.adjoint_comp (h : IsComplementTransfer U e y A)
    {z : E} (hz : z ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    adjoint A (A z) = z - U.starProjection z := by
  have he : Set.EqOn ((adjoint A).comp A) (ContinuousLinearMap.id ℂ E - U.starProjection : E →L[ℂ] E)
      (Set.range e) := by
    rintro _ ⟨j, rfl⟩
    change adjoint A (A (e j)) = e j - U.starProjection (e j)
    rw [h.2.1, h.2.2]
  exact ContinuousLinearMap.eqOn_closure_span he hz

/-- Conservation of norm on the entire closed span of the prescribed rows. -/
theorem IsComplementTransfer.norm_sq (h : IsComplementTransfer U e y A)
    {z : E} (hz : z ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure) :
    ‖z‖ ^ 2 = ‖U.starProjection z‖ ^ 2 + ‖A z‖ ^ 2 := by
  have hi : ⟪z - U.starProjection z, z - U.starProjection z⟫_ℂ = ⟪A z, A z⟫_ℂ := by
    rw [inner_sub_left, U.sub_starProjection_mem_orthogonal z _ (U.starProjection_apply_mem z),
      sub_zero, ← adjoint_inner_right, h.adjoint_comp hz]
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection z U, Submodule.starProjection_orthogonal_val,
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (z - _), hi, inner_self_eq_norm_sq]


private theorem transfer_sum {J : Type*} [Fintype J] (B : J → Type*)
    [∀ a, NormedAddCommGroup (B a)] [∀ a, InnerProductSpace ℂ (B a)]
    [∀ a, CompleteSpace (B a)] (S : Submodule ℂ E) [CompleteSpace S]
    (x : I → E) (b : ∀ a, I → B a) (w : J → ℝ≥0)
    (hg : ∀ j k, ⟪x j, x k - S.starProjection (x k)⟫_ℂ =
      ∑ a, (w a : ℂ) * ⟪b a j, b a k⟫_ℂ) :
    ∃ A : E →L[ℂ] PiLp 2 B, (∀ z, ‖A z‖ ≤ ‖z - S.starProjection z‖) ∧
      (∀ j, adjoint A (A (x j)) = x j - S.starProjection (x j)) ∧
      ∀ j a, A (x j) a = Real.sqrt (w a) • b a j := by
  let y (j : I) : PiLp 2 B := WithLp.toLp 2 fun a => Real.sqrt (w a) • b a j
  have he (j k : I) : ⟪x j, x k - S.starProjection (x k)⟫_ℂ = ⟪y j, y k⟫_ℂ := by
    rw [hg, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = ⟪Real.sqrt (w a) • b a j, Real.sqrt (w a) • b a k⟫_ℂ
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, smul_smul,
      Real.mul_self_sqrt (w a).coe_nonneg, Complex.real_smul]
  obtain ⟨A, hA⟩ := exists_complementTransfer S x y he
  exact ⟨A, hA.1, fun j => by rw [hA.2.1, hA.2.2],
    fun j a => congrArg (fun v : PiLp 2 B => v a) (hA.2.1 j)⟩

end Transfer

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (𝓓 : InductionData F G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
set_option quotPrecheck false
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
local notation "Δf" => simpleFinset ν 𝓓.hG hi
local notation "C" => FinitePlotSmoothRationalFunctions F G
local notation "Faces" => ↥((Δf).powerset.erase (Δf))
local notation "L²G" => Lp ℂ 2 (canonicalMeasure F G)

/-- Orthogonal direct sum over proper faces, with chamber measure in the outer variable. -/
abbrev RelativeTailSpace (Tp : V T) := PiLp 2 fun B : Faces =>
  Lp (Lp ℂ 2 ((𝓕).leviCompactMeasure ((𝓕).finsetIndex B.val)
    (isIwasawaCompact_familyBot 𝓓.hG hi hν hK))) 2 (relativeTailMeasure 𝓓 hi hν D B.val Tp)

local notation "𝓗" => RelativeTailSpace 𝓓 hi hν D hK

/-- Every row is sent to its continuous proper-face sections, weighted by the
square roots of the splitting constants. -/
def IsRelativeTailContraction (Tp : V T) (w : Finset (characterLattice T) → ℝ≥0)
    (E : Submodule ℂ (L²G)) [CompleteSpace E] (A : (L²G) →L[ℂ] 𝓗 Tp) : Prop :=
  (∀ z, ‖A z‖ ≤ ‖z - E.starProjection z‖) ∧
  ∀ {e : L²G} {f : C} {s : ℝ} {n : ℕ} {Z : Fin n → smoothModel F 𝓓.d}
    {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}, RepresentsEigenrow 𝓓 Z U e s f →
    adjoint A (A e) = e - E.starProjection e ∧
    ∀ B : Faces, ∃ u : RelativeTailFunction 𝓓 hi hν hK B.val,
      IsRelativeTailSection 𝓓 hi hν D hK hρ B.val Tp f u ∧
      ∃ m : MemLp u 2 (relativeTailMeasure 𝓓 hi hν D B.val Tp),
        A e B = Real.sqrt (w B.val) • m.toLp u

theorem IsRelativeTailContraction.transfer {Tp : V T}
    {w : Finset (characterLattice T) → ℝ≥0} {E : Submodule ℂ (L²G)} [CompleteSpace E]
    {A : (L²G) →L[ℂ] 𝓗 Tp} (hA : IsRelativeTailContraction 𝓓 hi hν D hK hρ Tp w E A)
    {I : Type} (e : I → L²G) (he : ∀ j, ∃ (n : ℕ) (Z : Fin n → smoothModel F 𝓓.d)
      (U : OpenSubgroup (FiniteAdelicGroupPoints F G)) (s : ℝ) (f : C),
      RepresentsEigenrow 𝓓 Z U (e j) s f) : IsComplementTransfer E e (A ∘ e) A := by
  exact ⟨hA.1, fun _ => rfl, fun j =>
    (hA.2 (he j).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec).1⟩

/-- A single contraction applies simultaneously to every represented eigenrow,
including rows with different levels, frames and eigenvalues. -/
theorem exists_relativeTailContraction (hs : RelativeTailSplitStatement)
    (h : IsMaximalFaceCompact hi hν 𝓓) :
    ∃ c : ℝ, ∃ w : Finset (characterLattice T) → ℝ≥0, (∀ B, 0 < w B) ∧
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
    ∀ (E : Submodule ℂ (L²G)) [CompleteSpace E], IsCanonicalTruncation 𝓓.hG hi D h.1 hρ Tp E →
    ∃ A, IsRelativeTailContraction 𝓓 hi hν D h.1 hρ Tp w E A := by
  obtain ⟨c, w, hw, hc⟩ := exists_relativeTailGram 𝓓 hi hν D hρ hs h
  refine ⟨c, w, hw, ?_⟩
  intro Tp hTp E _ hE
  let I := {p : (L²G) × C × ℝ // ∃ (n : ℕ) (Z : Fin n → smoothModel F 𝓓.d)
    (U : OpenSubgroup (FiniteAdelicGroupPoints F G)),
    RepresentsEigenrow 𝓓 Z U p.1 p.2.2 p.2.1}
  let e (j : I) := j.val.1
  obtain ⟨u, hu, m, hm⟩ := hc Tp hTp E hE (I := I) (e := e) (f := fun j => j.val.2.1)
    (s := fun j => j.val.2.2) (fun j => j.property)
  obtain ⟨A, hA, hadj, hval⟩ := transfer_sum (fun B : Faces =>
    Lp (Lp ℂ 2 ((𝓕).leviCompactMeasure ((𝓕).finsetIndex B.val)
      (isIwasawaCompact_familyBot 𝓓.hG hi hν h.1))) 2
      (relativeTailMeasure 𝓓 hi hν D B.val Tp)) E e
    (fun B j => (m B j).toLp (u B j)) (fun B => w B.val) hm
  refine ⟨A, hA, ?_⟩
  intro x f s n Z U hf
  let j : I := ⟨(x, f, s), n, Z, U, hf⟩
  exact ⟨hadj j, fun B => ⟨u B j, hu B j, m B j, hval j B⟩⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
