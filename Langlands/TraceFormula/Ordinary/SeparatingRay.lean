import Langlands.TraceFormula.Ordinary.StrictStepExponents
import Mathlib.Topology.Baire.Lemmas

/-! Simultaneous avoidance of mixed exponent kernels in the open chamber. -/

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

/-- In a nonempty open chamber one can avoid countably many proper hyperplanes.
The vector space itself needs no chosen topology. -/
theorem exists_positive_avoiding {W : Type*} [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    {S A : Type*} [Finite S] [Countable A] (r : S → W →ₗ[ℝ] ℝ) (f : A → W →ₗ[ℝ] ℝ)
    (hr : ∃ w, ∀ s, 0 < r s w) (hf : ∀ a, ∃ w, f a w ≠ 0) :
    ∃ v, (∀ s, 0 < r s v) ∧ ∀ a, f a v ≠ 0 := by
  let X := Fin (Module.finrank ℝ W) → ℝ
  let e : X ≃ₗ[ℝ] W := (Module.finBasis ℝ W).equivFun.symm
  let g (a : A) := (f a).comp e.toLinearMap
  let M (a : A) := LinearMap.ker (g a)
  have ho (a : A) : IsOpen ((M a : Set X)ᶜ) :=
    (isClosed_eq (g a).continuous_of_finiteDimensional (continuous_const (y := (0 : ℝ)))).isOpen_compl
  have hd (a : A) : Dense ((M a : Set X)ᶜ) := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra h
    have ht := (M a).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h)
    obtain ⟨w, hw⟩ := hf a
    obtain ⟨x, rfl⟩ := e.surjective w
    exact hw (show x ∈ M a by rw [ht]; exact Submodule.mem_top)
  let U (s : S) : Set X := {x | 0 < r s (e x)}
  have hu : IsOpen (⋂ s, U s) := isOpen_iInter_of_finite fun s =>
    isOpen_lt continuous_const ((r s).comp e.toLinearMap).continuous_of_finiteDimensional
  obtain ⟨w, hw⟩ := hr
  obtain ⟨y, rfl⟩ := e.surjective w
  obtain ⟨x, hx, hx'⟩ := (dense_iInter_of_isOpen ho hd).exists_mem_open hu
    ⟨y, Set.mem_iInter.mpr hw⟩
  exact ⟨e x, Set.mem_iInter.mp hx', Set.mem_iInter.mp hx⟩

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (g : LocalFinitenessGroupDatum i ν)

local notation "Δ" => simpleRelativeRoots i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "pt" => AdelicGroupPoints.map F T.toGrp G i
local notation "height₀" => height hi hK hρ
local notation "expon" => truncatedInnerProductExponent F i ν hG hi hν D

/-- Positive truncation direction for which none of the proper mixed exponents
of a single member produces the unit base. -/
def IsSeparatingRay {I : Type*} {b : ℕ}
    (lam : I → ∀ J : Idx, Fin b → ComplexCharacterParameter F ((𝓕).P J)) (v : V T) : Prop :=
  (∀ β ∈ Δ, 0 < eval T β v) ∧ ∀ j J, J ≠ (𝓕).top → ∀ k l,
    Complex.exp (expon J (lam j J k) (lam j J l) v) ≠ 1

include hK hρ in
/-- A countable family with strict decay at the omitted steps admits a single
separating direction, even when the labels vary with the family member. -/
theorem exists_separatingRay {I : Type*} [Countable I] {b : ℕ}
    (lam : I → ∀ J : Idx, Fin b → ComplexCharacterParameter F ((𝓕).P J))
    (hl : ∀ j J, J ≠ (𝓕).top → ∀ k, StrictStepLabel hG hi hν g J (lam j J k)) :
    ∃ v, IsSeparatingRay hG hi hν D lam v := by
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : Finite Δ := (𝓕).finite_simpleRoots.to_subtype
  have : Finite Idx := (Set.Finite.finite_subsets (𝓕).finite_simpleRoots).to_subtype
  let A := I × {J : Idx // J ≠ (𝓕).top} × Fin b × Fin b
  let f (a : A) : V T →ₗ[ℝ] ℝ := Complex.reLm.comp
    (expon a.2.1.val (lam a.1 a.2.1.val a.2.2.1) (lam a.1 a.2.1.val a.2.2.2))
  have hf (a : A) : ∃ w, f a w ≠ 0 := by
    obtain ⟨j, ⟨J, hJ⟩, k, l⟩ := a
    have hn : J < (𝓕).top := lt_of_le_of_ne ((𝓕).le_top J) hJ
    obtain ⟨α, ha, hα⟩ := Set.not_subset.mp (show ¬ (𝓕).top.val ⊆ J.val from hn.not_ge)
    exact ⟨height₀ (pt (g.t ⟨α, ha⟩)), (StrictStepLabel.mixed_negative hG hi hν D hK hρ g J
      (hl j J hJ k) (hl j J hJ l) ⟨α, ha⟩ hα).ne⟩
  obtain ⟨v, hv, hv'⟩ := exists_positive_avoiding (fun β : Δ => eval T β.val) f
    ⟨(1 : ℝ) ⊗ₜ[ℤ] ν, fun β => cocharacter_simple_pos β.property⟩ hf
  refine ⟨v, fun β hβ => hv ⟨β, hβ⟩, ?_⟩
  intro j J hJ k l he
  apply hv' (j, ⟨J, hJ⟩, k, l)
  have h := congrArg norm he
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h
  exact h

end Langlands.TraceFormula.Ordinary
