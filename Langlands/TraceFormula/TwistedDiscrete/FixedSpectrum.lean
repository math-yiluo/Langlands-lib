import Langlands.TraceFormula.TwistedDiscrete.NormOneEigenrow

/-! # Level spectra and simultaneous bounds on orthogonal selections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u v w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  {D W : Submodule ℂ E} [CompleteSpace W] (hW : ∀ g, ∀ y ∈ W, ρ g y ∈ W)
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "H" => AdelicGroupPoints F G

omit [LocallyOfFiniteType G.X.hom] in
include hρ hW in
/-- Projecting a smooth eigenrow onto an invariant subspace preserves the scalar. -/
theorem SmoothEigenrow.starProjection {y : E} {s : ℂ} (h : SmoothEigenrow hs X ρ y s) :
    SmoothEigenrow hs X ρ (W.starProjection y) s := by
  have he (v : E) : twistedOrbit ρ 1 (W.starProjection y) v =
      twistedOrbit ρ 1 y (W.starProjection v) := by
    funext a
    rw [twistedOrbit, twistedOrbit, W.inner_starProjection_left_eq_right,
      starProjection_map_comm ρ hρ hW]
  constructor
  · intro _ _ v
    rw [he]
    exact h.1 _
  · intro v
    rw [he, W.inner_starProjection_left_eq_right]
    exact h.2 _

/-- A discrete spectral resolution on the level-fixed vectors of one ambient
space, with polynomial counting by the dimensions of its eigenspaces. -/
structure FixedSpectrum (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (ρ : Representation ℂ H E) (D : Submodule ℂ E) (K : Subgroup H) where
  directions : ∀ i, NormOneDirection hs (X i)
  block : ℂ → Submodule ℂ E
  mem : ∀ s y, y ∈ block s ↔ y ∈ fixedIn ρ D (K : Set H) ∧ SmoothEigenrow hs X ρ y s
  orthogonal : Pairwise fun s t => block s ⟂ block t
  complete : fixedIn ρ D (K : Set H) ≤ (⨆ s, block s).topologicalClosure
  finite : ∀ s, FiniteDimensional ℂ (block s)
  C : ℝ
  b : ℕ
  counting : SpectralCounting (fun s : ℂ => 1 + ‖s‖)
    (fun s => (Module.finrank ℂ (block s) : ℝ)) C b

namespace FixedSpectrum

variable (P : FixedSpectrum hs X ρ D K) (hle : W ≤ D)

omit [LocallyOfFiniteType G.X.hom] in
include hρ hW hle in
theorem project_mem {s : ℂ} {y : E} (hy : y ∈ P.block s) : W.starProjection y ∈ P.block s := by
  obtain ⟨⟨_, hfix⟩, he⟩ := (P.mem s y).mp hy
  refine (P.mem _ _).mpr ⟨⟨hle (W.starProjection_apply_mem _), fun k hk => ?_⟩,
    he.starProjection hρ hW⟩
  rw [← starProjection_map_comm ρ hρ hW, hfix k hk]

omit [LocallyOfFiniteType G.X.hom] in
include hρ hW hle P in
private theorem orthogonal_fixed {y : W}
    (hy : ∀ s, ∀ x : W, (x : E) ∈ P.block s → inner ℂ y x = 0)
    (v : E) (hv : ∀ k ∈ K, ρ k v = v) : inner ℂ (y : E) v = 0 := by
  have hf : W.starProjection v ∈ fixedIn ρ D (K : Set H) := by
    refine ⟨hle (W.starProjection_apply_mem _), fun k hk => ?_⟩
    rw [← starProjection_map_comm ρ hρ hW, hv k hk]
  have ho : (⨆ s, P.block s).topologicalClosure ≤ (ℂ ∙ (y : E))ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    refine iSup_le (fun s x hx => ?_)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have he := hy s (W.orthogonalProjectionOnto x) (P.project_mem hρ hW hle hx)
    simpa using he
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (ho (P.complete hf))
  rw [← W.inner_starProjection_left_eq_right, W.starProjection_mem_subspace_eq_self y] at h
  exact h

include hρ hW hle P in
/-- Extend the union of orthonormal bases of the block intersections with `W`.
Every extra vector annihilates the full ambient level-fixed space. -/
theorem exists_basis : ∃ (S : Set W) (e : HilbertBasis S ℂ W), ∀ i,
    (∀ v : E, (∀ k ∈ K, ρ k v = v) → inner ℂ (e i : E) v = 0) ∨
    ∃ s : ℂ, s ≠ 0 ∧ (e i : E) ∈ P.block s := by
  classical
  let V := fun s => (P.block s).comap W.subtype
  have hfin (s : ℂ) : FiniteDimensional ℂ (V s) := by
    have := P.finite s
    let L : V s →ₗ[ℂ] P.block s := (W.subtype.comp (V s).subtype).codRestrict _
      (fun x => x.property)
    apply FiniteDimensional.of_injective L
    intro x y h
    have he : (L x : E) = (L y : E) := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)
  have hv : Pairwise fun s t => V s ⟂ V t := by
    intro s t hst
    exact Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy =>
      (P.orthogonal hst).inner_eq (show (x : E) ∈ P.block s from hx) (show (y : E) ∈ P.block t from hy)
  let b := fun s => stdOrthonormalBasis ℂ (V s)
  let Z := Σ s : ℂ, Fin (Module.finrank ℂ (V s))
  let a : Z → W := fun z => (b z.1 z.2 : W)
  have ha : Orthonormal ℂ a := (orthogonalFamily_iff_pairwise.mpr hv).orthonormal_sigma_orthonormal
    (fun s => (b s).orthonormal)
  obtain ⟨S, e, hS, he⟩ := ha.toSubtypeRange.exists_hilbertBasis_extension
  refine ⟨S, e, fun i => ?_⟩
  by_cases hi : e i ∈ Set.range a
  · obtain ⟨⟨s, j⟩, heq⟩ := hi
    have hm : (e i : E) ∈ P.block s := by rw [← heq]; exact (b s j).property
    have h := ((P.mem _ _).mp hm).2
    have hn := h.one_le_re hs X hρ (e.orthonormal.norm_eq_one i)
    exact Or.inr ⟨s, fun hs0 => by norm_num [hs0] at hn, hm⟩
  left
  apply P.orthogonal_fixed hρ hW hle
  intro s x hx
  have hsum := congrArg Subtype.val ((b s).sum_repr' ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
  change (∑ j, _ • (b s j : W)) = x at hsum
  rw [← hsum, inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  let k : S := ⟨a ⟨s, j⟩, hS (Set.mem_range_self _)⟩
  have hk : e k = (b s j : W) := by rw [he]
  have hne : i ≠ k := fun h => hi ⟨⟨s, j⟩, by rw [h, hk]⟩
  rw [inner_smul_right, ← hk, e.orthonormal.2 hne, mul_zero]

omit [LocallyOfFiniteType G.X.hom] in
/-- Orthogonal rows in a finite selection of spectral blocks obey the ambient
count, including multiplicities. The index set need not be countable. -/
theorem count_orthonormal {I : Type*} (e : I → E) (he : Orthonormal ℂ e) (s : I → ℂ)
    (R : ℝ) (hR : 1 ≤ R) (t : Finset I)
    (ht : ∀ i ∈ t, e i ∈ P.block (s i) ∧ ‖s i‖ ≤ R) :
    (t.card : ℝ) ≤ P.C * 2 ^ P.b * R ^ P.b := by
  classical
  have hf (c : ℂ) (u : Finset I) (hu : ∀ i ∈ u, e i ∈ P.block c) :
      (∑ _ ∈ u, (1 : ℝ)) ≤ (Module.finrank ℂ (P.block c) : ℝ) := by
    have := P.finite c
    let f : u → P.block c := fun i => ⟨e i.val, hu _ i.property⟩
    have ho : Orthonormal ℂ f := he.comp (fun i : u => i.val) Subtype.val_injective
    have hd := ho.linearIndependent.fintype_card_le_finrank
    simpa using (Nat.cast_le (α := ℝ)).mpr hd
  calc
    _ = ∑ _ ∈ t, (1 : ℝ) := by simp
    _ ≤ ∑ c ∈ t.image s, (Module.finrank ℂ (P.block c) : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := t.image s)
        (fun i hi => Finset.mem_image_of_mem _ hi)]
      refine Finset.sum_le_sum fun c _ => hf c _ (fun i hi => ?_)
      obtain ⟨hit, rfl⟩ := Finset.mem_filter.mp hi
      exact (ht i hit).1
    _ ≤ P.C * (2 * R) ^ P.b := by
      refine P.counting.count _ (by linarith) _ ?_
      intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
      exact (add_le_add hR (ht i hi).2).trans_eq (two_mul R).symm
    _ = _ := by rw [mul_pow, mul_assoc]

variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] {J : Type w}

include hρ P in
/-- A single spectral resolution suffices for every family of pairwise orthogonal,
closed invariant subspaces of the original space. -/
theorem exists_ellipticRows (B : Datum hG A) (V : J → Submodule ℂ E)
    [∀ j, CompleteSpace (V j)] (hV : ∀ j g, ∀ y ∈ V j, ρ g y ∈ V j)
    (hsub : ∀ j, V j ≤ D) (ho : Pairwise fun i j => V i ⟂ V j) :
    Nonempty (EllipticRows.{u,v,w,v} hs B ρ V K) := by
  classical
  choose S e he using fun j => P.exists_basis hρ (hV j) (hsub j)
  have hv (a : Σ j, S j) : ∃ c : ℂ,
      (c = 0 → ∀ v : E, (∀ k ∈ K, ρ k v = v) → inner ℂ (e a.1 a.2 : E) v = 0) ∧
      (c ≠ 0 → (e a.1 a.2 : E) ∈ P.block c) := by
    rcases he a.1 a.2 with h | ⟨c, hn, hc⟩
    · exact ⟨0, fun _ => h, fun h0 => (h0 rfl).elim⟩
    exact ⟨c, fun h0 => (hn h0).elim, fun _ => hc⟩
  choose s hs0 hmem using hv
  refine ⟨EllipticRows.of_normOne hs X B ρ hρ V K P.directions e s (fun j i => hs0 ⟨j, i⟩)
    (fun j i hn => ((P.mem _ _).mp (hmem ⟨j, i⟩ hn)).2) (P.C * 2 ^ P.b)
    (mul_nonneg P.counting.constant_nonneg (by positivity)) P.b ?_⟩
  have heo : Orthonormal ℂ (fun a : Σ j, S j => (e a.1 a.2 : E)) :=
    (orthogonalFamily_iff_pairwise.mpr ho).orthonormal_sigma_orthonormal
      (fun j => (e j).orthonormal)
  exact fun R hR t ht => P.count_orthonormal _ heo s R hR t (fun i hi =>
    ⟨hmem i (ht i hi).1, (ht i hi).2⟩)

end FixedSpectrum

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
