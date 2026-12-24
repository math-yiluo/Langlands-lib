import Langlands.TraceFormula.Ordinary.RationalTorusKernel
import Langlands.TraceFormula.Ordinary.SectionOrbit
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicInducedInnerProductIntegrable

/-! # Finite profiles induced from a rational split torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.Ordinary.SectionProfiles

open TwistedDiscrete TwistedDiscrete.ProperLevi TwistedDiscrete.SelectedTrace

variable {G M : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] {D : InductionData ℚ G}

local notation "N" => normOneSubgroup ℚ M
local notation "A" => AdelicGroupPoints ℚ G
local notation "Af" => FiniteAdelicGroupPoints ℚ G
local notation "K" => D.K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite ℚ G))

/-- The multiplication map on the norm-one part of the Levi and the
ambient maximal compact, in the given embedding. -/
def leviCompactPoint (j : M ⟶ G) (D : InductionData ℚ G) (p : N × D.K) : A :=
  map ℚ M G j p.1.val * p.2.val

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem infinite_map_eq (j : M ⟶ G) {m n : N} (h : m⁻¹ * n ∈ infiniteKernel M) :
    infinite ℚ G (map ℚ M G j m.val) = infinite ℚ G (map ℚ M G j n.val) := by
  have h₀ : infinite ℚ M (m.val⁻¹ * n.val) = 1 := h
  rw [map_mul, map_inv, inv_mul_eq_one] at h₀
  have hi (a : AdelicGroupPoints ℚ M) : infinite ℚ G (map ℚ M G j a) =
      M.affinePointsTarget j (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ)) (infinite ℚ M a) :=
    DFunLike.congr_fun (M.affinePointsTarget_naturality j
      (CommAlgCat.ofHom (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeles ℚ)))) a
  rw [hi, hi, h₀]

variable (J : OpenSubgroup (FiniteAdelicGroupPoints ℚ G))

private theorem same_orbit (j : M ⟶ G) (p q : N × D.K)
    (h₁ : p.1⁻¹ * q.1 ∈ infiniteKernel M)
    (h₂ : finite ℚ G ((leviCompactPoint j D p)⁻¹ * leviCompactPoint j D q) ∈ J) :
    ∃ (k : K) (l : J), leviCompactPoint j D q =
      leviCompactPoint j D p * ofInfinite ℚ G k.val * ofFinite ℚ G l.val := by
  let g := (leviCompactPoint j D p)⁻¹ * leviCompactPoint j D q
  have hk : infinite ℚ G g ∈ K := by
    have hp := ((D.hmax.mem_iff p.2.val).mp p.2.property).1
    have hq := ((D.hmax.mem_iff q.2.val).mp q.2.property).1
    have h : infinite ℚ G g = (infinite ℚ G p.2.val)⁻¹ * infinite ℚ G q.2.val := by
      simp only [g, leviCompactPoint, map_mul (infinite ℚ G), map_inv (infinite ℚ G),
        infinite_map_eq j h₁, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [h, Subgroup.mem_comap]
    change ofInfinite ℚ G _ ∈ D.K
    rw [map_mul, map_inv]
    exact D.K.mul_mem (D.K.inv_mem hp) hq
  refine ⟨⟨_, hk⟩, ⟨_, h₂⟩, ?_⟩
  have he : ofInfinite ℚ G (infinite ℚ G g) * ofFinite ℚ G (finite ℚ G g) = g := by
    apply (split ℚ G).injective
    simp only [split_apply, map_mul (infinite ℚ G), map_mul (finite ℚ G), infinite_ofInfinite,
      infinite_ofFinite, finite_ofInfinite, finite_ofFinite, one_mul, mul_one]
  rw [mul_assoc, he, mul_inv_cancel_left]

/-- Compact norm-one Levi representatives times the full compact are contained
in finitely many translates of the infinite compact times the prescribed level. -/
theorem finite_cover (j : M ⟶ G) (hM : IsSplitTorus M) (hK : IsCompact (D.K : Set A))
    {S : Set (N)} (hS : IsCompact S) :
    ∃ (n : ℕ) (r : Fin n → A), ∀ m ∈ S, ∀ b : D.K, ∃ (i : Fin n) (k : K) (l : J),
      map ℚ M G j m.val * b.val = r i * ofInfinite ℚ G k.val * ofFinite ℚ G l.val := by
  let f := leviCompactPoint j D
  have hf : Continuous f := ((map ℚ M G j).continuous.comp
    (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd)
  let U (p : N × D.K) := {q : N × D.K | p.1⁻¹ * q.1 ∈ infiniteKernel M ∧
    finite ℚ G ((f p)⁻¹ * f q) ∈ J}
  have ho (p : N × D.K) : IsOpen (U p) :=
    ((isOpen_infiniteKernel hM).preimage (continuous_const.mul continuous_fst)).inter
      (J.isOpen.preimage ((finite ℚ G).continuous.comp (continuous_const.mul hf)))
  have : CompactSpace D.K := isCompact_iff_compactSpace.mp hK
  obtain ⟨t, ht⟩ := (hS.prod (isCompact_univ (X := D.K))).elim_finite_subcover U ho
    (fun p _ => Set.mem_iUnion.mpr ⟨p, by simp [U]⟩)
  let e := Fintype.equivFin t
  refine ⟨_, fun i => f (e.symm i).val, ?_⟩
  intro m hm b
  obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.mp (ht (show (m, b) ∈ S ×ˢ Set.univ from ⟨hm, trivial⟩))
  refine ⟨e ⟨p, hp⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact same_orbit J j p (m, b) h.1 h.2

variable [LocallyOfFiniteType M.X.hom] {X : InducingParabolic D M}
    {Γ : Subgroup (AdelicGroupPoints ℚ G)} (R : X.RealizedAction 1 Γ)

local notation "j₀" => X.l ≫ X.p

private theorem section_zero {S : Set (N)}
    (hc : ∀ m : N, ∃ q, rationalNormOne ℚ M q * m ∈ S)
    {h : X.Space} {v : A → ℂ} (hv : X.IsSection h v)
    (hz : ∀ m ∈ S, ∀ b : D.K, v (map ℚ M G (j₀) m.val * b.val) = 0) : h = 0 := by
  apply Subtype.ext
  apply Lp.ext
  refine hv.2.2.2.trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  apply Filter.Eventually.of_forall
  intro p
  change v (map ℚ X.P G X.p (map ℚ M X.P X.l p.2.out) * p.1.val) = 0
  let hM := X.r.isCompatible.levi.isConnectedReductive
  let m := canonicalNormOneProjection hM p.2.out
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hM p.2.out
  obtain ⟨q, hq⟩ := hc m
  have hr : map ℚ M G (j₀) (rational ℚ M q) ∈
      parabolicQuotientSubgroup ℚ X.p X.iU X.l :=
    (le_sup_right : parabolicLeviRationalImage ℚ X.p X.l ≤
      parabolicQuotientSubgroup ℚ X.p X.iU X.l) ⟨q, rfl⟩
  have hzero := hz _ hq p.1
  rw [Subgroup.coe_mul, rationalNormOne_val, map_mul, mul_assoc, hv.2.1 _ hr] at hzero
  rw [ha, map_mul, map_mul, mul_assoc, hv.2.2.1 a.val a.property,
    ← InducedInnerProductIntegrable.map_comp_apply X.l X.p, hzero, mul_zero]

/-- Finite-dimensionality of a fixed profile of the entire induced Hilbert
space for a split torus Levi over `ℚ`. -/
theorem finite_torus (hM : IsSplitTorus M) (hJ : IsCompact (J : Set Af))
    (E : Submodule ℂ (↥(K) → ℂ)) [FiniteDimensional ℂ E] :
    FiniteDimensional ℂ (profileAtLevel (characterTwist R.ρ 1)
      (norm_characterTwist R.right.norm 1) (K) J E) := by
  obtain ⟨S, hS, hc⟩ := hasCompactNormOneRationalCover_of_isSplitTorus ℚ M hM
  obtain ⟨n, r, hr⟩ := finite_cover J (j₀) hM X.hK.isCompact hS
  apply finite_induced R J hJ E r
  intro x hx
  have hv : X.IsSection x.val (R.R.eval x).val := by
    apply (R.model.graph x.val _).mp
    exact ⟨x, rfl, by simp⟩
  apply Subtype.ext
  apply section_zero hc hv
  intro m hm b
  obtain ⟨i, k, l, he⟩ := hr m hm b
  rw [he]
  exact hx i k l

end Langlands.TraceFormula.Ordinary.SectionProfiles
