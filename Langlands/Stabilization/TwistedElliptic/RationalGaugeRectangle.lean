import Langlands.Stabilization.TwistedElliptic.RationalGaugeLocal
import Langlands.Stabilization.TwistedElliptic.StripCovolume
import Langlands.Global.AdelicRestrictedProductTest
import Langlands.Global.Factors.HeckeAdditiveConductors

/-! # Rectangular neighborhoods and the mass identity for gauge levels -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
  {A : GroupScheme (Spec (CommRingCat.of F))} {n d : ℕ}

/-- Taking the product of the projections of a compact neighborhood preserves
compactness because every regular function remains uniformly integral almost everywhere. -/
theorem exists_compact_rectangle (A : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine A.X.left] [LocallyOfFiniteType A.X.hom] :
    ∃ K : Set (AdelicGroupPoints F A), IsCompact K ∧ K ∈ 𝓝 1 ∧
      ∃ U : ∀ p, Set (PlaceGroupPoints F A p), ∀ x, x ∈ K ↔ ∀ p, atPlace F A p x ∈ U p := by
  obtain ⟨C, hC, hc⟩ := (compact_basis_nhds (1 : AdelicGroupPoints F A)).ex_mem
  let U := fun p => atPlace F A p '' C
  refine ⟨{x | ∀ p, atPlace F A p x ∈ U p}, ?_,
    mem_of_superset hC (fun x hx p => ⟨x, hx, rfl⟩), U, fun _ => Iff.rfl⟩
  refine isCompact_setOf_forall_atPlace_mem F A U ?_
    (fun p => hc.image (atPlace F A p).continuous)
  intro a
  have hi := HeckeFunctionalEquation.eventually_integral_on_isCompact
    (hc.image (A.continuous_affinePointEvaluation (CommAlgCat.of F (Adeles F)) a))
  filter_upwards [hi] with v hv
  rintro _ ⟨x, hx, rfl⟩
  rw [atPlace_evaluation, adeleProjection_inr]
  exact hv _ ⟨x, hx, rfl⟩

attribute [local instance] gaugeKernelAdd

/-- Choose a level with a specified strip mass, closed representation and rational basis. -/
theorem exists_gaugeLevel [IsAffineHom A.X.hom] (hA : IsConnectedReductive A) {t : ℝ} (ht : 0 < t)
    (ρ : MatrixRepresentation A (Fin n)) (hρ : IsClosedSubgroup ρ)
    (b : Module.Basis (Fin d) F (Additive (lieKernel A F))) :
    ∃ a : GaugeLevel A d, a.t = t ∧
      (⟨a.n, a.ρ⟩ : Σ k, MatrixRepresentation A (Fin k)) = ⟨n, ρ⟩ := by
  have := hA.smooth
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨K, hc, hK, hr⟩ := exists_compact_rectangle A
  obtain ⟨da, hda, _⟩ := connected_existsUnique_isCovolume hA ht
  have := hda.1
  let e := topInclusion (AdelicGroupPoints F A)
  let m : Measure (⊤ : Subgroup (AdelicGroupPoints F A)) := da.map e
  have hm : m.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ e
  have hmap : m.map Subtype.val = da := by
    rw [show m = da.map e from rfl, Measure.map_map measurable_subtype_coe
      (show Measurable e from e.continuous.measurable)]
    exact Measure.map_id
  obtain ⟨dm, hs, hg⟩ := exists_gauge_slices hA ρ hρ b
  exact ⟨⟨hA, n, ρ, hρ, _, ⟨b, rfl⟩, K, hc, hK, hr, m, hm, t, hmap.symm ▸ hda,
    dm, hs, hg⟩, rfl, rfl⟩

namespace GaugeLevel

variable (a : GaugeLevel A d)

theorem mass_pos : 0 < ((a.m.map Subtype.val) a.K).toReal := by
  have := a.strip.1
  exact mass_pos_of_compact_nhds _ a.compact a.nhds

theorem sliceMass_pos (p : Place F) : 0 < sliceMass a.dm p a.K := by
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := a.slice p
  exact mass_pos_of_compact_nhds _
    ((isClosed_atOnly (S := ⊤) isClosed_univ p).isClosedEmbedding_subtypeVal.isCompact_preimage
      a.compact) (x := 1) (continuous_subtype_val.continuousAt.preimage_mem_nhds a.nhds)

theorem volume_pos (s : Finset (Place F)) : 0 < a.volume s :=
  div_pos (mul_pos a.strip.2.1 (Finset.prod_pos fun p _ => a.sliceMass_pos p)) a.mass_pos

/-- A rectangle can be split at any place outside the given finite set. -/
theorem insertSlice_rectangle [DecidableEq (Place F)] {s : Finset (Place F)}
    {p : Place F} (hp : p ∉ s) :
    insertSlice (S := ⊤) s p (Subtype.val ⁻¹' a.K) (Subtype.val ⁻¹' a.K) =
      Subtype.val ⁻¹' a.K := by
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨U, hU⟩ := a.rectangle
  have h1 (q : Place F) : 1 ∈ U q := by
    simpa only [map_one] using (hU 1).mp (mem_of_mem_nhds a.nhds) q
  ext x
  change _ ↔ x.val ∈ a.K
  rw [hU]
  constructor
  · rintro ⟨c, hc, y, hy, hxy⟩ q
    rw [hxy, map_mul]
    by_cases eq : q = p
    · subst q
      rw [((mem_outside _ _ _).mp c.property).2 p (Finset.mem_insert_self _ _), one_mul]
      exact (hU _).mp hy p
    · rw [((mem_atOnly _ _ _).mp y.property).2 q eq, mul_one]
      exact (hU _).mp hc q
  · intro hx
    let y := ofPlace F A p (atPlace F A p x.val)
    have hy (q : Place F) (hq : q ≠ p) : atPlace F A q y = 1 :=
      atPlace_ofPlace_of_ne F A p q hq _
    have hyp : atPlace F A p y = atPlace F A p x.val := atPlace_ofPlace_same F A p _
    have hc : x.val * y⁻¹ ∈ outside ⊤ (insert p s) := by
      refine (mem_outside _ _ _).mpr ⟨Subgroup.mem_top _, ?_⟩
      intro q hq
      rw [map_mul, map_inv]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [hyp, mul_inv_cancel]
      · rw [hy q (ne_of_mem_of_not_mem hq hp), ((mem_outside _ _ _).mp x.property).2 q hq,
          inv_one, one_mul]
    refine ⟨⟨_, hc⟩, (hU (x.val * y⁻¹)).mpr ?_,
      ⟨y, (mem_atOnly _ _ _).mpr ⟨Subgroup.mem_top _, hy⟩⟩, (hU y).mpr ?_,
      (inv_mul_cancel_right x.val y).symm⟩
    · intro q
      rw [map_mul, map_inv]
      by_cases eq : q = p
      · subst q
        rw [hyp, mul_inv_cancel]
        exact h1 p
      · rw [hy q eq, inv_one, mul_one]
        exact hx q
    · intro q
      by_cases eq : q = p
      · subst q
        rw [hyp]
        exact hx p
      · rw [hy q eq]
        exact h1 q

/-- The rectangle's adelic mass is the product of the outside mass and
all the local masses in the given finite set. -/
theorem mass_eq_away_mul_prod {dm : ∀ p, Measure (atOnly (⊤ : Subgroup (AdelicGroupPoints F A)) p)}
    (b : BoxMeasures a.m dm) (s : Finset (Place F)) :
    ((a.m.map Subtype.val) a.K).toReal = (b.away s (Subtype.val ⁻¹' a.K)).toReal *
      ∏ p ∈ s, sliceMass dm p a.K := by
  classical
  have := a.reductive.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have := a.reductive.smooth
  induction s using Finset.induction_on with
  | empty =>
    let C := (Subtype.val : outside (⊤ : Subgroup (AdelicGroupPoints F A)) ∅ → _) ⁻¹' a.K
    have he : box (∅ : Finset (Place F)) (Subtype.val '' C) (fun _ _ => ∅) 0 = a.K := by
      ext g
      simp [box, C, mem_outside]
    have hf := b.formula ∅ C (fun _ _ => ∅) 0 (by simp)
    rw [he] at hf
    simpa only [Finset.prod_empty] using hf
  | @insert p s hp ih =>
    have hi := b.away_insert hp (Subtype.val ⁻¹' a.K) (Subtype.val ⁻¹' a.K)
    rw [a.insertSlice_rectangle hp] at hi
    rw [ih, hi, Finset.prod_insert hp, mul_assoc]
    rfl

end GaugeLevel

end Langlands.Stabilization.TwistedElliptic.TraceDensity
