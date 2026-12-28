import Langlands.Stabilization.TwistedElliptic.TraceDensityHaar

/-! # Enlarging the exceptional set in a box comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)}
  {T : ∀ p : Place F, Subgroup (PlaceGroupPoints F H p)}

/-- A family of outside measures normalized simultaneously with respect to
fixed one-place measures and a fixed global measure. -/
structure BoxMeasures {S : Subgroup (AdelicGroupPoints F H)} (m : Measure S)
    (dm : ∀ p, Measure (atOnly S p)) where
  closed : IsClosed (S : Set (AdelicGroupPoints F H))
  slice_haar : ∀ p, (dm p).IsHaarMeasure
  away : ∀ s, Measure (outside S s)
  away_haar : ∀ s, (away s).IsHaarMeasure
  formula : ∀ (s : Finset (Place F)) (C : Set (outside S s))
    (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (r : ℝ), (∀ p ∈ s, U p r ⊆ atOnly S p) →
      ((m.map Subtype.val) (box s (Subtype.val '' C) U r)).toReal =
        (away s C).toReal * ∏ p ∈ s, sliceMass dm p (U p r)

theorem IsPlacewise.boxMeasures [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (h : IsPlacewise S T) (hS : IsClosed (S : Set (AdelicGroupPoints F H)))
    (m : Measure S) [m.IsHaarMeasure] (dm : ∀ p, Measure (atOnly S p))
    [hμ : ∀ p, (dm p).IsHaarMeasure] : Nonempty (BoxMeasures m dm) := by
  choose ν hν hbox using fun s => h.exists_box_measure hS s m dm
  exact ⟨⟨hS, hμ, ν, hν, hbox⟩⟩

variable [DecidableEq (Place F)] {s : Finset (Place F)} {p : Place F}

/-- In the outside factor at `s`, insert a subset of the `p`-factor next
to a subset of the outside factor at `insert p s`. -/
def insertSlice (s : Finset (Place F)) (p : Place F) (C : Set (outside S (insert p s)))
    (A : Set (atOnly S p)) : Set (outside S s) :=
  {g | ∃ c ∈ C, ∃ a ∈ A, g.val = c.val * a.val}

variable [IsAffine H.X.left]

private theorem prod_insert_slice (hp : p ∉ s) (f : Place F → AdelicGroupPoints F H)
    (hf : ∀ i ∈ insert p s, f i ∈ atOnly S i) :
    ((insert p s).toList.map f).prod = f p * (s.toList.map f).prod := by
  rw [((Finset.toList_insert hp).map f).prod_eq', List.map_cons, List.prod_cons]
  apply List.pairwise_map.mpr
  apply List.pairwise_of_forall_mem_list
  intro i hi j hj
  by_cases hij : i = j
  · exact hij ▸ Commute.refl _
  have hi' := ((mem_atOnly S i _).mp (hf i (Finset.mem_toList.mp hi))).2
  have hj' := ((mem_atOnly S j _).mp (hf j (Finset.mem_toList.mp hj))).2
  change f i * f j = f j * f i
  apply ext_atPlace F H
  intro q
  rw [map_mul, map_mul]
  by_cases hq : q = i
  · rw [hj' q (hq ▸ hij), mul_one, one_mul]
  · rw [hi' q hq, one_mul, mul_one]

theorem box_insert (hp : p ∉ s) (C : Set (outside S (insert p s)))
    (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (r : ℝ)
    (hU : ∀ i ∈ insert p s, U i r ⊆ atOnly S i) :
    box (insert p s) (Subtype.val '' C) U r =
      box s (Subtype.val '' insertSlice s p C (Subtype.val ⁻¹' U p r)) U r := by
  ext g
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, f, hf, rfl⟩
    have hf' : ∀ i ∈ insert p s, f i ∈ atOnly S i := fun i hi => hU i hi (hf i hi)
    have ha := (mem_atOnly S p _).mp (hf' p (Finset.mem_insert_self _ _))
    have hb := (mem_outside S _ _).mp c.property
    have hm : c.val * f p ∈ outside S s := by
      refine (mem_outside S _ _).mpr ⟨S.mul_mem hb.1 ha.1, fun q hq => ?_⟩
      rw [map_mul, hb.2 q (Finset.mem_insert_of_mem hq), ha.2 q (fun e => hp (e ▸ hq)), one_mul]
    refine ⟨_, ⟨⟨_, hm⟩, ⟨c, hc, ⟨_, hf' p (Finset.mem_insert_self _ _)⟩,
      hf p (Finset.mem_insert_self _ _), rfl⟩, rfl⟩, f,
      fun i hi => hf i (Finset.mem_insert_of_mem hi), ?_⟩
    rw [prod_insert_slice hp f hf', ← mul_assoc]
  · rintro ⟨_, ⟨b, ⟨c, hc, a, ha, hb⟩, rfl⟩, f, hf, rfl⟩
    let k := Function.update f p a.val
    have hk : ∀ i ∈ insert p s, k i ∈ U i r := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [k, Function.update_self] using (show a.val ∈ U _ r from ha)
      · rw [show k i = f i from Function.update_of_ne (fun (e : i = p) => hp (e ▸ hi)) _ _]
        exact hf i hi
    have he : s.toList.map k = s.toList.map f := by
      apply List.map_congr_left
      intro i hi
      exact Function.update_of_ne (fun (e : i = p) => hp (e ▸ Finset.mem_toList.mp hi)) _ _
    refine ⟨_, ⟨c, hc, rfl⟩, k, hk, ?_⟩
    rw [hb, prod_insert_slice hp k (fun i hi => hU i hi (hk i hi)), he,
      show k p = a.val from Function.update_self _ _ _, mul_assoc]

namespace BoxMeasures

variable {m : Measure S} {dm : ∀ p, Measure (atOnly S p)}

/-- Inserting one more place costs precisely its prescribed local mass. -/
theorem away_insert [LocallyOfFiniteType H.X.hom] (b : BoxMeasures m dm)
    (hp : p ∉ s) (C : Set (outside S (insert p s))) (A : Set (atOnly S p)) :
    (b.away s (insertSlice s p C A)).toReal = (b.away (insert p s) C).toReal * (dm p A).toReal := by
  have : ∀ i, (dm i).IsHaarMeasure := b.slice_haar
  have : ∀ i, LocallyCompactSpace (atOnly S i) := fun i => (isClosed_atOnly b.closed i).locallyCompactSpace
  choose K hK hk using fun i => (compact_basis_nhds (1 : atOnly S i)).ex_mem
  let U : Place F → ℝ → Set (AdelicGroupPoints F H) :=
    fun i _ => if i = p then Subtype.val '' A else Subtype.val '' K i
  have hU (i) (_ : i ∈ insert p s) : U i 0 ⊆ atOnly S i := by
    by_cases hi : i = p
    · subst i
      simp only [U, ite_true]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    · simp only [U, ite_eq_right hi]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
  have hA : (Subtype.val : atOnly S p → _) ⁻¹' U p 0 = A := by
    simp only [U, ite_true, Set.preimage_image_eq _ Subtype.val_injective]
  have hpos : 0 < ∏ i ∈ s, sliceMass dm i (U i 0) := by
    apply Finset.prod_pos
    intro i hi
    have hi' : i ≠ p := fun e => hp (e ▸ hi)
    simp only [sliceMass, U, ite_eq_right hi', Set.preimage_image_eq _ Subtype.val_injective]
    exact mass_pos_of_compact_nhds _ (hk i) (hK i)
  have h := b.formula _ C U 0 hU
  rw [box_insert hp C U 0 hU, hA,
    b.formula s _ _ _ (fun i hi => hU i (Finset.mem_insert_of_mem hi)),
    Finset.prod_insert hp, ← mul_assoc] at h
  have h' := mul_right_cancel₀ hpos.ne' h
  rwa [show sliceMass dm p (U p 0) = (dm p A).toReal by rw [sliceMass, hA]] at h'

end BoxMeasures
end Langlands.Stabilization.TwistedElliptic.TraceDensity
