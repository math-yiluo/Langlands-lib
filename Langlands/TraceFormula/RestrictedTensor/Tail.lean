import Langlands.TraceFormula.RestrictedTensor.AdelicSplitting
import Langlands.Global.AdelicIwasawaAssembly
import Langlands.Global.CoordinateCompactAssembly
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelesSecondCountable

/-!
# Tail subgroups of the adelic points

Let `G` be an affine group scheme over a number field `F` and fix open subgroups `U v` of
`G(F_v)` at all finite places. For a finite set `Σ` of finite places,

* `tail U Σ` is the subgroup of adelic points whose component at every finite place `v ∉ Σ`
  lies in `U v`;
* `compactTail U Σ` is the subgroup of adelic points with trivial archimedean component,
  trivial components at the places of `Σ`, and component in `U v` at every finite `v ∉ Σ`.

If every `U v` is compact and the family `U`, extended by the full groups at the infinite
places, is uniformly integral, then `compactTail U Σ` is compact (`isCompact_compactTail`) and
the compact tails shrink to the identity: every neighbourhood of `1` contains some
`compactTail U Σ` (`exists_compactTail_subset`).
If `G` is locally of finite type over `F` (so that `G(𝔸_F)` is Polish, by
`Langlands.Global.AdelicGroupPolish`) and every adelic point lies in some `tail U Σ`, a Baire
category argument shows that every `tail U Σ` is open (`isOpen_tail`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.CoordinateCompactAssembly

namespace Langlands.TraceFormula.RestrictedTensor

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))

local notation "Adeles" => AdelicGroupPoints F G

/-- The adelic points whose components at the finite places outside `places` lie in `U`. -/
def tail (places : Finset (Langlands.Global.FinitePlace F)) : Subgroup Adeles where
  carrier := {g | ∀ v, v ∉ places → atPlace F G (.inr v) g ∈ U v}
  one_mem' v _ := by rw [map_one]; exact (U v).one_mem
  mul_mem' ha hb v hv := by rw [map_mul]; exact (U v).mul_mem (ha v hv) (hb v hv)
  inv_mem' ha v hv := by rw [map_inv]; exact (U v).inv_mem (ha v hv)

omit [IsAffine G.X.left] in
theorem mem_tail {places : Finset (Langlands.Global.FinitePlace F)} {g : Adeles} :
    g ∈ tail U places ↔ ∀ v, v ∉ places → atPlace F G (.inr v) g ∈ U v := Iff.rfl

open scoped Classical in
/-- The local subgroups cutting out `compactTail`. -/
def compactTailLocal (places : Finset (Langlands.Global.FinitePlace F)) :
    ∀ i : Place F, Subgroup (PlaceGroupPoints F G i)
  | .inl _ => ⊥
  | .inr v => if v ∈ places then ⊥ else (U v).toSubgroup

/-- The adelic points with trivial archimedean component, trivial components at the places of
`places`, and components in `U v` at all other finite places. -/
def compactTail (places : Finset (Langlands.Global.FinitePlace F)) : Subgroup Adeles :=
  coordinateSubgroup (fun i => (atPlace F G i : Adeles →* PlaceGroupPoints F G i))
    (compactTailLocal U places)

theorem infinite_eq_one_iff (g : Adeles) :
    infinite F G g = 1 ↔ ∀ w : Langlands.Global.InfinitePlace F, atPlace F G (.inl w) g = 1 := by
  constructor
  · intro h w
    change atInfinitePlace F G w g = 1
    rw [atInfinitePlace_eq_atPlace_infinite, h, map_one]
  · intro h
    apply (InfiniteAdelicGroupPoints.completions F G).injective
    funext w
    change InfiniteAdelicGroupPoints.atPlace F G w (infinite F G g) =
      InfiniteAdelicGroupPoints.atPlace F G w 1
    rw [← atInfinitePlace_eq_atPlace_infinite, map_one]
    exact h w

theorem mem_compactTail {places : Finset (Langlands.Global.FinitePlace F)} {g : Adeles} :
    g ∈ compactTail U places ↔ infinite F G g = 1 ∧
      (∀ p ∈ places, atPlace F G (.inr p) g = 1) ∧
      ∀ v, v ∉ places → atPlace F G (.inr v) g ∈ U v := by
  rw [infinite_eq_one_iff]
  constructor
  · intro h
    refine ⟨fun w => Subgroup.mem_bot.mp (h (.inl w)), fun p hp => ?_, fun v hv => ?_⟩
    · have := h (.inr p)
      simp only [compactTailLocal, hp, ↓reduceIte] at this
      exact Subgroup.mem_bot.mp this
    · have := h (.inr v)
      simp only [compactTailLocal, hv, ↓reduceIte] at this
      exact this
  · rintro ⟨hinf, hS, hU⟩ i
    cases i with
    | inl w => exact Subgroup.mem_bot.mpr (hinf w)
    | inr v =>
      change atPlace F G (.inr v) g ∈ compactTailLocal U places (.inr v)
      by_cases hv : v ∈ places
      · simp only [compactTailLocal, hv, ↓reduceIte]
        exact Subgroup.mem_bot.mpr (hS v hv)
      · simp only [compactTailLocal, hv, ↓reduceIte]
        exact hU v hv

theorem compactTail_le_tail (places : Finset (Langlands.Global.FinitePlace F)) :
    compactTail U places ≤ tail U places := fun _ hg => ((mem_compactTail U).mp hg).2.2

theorem compactTail_anti {places places' : Finset (Langlands.Global.FinitePlace F)}
    (h : places ⊆ places') : compactTail U places' ≤ compactTail U places := by
  intro g hg
  obtain ⟨hinf, hS, hU⟩ := (mem_compactTail U).mp hg
  refine (mem_compactTail U).mpr ⟨hinf, fun p hp => hS p (h hp), fun v hv => ?_⟩
  by_cases hv' : v ∈ places'
  · rw [hS v hv']
    exact (U v).one_mem
  · exact hU v hv'

theorem isClosed_compactTail (places : Finset (Langlands.Global.FinitePlace F)) :
    IsClosed (compactTail U places : Set Adeles) := by
  have : (compactTail U places : Set Adeles) =
      ⋂ i : Place F, (atPlace F G i) ⁻¹' (compactTailLocal U places i : Set _) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]
    rfl
  rw [this]
  refine isClosed_iInter fun i => IsClosed.preimage (atPlace F G i).continuous ?_
  cases i with
  | inl w => exact (Subgroup.coe_bot (G := PlaceGroupPoints F G (.inl w))) ▸ isClosed_singleton
  | inr v =>
    by_cases hv : v ∈ places
    · simp only [compactTailLocal, hv, ↓reduceIte, Subgroup.coe_bot]
      exact isClosed_singleton
    · simp only [compactTailLocal, hv, ↓reduceIte]
      exact (U v).isClosed

/-- A uniformly integral family of compact open subgroups gives compact compact tails. -/
theorem isCompact_compactTail (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (places : Finset (Langlands.Global.FinitePlace F)) :
    IsCompact (compactTail U places : Set Adeles) := by
  classical
  have hint' : IsUniformlyIntegral F G (compactTailLocal U places) := by
    refine hint.of_eventuallyEq ?_
    have hfin : ({i : Place F | compactTailLocal U places i ≠
        extendFinite F G (fun v => (U v).toSubgroup) i} : Set (Place F)) ⊆
        Set.range Sum.inl ∪ Sum.inr '' (places : Set _) := by
      intro i hi
      cases i with
      | inl w => exact Or.inl ⟨w, rfl⟩
      | inr v =>
        right
        refine ⟨v, ?_, rfl⟩
        by_contra hv
        have hv' : v ∉ places := hv
        apply hi
        simp only [compactTailLocal, extendFinite, hv', ↓reduceIte]
    have hA : (Set.range (Sum.inl : Langlands.Global.InfinitePlace F → Place F)).Finite :=
      Set.finite_range _
    have hB : ((Sum.inr : Langlands.Global.FinitePlace F → Place F) ''
        (places : Set (Langlands.Global.FinitePlace F))).Finite :=
      places.finite_toSet.image _
    exact Filter.eventually_cofinite.mpr ((hA.union hB).subset hfin)
  refine hint'.compactProductLift.isCompact_coordinateSubgroup
    (fun a b h => ext_atPlace F G h) fun i => ?_
  cases i with
  | inl w => exact (Subgroup.coe_bot (G := PlaceGroupPoints F G (.inl w))) ▸ isCompact_singleton
  | inr v =>
    by_cases hv : v ∈ places
    · simp only [compactTailLocal, hv, ↓reduceIte, Subgroup.coe_bot]
      exact isCompact_singleton
    · simp only [compactTailLocal, hv, ↓reduceIte]
      exact hUc v

/-- For a uniformly integral family of compact open subgroups, the compact tails shrink to the
identity: every neighbourhood of `1` contains `compactTail U places` for some finite set
`places`. -/
theorem exists_compactTail_subset (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    {N : Set Adeles} (hN : N ∈ 𝓝 (1 : Adeles)) :
    ∃ places : Finset (Langlands.Global.FinitePlace F), (compactTail U places : Set Adeles) ⊆ N := by
  classical
  obtain ⟨O, hON, hO, h1O⟩ := mem_nhds_iff.mp hN
  have hdir : Directed (· ⊇ ·) (fun places : Finset (Langlands.Global.FinitePlace F) =>
      (compactTail U places : Set Adeles) \ O) := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact Set.sdiff_subset_sdiff_left (compactTail_anti U Finset.subset_union_left)
    · exact Set.sdiff_subset_sdiff_left (compactTail_anti U Finset.subset_union_right)
  have hempty : (⋂ places : Finset (Langlands.Global.FinitePlace F),
      (compactTail U places : Set Adeles) \ O) = ∅ := by
    ext g
    simp only [Set.mem_iInter, Set.mem_sdiff, SetLike.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_forall]
    by_cases hg : g = 1
    · exact ⟨∅, fun h => h.2 (hg ▸ h1O)⟩
    · have : ∃ i : Place F, atPlace F G i g ≠ 1 := by
        by_contra! hall
        exact hg (ext_atPlace F G fun i => by rw [hall i, map_one])
      obtain ⟨i, hi⟩ := this
      cases i with
      | inl w =>
        refine ⟨∅, fun h => hi ?_⟩
        exact ((infinite_eq_one_iff g).mp ((mem_compactTail U).mp h.1).1) w
      | inr v =>
        exact ⟨{v}, fun h => hi (((mem_compactTail U).mp h.1).2.1 v (Finset.mem_singleton_self v))⟩
  obtain ⟨places, hplaces⟩ := (isCompact_compactTail U hUc hint ∅).elim_directed_family_closed
    (fun places : Finset (Langlands.Global.FinitePlace F) =>
      (compactTail U places : Set Adeles) \ O)
    (fun places => (isClosed_compactTail U places).sdiff hO)
    (by rw [hempty]; exact Set.disjoint_empty _)
    hdir
  refine ⟨places, fun g hg => hON ?_⟩
  by_contra hgO
  have hg0 : g ∈ (compactTail U ∅ : Set Adeles) := compactTail_anti U (Finset.empty_subset _) hg
  exact Set.disjoint_left.mp hplaces hg0 ⟨hg, hgO⟩

theorem isClosed_tail (places : Finset (Langlands.Global.FinitePlace F)) :
    IsClosed (tail U places : Set Adeles) := by
  have : (tail U places : Set Adeles) =
      ⋂ v ∈ ((places : Set (Langlands.Global.FinitePlace F))ᶜ),
        (atPlace F G (.inr v)) ⁻¹' (U v : Set (PlaceGroupPoints F G (.inr v))) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, Set.mem_compl_iff]
    rfl
  rw [this]
  exact isClosed_biInter fun v _ => (U v).isClosed.preimage (atPlace F G (.inr v)).continuous

omit [IsAffine G.X.left] in
theorem tail_mono {places places' : Finset (Langlands.Global.FinitePlace F)}
    (h : places ⊆ places') : tail U places ≤ tail U places' :=
  fun _ hg v hv => hg v fun hv' => hv (h hv')

open scoped Classical in
omit [IsAffine G.X.left] in
/-- Removing a place from the exceptional set of a tail costs one open condition. -/
theorem tail_erase_eq (places : Finset (Langlands.Global.FinitePlace F))
    (q : Langlands.Global.FinitePlace F) :
    (tail U (places.erase q) : Set Adeles) =
      (tail U places : Set Adeles) ∩ (atPlace F G (.inr q)) ⁻¹' (U q : Set _) := by
  classical
  ext g
  simp only [SetLike.mem_coe, mem_tail, Set.mem_inter_iff, Set.mem_preimage,
    Finset.mem_erase, not_and]
  constructor
  · intro h
    refine ⟨fun v hv => h v fun _ => hv, h q fun hq => (hq rfl).elim⟩
  · rintro ⟨h, hq⟩ v hv
    by_cases hvq : v = q
    · subst hvq
      exact hq
    · exact h v fun hvp => hv hvq hvp

/-- For `G` locally of finite type, if every adelic point lies in some tail, every tail is
open. -/
theorem isOpen_tail [LocallyOfFiniteType G.X.hom]
    (hev : ∀ g : Adeles, ∀ᶠ v : Langlands.Global.FinitePlace F in cofinite,
      atPlace F G (.inr v) g ∈ U v)
    (places : Finset (Langlands.Global.FinitePlace F)) :
    IsOpen (tail U places : Set Adeles) := by
  classical
  have : Countable (Langlands.Global.FinitePlace F) := finitePlace_countable F
  have hcover : (⋃ places : Finset (Langlands.Global.FinitePlace F),
      (tail U places : Set Adeles)) = Set.univ := by
    refine Set.eq_univ_of_forall fun g => Set.mem_iUnion.mpr ?_
    obtain hfin := Filter.eventually_cofinite.mp (hev g)
    refine ⟨hfin.toFinset, fun v hv => ?_⟩
    by_contra h
    exact hv (hfin.mem_toFinset.mpr h)
  obtain ⟨places₀, hint⟩ := nonempty_interior_of_iUnion_of_closed
    (fun places => isClosed_tail U places) hcover
  have hopen₀ : IsOpen (tail U places₀ : Set Adeles) :=
    Subgroup.isOpen_of_mem_nhds _ (by
      obtain ⟨x, hx⟩ := hint
      have hmem : (tail U places₀ : Set Adeles) ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
      have hx' : x ∈ tail U places₀ := interior_subset hx
      have := (Homeomorph.mulLeft x⁻¹).isOpenMap.image_mem_nhds hmem
      simp only [Homeomorph.coe_mulLeft, inv_mul_cancel] at this
      refine Filter.mem_of_superset this ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (tail U places₀).mul_mem ((tail U places₀).inv_mem hx') hy)
  have hopen_empty : IsOpen (tail U ∅ : Set Adeles) := by
    have key : ∀ s : Finset (Langlands.Global.FinitePlace F),
        IsOpen (tail U s : Set Adeles) → IsOpen (tail U ∅ : Set Adeles) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact id
      | insert q s hq ih =>
        intro hs
        apply ih
        have he := tail_erase_eq U (insert q s) q
        rw [Finset.erase_insert hq] at he
        rw [he]
        exact hs.inter ((U q).isOpen.preimage (atPlace F G (.inr q)).continuous)
    exact key places₀ hopen₀
  exact Subgroup.isOpen_mono (tail_mono U (Finset.empty_subset places)) hopen_empty

end Langlands.TraceFormula.RestrictedTensor
