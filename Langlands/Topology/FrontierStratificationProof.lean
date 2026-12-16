import Langlands.Topology.FrontierStratification
import Mathlib.Order.Minimal

/-!
# Finite frontier stratifications by Noetherian induction

At each step we remove just one relatively open stratum and impose compatibility
with its closure on all subsequent strata.
-/

namespace Langlands.Topology

open Set TopologicalSpace

universe u v

namespace FrontierStratification

variable {X : Type u} [TopologicalSpace X] {P : Set X → Prop}

/-- Requiring each piece meeting a given closed set to lie in it preserves genericity. -/
private theorem withClosedSet (hP : HoldsOnGenericPieces P) {C : Set X} (hC : IsClosed C) :
    HoldsOnGenericPieces (fun s => P s ∧ ((s ∩ C).Nonempty → s ⊆ C)) := by
  intro Z hZ hI
  obtain ⟨U, hU, hZU, h⟩ := hP Z hZ hI
  by_cases hsub : Z ⊆ C
  · exact ⟨U, hU, hZU, fun V hV hVU hZV =>
      ⟨h V hV hVU hZV, fun _ => inter_subset_left.trans hsub⟩⟩
  · refine ⟨U ∩ Cᶜ, hU.inter hC.isOpen_compl,
      hI.2 _ _ hU hC.isOpen_compl hZU (inter_compl_nonempty_iff.mpr hsub), ?_⟩
    intro V hV hVU hZV
    refine ⟨h V hV (hVU.trans inter_subset_left) hZV, ?_⟩
    rintro ⟨x, ⟨_, hx⟩, hxC⟩
    exact ((hVU hx).2 hxC).elim

/-- A nonempty relatively open piece of minimal closure is irreducible. Shrinking
inside that closure gives a relatively open piece satisfying the given property. -/
private theorem goodOpenPiece [NoetherianSpace X] {Y : Set X} (hY : IsClosed Y)
    (hne : Y.Nonempty) (hP : HoldsOnGenericPieces P) :
    ∃ W : Set X, IsOpen W ∧ IsIrreducible (Y ∩ W) ∧ P (Y ∩ W) := by
  obtain ⟨U, ⟨hU, hYU⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun U : Set X => IsOpen U ∧ (Y ∩ U).Nonempty)
    (fun U => Closeds.closure (Y ∩ U)) ⟨univ, isOpen_univ, by simpa using hne⟩
  have hdense (V : Set X) (hV : IsOpen V) (h : ((Y ∩ U) ∩ V).Nonempty) :
      Y ∩ U ⊆ closure ((Y ∩ U) ∩ V) := by
    rw [inter_assoc] at h ⊢
    exact Closeds.closure_le.mp (hmin (j := U ∩ V) ⟨hU.inter hV, h⟩
      (closure_mono (inter_subset_inter_right Y inter_subset_left)))
  have hI : IsIrreducible (Y ∩ U) :=
    ⟨hYU, (isPreirreducible_iff_subset_closure_inter_open _).mpr hdense⟩
  obtain ⟨V, hV, hmeet, h⟩ := hP _ isClosed_closure hI.closure
  have hne' := (closure_inter_open_nonempty_iff hV).mp hmeet
  have heq : Y ∩ (U ∩ V) = closure (Y ∩ U) ∩ (U ∩ V) := by
    exact Subset.antisymm (fun _ hx => ⟨subset_closure ⟨hx.1, hx.2.1⟩, hx.2⟩)
      (inter_subset_inter_left _ (closure_minimal inter_subset_left hY))
  refine ⟨U ∩ V, hU.inter hV, ?_, ?_⟩
  · rw [← inter_assoc, ← isIrreducible_iff_closure]
    have he : closure ((Y ∩ U) ∩ V) = closure (Y ∩ U) :=
      Subset.antisymm (closure_mono inter_subset_left)
        (closure_minimal (hdense V hV hne') isClosed_closure)
    rw [he]
    exact hI.closure
  · rw [heq]
    apply h _ (hU.inter hV) inter_subset_right
    rw [← heq, ← inter_assoc]
    exact hne'

/-- Mutual incidence forces equality. This records both disjointness of distinct
pieces and injectivity of the map taking a piece to its closure. -/
private theorem partitionClosed [NoetherianSpace X] (Y : Closeds X) :
    ∀ P : Set X → Prop, HoldsOnGenericPieces P →
      ∃ F : Set (Set X), F.Finite ∧ ⋃₀ F = (Y : Set X) ∧
        (∀ s ∈ F, IsIrreducible s ∧ IsLocallyClosed s ∧ P s) ∧
        ∀ s ∈ F, ∀ t ∈ F, (s ∩ closure t).Nonempty →
          s ⊆ closure t ∧ ((t ∩ closure s).Nonempty → s = t) := by
  apply wellFounded_lt.induction Y
  intro Z ih P hP
  rcases (Z : Set X).eq_empty_or_nonempty with hZ | hZ
  · exact ⟨∅, finite_empty, by rw [sUnion_empty, hZ], by simp, by simp⟩
  obtain ⟨U, hU, hI, hgood⟩ := goodOpenPiece Z.isClosed hZ hP
  let A := (Z : Set X) ∩ U
  let R : Closeds X := ⟨(Z : Set X) \ U, Z.isClosed.sdiff hU⟩
  have hlt : R < Z := by
    refine lt_of_le_not_ge (show (R : Set X) ⊆ Z from sdiff_subset) ?_
    obtain ⟨x, hxZ, hxU⟩ := hI.nonempty
    exact fun h => (h hxZ).2 hxU
  obtain ⟨F, hfin, hcover, hpieces, hfront⟩ :=
    ih R hlt _ (withClosedSet hP (C := closure A) isClosed_closure)
  have hsep (s : Set X) (hs : s ∈ F) : ¬(A ∩ closure s).Nonempty := by
    have hsub : s ⊆ (R : Set X) := hcover ▸ subset_sUnion_of_mem hs
    rintro ⟨x, hxA, hxs⟩
    exact (closure_minimal hsub R.isClosed hxs).2 hxA.2
  refine ⟨insert A F, hfin.insert A, ?_, ?_, ?_⟩
  · rw [sUnion_insert, hcover]
    exact inter_union_sdiff _ _
  · intro s hs
    rcases mem_insert_iff.mp hs with rfl | hs
    · exact ⟨hI, ⟨U, Z, hU, Z.isClosed, inter_comm _ _⟩, hgood⟩
    · obtain ⟨hi, hl, hp, _⟩ := hpieces s hs
      exact ⟨hi, hl, hp⟩
  · intro s hs t ht hst
    rcases mem_insert_iff.mp hs with rfl | hs <;> rcases mem_insert_iff.mp ht with rfl | ht
    · exact ⟨subset_closure, fun _ => rfl⟩
    · exact (hsep _ ht hst).elim
    · exact ⟨(hpieces s hs).2.2.2 hst, fun hts => (hsep _ hs hts).elim⟩
    · exact hfront _ hs _ ht hst

/-- Order the pieces by inclusion of their closures and label a point by the
unique piece containing it. -/
theorem exists_stratification [NoetherianSpace X] (hP : HoldsOnGenericPieces P) :
    ∃ S : FrontierStratification X, ∀ i, P {x | S.label x = i} := by
  obtain ⟨F, hfin, hcover, hpieces, hfront⟩ := partitionClosed ⊤ P hP
  have hmem (x : X) : ∃ i : F, x ∈ i.val := by
    have hx : x ∈ ⋃₀ F := by
      rw [hcover]
      exact mem_univ x
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
    exact ⟨⟨s, hs⟩, hxs⟩
  choose label hlabel using hmem
  have hfibre (i : F) : {x | label x = i} = i.val := by
    ext x
    change label x = i ↔ x ∈ i.val
    constructor
    · rintro rfl
      exact hlabel x
    · intro hx
      exact Subtype.ext ((hfront _ (label x).property _ i.property
        ⟨x, hlabel x, subset_closure hx⟩).2 ⟨x, hx, subset_closure (hlabel x)⟩)
  have hinj : Function.Injective (fun i : F => closure i.val) := by
    intro i j he
    change closure i.val = closure j.val at he
    have hmeet (s : F) : (s.val ∩ closure s.val).Nonempty :=
      (hpieces _ s.property).1.nonempty.mono (fun _ hx => ⟨hx, subset_closure hx⟩)
    exact Subtype.ext ((hfront _ i.property _ j.property (he ▸ hmeet i)).2 (he.symm ▸ hmeet j))
  refine ⟨{ Index := F
            order := PartialOrder.lift _ hinj
            finite := hfin.to_subtype
            label := label
            irreducible := fun i => by rw [hfibre]; exact (hpieces _ i.property).1
            locallyClosed := fun i => by rw [hfibre]; exact (hpieces _ i.property).2.1
            frontier := ?_ }, ?_⟩
  · intro i
    rw [hfibre]
    ext x
    change x ∈ closure i.val ↔ closure (label x).val ⊆ closure i.val
    exact ⟨fun hx => closure_minimal
      (hfront _ (label x).property _ i.property ⟨x, hlabel x, hx⟩).1 isClosed_closure,
      fun h => h (subset_closure (hlabel x))⟩
  · intro i
    change P {x | label x = i}
    rw [hfibre]
    exact (hpieces _ i.property).2.2

variable (S : FrontierStratification X)

/-- A union of fibres is closed precisely when it contains every specialization
prescribed by the order. -/
theorem isClosed_preimage_iff (L : Set S.Index) :
    IsClosed (S.label ⁻¹' L) ↔ IsLowerSet L := by
  constructor
  · intro h i j hji hi
    have hsub : {x | S.label x = i} ⊆ S.label ⁻¹' L := by
      rintro x (rfl : S.label x = i)
      exact hi
    have hc := closure_minimal hsub h
    rw [S.frontier] at hc
    obtain ⟨x, hx⟩ := (S.irreducible j).nonempty
    change S.label x = j at hx
    rw [← hx] at hji ⊢
    exact hc hji
  · intro h
    have he : S.label ⁻¹' L = ⋃ i ∈ L, closure {x | S.label x = i} := by
      ext x
      simp only [mem_preimage, mem_iUnion, S.frontier, mem_ofPred_eq]
      exact ⟨fun hx => ⟨S.label x, hx, le_rfl⟩, fun ⟨_, hi, hxi⟩ => h hxi hi⟩
    rw [he]
    exact L.toFinite.isClosed_biUnion fun _ _ => isClosed_closure

/-- Both strict and weak sublevel sets come from lower sets. Their difference
is the level set, even for partially ordered values. -/
theorem monotone_loci {I : Type v} [PartialOrder I] {f : S.Index → I}
    (hf : Monotone f) (i : I) :
    IsClosed {x | f (S.label x) ≤ i} ∧ IsLocallyClosed {x | f (S.label x) = i} := by
  have hle : IsClosed {x | f (S.label x) ≤ i} :=
    (S.isClosed_preimage_iff {j | f j ≤ i}).mpr fun _ _ h h' => (hf h).trans h'
  have hlt : IsClosed {x | f (S.label x) < i} :=
    (S.isClosed_preimage_iff {j | f j < i}).mpr fun _ _ h h' => lt_of_le_of_lt (hf h) h'
  refine ⟨hle, _, _, hlt.isOpen_compl, hle, ?_⟩
  ext x
  change f (S.label x) = i ↔ ¬ f (S.label x) < i ∧ f (S.label x) ≤ i
  exact ⟨fun h => ⟨not_lt_of_ge h.ge, h.le⟩, fun ⟨hn, h⟩ =>
    by_contra fun hne => hn (lt_of_le_of_ne h hne)⟩

/-- The fibre of a maximal label is open. On an irreducible space its density
forces this label to be greatest. -/
theorem exists_generic [IrreducibleSpace X] :
    ∃ i, IsTop i ∧ IsOpen {x | S.label x = i} ∧ Dense {x | S.label x = i} := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i, _, hmax⟩ := (finite_univ (α := S.Index)).exists_maximal
    ⟨S.label x, mem_univ _⟩
  have ho : IsOpen {x | S.label x = i} := by
    apply isClosed_compl_iff.mp
    apply (S.isClosed_preimage_iff {j | j ≠ i}).mpr
    intro a b hba ha hbi
    change b = i at hbi
    subst b
    exact ha (le_antisymm (hmax (mem_univ _) hba) hba)
  have hd := ho.dense (S.irreducible i).nonempty
  refine ⟨i, ?_, ho, hd⟩
  intro j
  obtain ⟨y, hy⟩ := (S.irreducible j).nonempty
  have h := hd y
  rw [S.frontier] at h
  rw [← show S.label y = j from hy]
  exact h

end FrontierStratification

/-- Finite stratification by generic pieces and its order-theoretic consequences. -/
theorem frontierStratification : FrontierStratificationStatement.{u, v} := by
  constructor
  · intro X _ _ P hP
    exact FrontierStratification.exists_stratification hP
  · intro X _ S
    exact ⟨S.isClosed_preimage_iff, fun _ _ _ hf => S.monotone_loci hf,
      fun _ => S.exists_generic⟩

end Langlands.Topology
