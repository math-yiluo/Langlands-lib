import Langlands.TraceFormula.RestrictedTensor.LocalProduct
import Langlands.TraceFormula.RestrictedTensor.TailProjection

/-!
# Rank-one endomorphisms and unit tails

* Local part: for a smooth representation `ρ` of a locally profinite group and a compact open
  subgroup `K` with a nonzero fixed vector `u`, there is a right `K`-invariant functional `ψ`
  with `ψ u = 1` (`exists_isRankOneAt`); if `V^K` is a line, `ψ ⊗ u` is the Hecke action of
  the normalized indicator of `K` (`smulRight_eq_heckeAction_of_finrank_eq_one`).
* Adelic part: for an isometric action `π` of `G(𝔸_F)` with continuous orbit maps and local
  representations `ρ p` whose occurrences separate operators, the local operator of the
  normalized indicator of `U q` is the place projection (`localOperator_unit`), and in a
  product of local operators composed with the tail projection, the places carrying the unit
  `e_{U q}` can be removed (`localProd_comp_tailProjection_of_subset`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.RestrictedTensor

universe u uG uE uV

section Local

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] (μv : Measure Gv) [μv.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}

omit [TopologicalSpace Gv] [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv]
  [T2Space Gv] [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] in
/-- An irreducible representation has a nonzero vector. -/
theorem exists_ne_zero_of_isIrreducible (hirr : ρ.IsIrreducible) : ∃ v : V, v ≠ 0 := by
  by_contra! h
  apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  ext v
  simp [h v]

/-- A nonzero vector fixed by a compact open subgroup `K` is the vector of a rank-one
endomorphism `ψ ⊗ u` with `ψ` right `K`-invariant and `ψ u = 1`. -/
theorem exists_isRankOneAt (hρ : IsSmooth ρ) (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv))
    {u : V} (hu : u ∈ fixedVectors ρ K.toSubgroup) (hu0 : u ≠ 0) :
    ∃ ψ : Module.Dual ℂ V, IsRankOneAt ρ K ψ u ∧ ψ u = 1 := by
  have _ := nonarchimedeanGroup_of_locallyProfinite (Gv := Gv)
  let μv : Measure Gv := Measure.haar
  obtain ⟨χ, hχ⟩ : ∃ χ : Module.Dual ℂ V, χ u ≠ 0 := by
    by_contra! h
    exact hu0 ((Module.forall_dual_apply_eq_zero_iff ℂ u).mp h)
  let pr : V →ₗ[ℂ] V := (fixedVectors ρ K.toSubgroup).subtype ∘ₗ
    Hecke.fixedProjection μv ρ hρ K hK
  let ψ : Module.Dual ℂ V := (χ u)⁻¹ • (χ ∘ₗ pr)
  have hpru : pr u = u := by
    change ((Hecke.fixedProjection μv ρ hρ K hK (⟨u, hu⟩ : fixedVectors ρ K.toSubgroup) :
      fixedVectors ρ K.toSubgroup) : V) = u
    rw [Hecke.fixedProjection_fixed]
  refine ⟨ψ, ⟨hu, fun k hk => ?_⟩, ?_⟩
  · ext v
    change (χ u)⁻¹ * χ ((Hecke.fixedProjection μv ρ hρ K hK (ρ k v) : V)) =
      (χ u)⁻¹ * χ ((Hecke.fixedProjection μv ρ hρ K hK v : V))
    rw [Hecke.fixedProjection_apply, Hecke.fixedProjection_apply,
      Hecke.Homomorphism.heckeAction_normalizedIndicator_translate μv ρ hρ K hK hk v]
  · change (χ u)⁻¹ * χ (pr u) = 1
    rw [hpru, inv_mul_cancel₀ hχ]

/-- If a smooth representation has a nonzero vector, there exist a compact open subgroup `K`, a
functional `ψ` and a vector `u` such that `ψ ⊗ u` is `K`-rank-one and `ψ u = 1`. The vector `u`
is quantified existentially. -/
theorem exists_rankOne_of_ne_zero (hρ : IsSmooth ρ) {v : V} (hv : v ≠ 0) :
    ∃ K : OpenSubgroup Gv, IsCompact (K : Set Gv) ∧
      ∃ (ψ : Module.Dual ℂ V) (u : V), IsRankOneAt ρ K ψ u ∧ ψ u = 1 := by
  obtain ⟨K₀, hK₀⟩ := hρ v
  obtain ⟨K, hK, hKK₀⟩ := exists_compact_openSubgroup_subset (Gv := Gv)
    (K₀.isOpen.mem_nhds K₀.one_mem)
  have hvK : v ∈ fixedVectors ρ K.toSubgroup :=
    (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk =>
      (mem_fixedVectors_iff (ρ := ρ)).mp hK₀ k (hKK₀ hk)
  obtain ⟨ψ, hψ, hψv⟩ := exists_isRankOneAt hρ K hK hvK hv
  exact ⟨K, hK, ψ, v, hψ, hψv⟩

omit [T2Space Gv] [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] in
/-- If `K` is compact and `V^K` is a line, a `K`-rank-one endomorphism `ψ ⊗ u` with `ψ u = 1` is the Hecke action
of the normalized indicator of `K`. -/
theorem smulRight_eq_heckeAction_of_finrank_eq_one (hρ : IsSmooth ρ) (K : OpenSubgroup Gv)
    (hK : IsCompact (K : Set Gv)) (hdim : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    {ψ : Module.Dual ℂ V} {u : V} (h : IsRankOneAt ρ K ψ u) (hψu : ψ u = 1) :
    ψ.smulRight u = Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK) := by
  have hu0 : (⟨u, h.1⟩ : fixedVectors ρ K.toSubgroup) ≠ 0 := by
    intro h0
    have : u = 0 := congrArg Subtype.val h0
    rw [this, map_zero] at hψu
    exact zero_ne_one hψu
  ext v
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hu0).mp hdim
    ⟨_, Hecke.heckeAction_normalizedIndicator_mem μv ρ hρ K hK v⟩
  have hc' : c • u = Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK) v :=
    congrArg Subtype.val hc
  have hψv : ψ v = c := by
    rw [← apply_normalizedIndicator_of_rightInvariant μv hρ K hK ψ h.2 v, ← hc', map_smul, hψu,
      smul_eq_mul, mul_one]
  rw [LinearMap.smulRight_apply, hψv, hc']

omit [T2Space Gv] [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] in
/-- The normalized indicator of `K` acts as the identity on the left of a `K`-rank-one
endomorphism. -/
theorem heckeAction_mul_smulRight (hρ : IsSmooth ρ) (K : OpenSubgroup Gv)
    (hK : IsCompact (K : Set Gv)) {ψ : Module.Dual ℂ V} {u : V} (h : IsRankOneAt ρ K ψ u) :
    Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK) * ψ.smulRight u =
      ψ.smulRight u := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul]
  rw [Hecke.heckeAction_normalizedIndicator_of_fixed μv ρ hρ K hK h.1]

omit [T2Space Gv] [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] in
/-- The normalized indicator of `K` acts as the identity on the right of a `K`-rank-one
endomorphism. -/
theorem smulRight_mul_heckeAction (hρ : IsSmooth ρ) (K : OpenSubgroup Gv)
    (hK : IsCompact (K : Set Gv)) {ψ : Module.Dual ℂ V} {u : V} (h : IsRankOneAt ρ K ψ u) :
    ψ.smulRight u * Hecke.heckeAction μv ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μv K hK) =
      ψ.smulRight u := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.smulRight_apply]
  rw [apply_normalizedIndicator_of_rightInvariant μv hρ K hK ψ h.2 v]

omit [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv]
  [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] in
theorem IsRankOneAt.isSmoothFiniteRank {K : OpenSubgroup Gv} (hK : IsCompact (K : Set Gv))
    {ψ : Module.Dual ℂ V} {u : V} (h : IsRankOneAt ρ K ψ u) :
    IsSmoothFiniteRank ρ (ψ.smulRight u) :=
  isSmoothFiniteRank_smulRight K hK h.1 ψ h.2

end Local

section Adelic

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr v))]
  [∀ v : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr v))]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hUc : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {π : AdelicGroupPoints F G →* (E →L[ℂ] E)}

local notation "ιp" => fun p : Langlands.Global.FinitePlace F => ofPlace F G (Sum.inr p)

omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] [CompleteSpace E] in
/-- Orbit maps along the places are continuous. -/
theorem continuous_ofPlace_orbit (hπc : ∀ x, Continuous fun a => π a x) :
    ∀ (p : Langlands.Global.FinitePlace F) (x : E),
      Continuous fun y => π (ofPlace F G (.inr p) y) x :=
  fun _ x => (hπc x).comp (continuous_ofPlace F G _)

omit [LocallyOfFiniteType G.X.hom] [∀ v : Langlands.Global.FinitePlace F,
  MeasurableSpace (PlaceGroupPoints F G (.inr v))] [∀ v : Langlands.Global.FinitePlace F,
  BorelSpace (PlaceGroupPoints F G (.inr v))] [CompleteSpace E] in
/-- The actions at distinct finite places commute. -/
theorem ofPlace_act_comm : ∀ p q : Langlands.Global.FinitePlace F, p ≠ q →
    ∀ (g : PlaceGroupPoints F G (.inr p)) (h : PlaceGroupPoints F G (.inr q)),
      π (ofPlace F G (.inr p) g) ∘L π (ofPlace F G (.inr q) h) =
        π (ofPlace F G (.inr q) h) ∘L π (ofPlace F G (.inr p) g) := by
  intro p q hpq g h
  have hc : Commute (ofPlace F G (.inr p) g) (ofPlace F G (.inr q) h) :=
    IsotypicTrace.ofPlace_mul_comm F G p g ((IsotypicTrace.mem_awaySubgroup F G p).mpr
      (atPlace_ofPlace_of_ne F G _ _ (fun h' => hpq (Sum.inr_injective h')) h))
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul, hc.eq]

variable (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
variable {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsSmooth (ρ p))
  (hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p))

include hsep in
/-- **The unit at a place.** The local operator of the normalized indicator of `U q` is the
projection onto the `U q`-fixed vectors. -/
theorem localOperator_unit (q : Langlands.Global.FinitePlace F) :
    localOperator (μp q) π (ofPlace F G (.inr q)) hπn (continuous_ofPlace_orbit hπc q) (hρ q)
        (Hecke.heckeAction (μp q) (ρ q) (hρ q)
          (Hecke.HeckeAlgebra.normalizedIndicator (μp q) (U q) (hUc q))) =
      placeProjection U π q := by
  rw [placeProjection_eq_heckeOperator U hπn q (μp q) (continuous_ofPlace_orbit hπc q) (hUc q)]
  exact localOperator_integratedAction (μp q) π _ hπn (continuous_ofPlace_orbit hπc q) (hρ q)
    (hsep q) _

open scoped Classical in
include hsep in
/-- **Removing a unit place.** For `q ∉ S` with `z q` the normalized indicator of `U q`, the
product over `insert q S` composed with the tail projection of `insert q S` is the product over
`S` composed with the tail projection of `S`. -/
theorem localProd_insert_comp_tailProjection {S : Finset (Langlands.Global.FinitePlace F)}
    {q : Langlands.Global.FinitePlace F} (hq : q ∉ S) {z : ∀ p, Module.End ℂ (V p)}
    (hz : ∀ p ∈ S, IsHeckeOperator (μp p) (ρ p) (hρ p) (z p))
    (hzq : z q = Hecke.heckeAction (μp q) (ρ q) (hρ q)
      (Hecke.HeckeAlgebra.normalizedIndicator (μp q) (U q) (hUc q))) :
    localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ (insert q S).toList z ∘L
        tailProjection U π (insert q S) =
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ S.toList z ∘L
        tailProjection U π S := by
  have hH : IsHeckeOperator (μp q) (ρ q) (hρ q) (Hecke.heckeAction (μp q) (ρ q) (hρ q)
      (Hecke.HeckeAlgebra.normalizedIndicator (μp q) (U q) (hUc q))) :=
    isHeckeOperator_integratedAction (μp q) (ρ q) (hρ q) _
  have hzS : ∀ p ∈ S.toList, IsHeckeOperator (μp p) (ρ p) (hρ p) (z p) :=
    fun p hp => hz p (Finset.mem_toList.mp hp)
  have hzI : ∀ p ∈ (insert q S).toList, IsHeckeOperator (μp p) (ρ p) (hρ p) (z p) := by
    intro p hp
    rcases Finset.mem_insert.mp (Finset.mem_toList.mp hp) with rfl | hp
    · rw [hzq]
      exact hH
    · exact hz p hp
  have hqS : q ∉ S.toList := fun h => hq (Finset.mem_toList.mp h)
  have hc := localOperator_comp_localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ hsep
    ofPlace_act_comm hqS hH hzS
  rw [localOperator_unit U hUc μp hπn hπc hρ hsep q] at hc
  rw [localProd_perm μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ hsep ofPlace_act_comm
      (Finset.toList_insert hq) (Finset.nodup_toList _) hzI, localProd_cons, hzq,
    localOperator_unit U hUc μp hπn hπc hρ hsep q, hc, ContinuousLinearMap.comp_assoc,
    ← tailProjection_eq_placeProjection_comp U hπn hq]

open scoped Classical in
include hsep in
/-- **Removing unit places.** If `S ⊆ S'` and `z p` is the normalized indicator of `U p` for
`p ∈ S' \ S`, then `localProd S' z ∘ E_{S'} = localProd S z ∘ E_S`. -/
theorem localProd_comp_tailProjection_of_subset {S S' : Finset (Langlands.Global.FinitePlace F)}
    (hSS' : S ⊆ S') {z : ∀ p, Module.End ℂ (V p)}
    (hz : ∀ p ∈ S, IsHeckeOperator (μp p) (ρ p) (hρ p) (z p))
    (hzu : ∀ p ∈ S', p ∉ S → z p = Hecke.heckeAction (μp p) (ρ p) (hρ p)
      (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p))) :
    localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ S'.toList z ∘L
        tailProjection U π S' =
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ S.toList z ∘L
        tailProjection U π S := by
  have key : ∀ T : Finset (Langlands.Global.FinitePlace F), Disjoint S T →
      (∀ p ∈ T, z p = Hecke.heckeAction (μp p) (ρ p) (hρ p)
        (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p))) →
      localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ (S ∪ T).toList z ∘L
          tailProjection U π (S ∪ T) =
        localProd μp π ιp hπn (continuous_ofPlace_orbit hπc) hρ S.toList z ∘L
          tailProjection U π S := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; rw [Finset.union_empty]
    | insert a T ha ih =>
      intro hdisj hT
      have haS : a ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self a T)
      have haST : a ∉ S ∪ T := by
        rw [Finset.mem_union]
        rintro (h | h)
        · exact haS h
        · exact ha h
      have hzST : ∀ p ∈ S ∪ T, IsHeckeOperator (μp p) (ρ p) (hρ p) (z p) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact hz p hp
        · rw [hT p (Finset.mem_insert_of_mem hp)]
          exact isHeckeOperator_integratedAction (μp p) (ρ p) (hρ p) _
      rw [Finset.union_insert, localProd_insert_comp_tailProjection U hUc μp hπn hπc hρ hsep
        haST hzST (hT a (Finset.mem_insert_self a T))]
      exact ih (Finset.disjoint_of_subset_right (Finset.subset_insert a T) hdisj)
        fun p hp => hT p (Finset.mem_insert_of_mem hp)
  have h := key (S' \ S) Finset.disjoint_sdiff fun p hp =>
    hzu p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  rwa [Finset.union_sdiff_of_subset hSS'] at h

end Adelic

end Langlands.TraceFormula.RestrictedTensor
