import Langlands.Stabilization.TwistedElliptic.ProjectionOutsideSlice
import Langlands.Global.AdelicRestrictedProductTest

/-! # Projection slices outside growing sets of places -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F] [NumberField F]
  {G K B H : GroupScheme (Spec (CommRingCat.of F))}

section Compact

variable [IsAffine G.X.left]

local notation "B₀" => AdelicGroupPoints F G

-- Universe-polymorphic variant of Ordinary.Spectral.isCompact_coordinateHull.
private def coordinateHull (C : Set B₀) : Set B₀ :=
  {y | ∀ i, atPlace F G i y ∈ atPlace F G i '' C}

private theorem isCompact_coordinateHull {C : Set B₀} (hc : IsCompact C) :
    IsCompact (coordinateHull C) := by
  classical
  refine isCompact_setOf_forall_atPlace_mem F G (fun i => atPlace F G i '' C) ?_
    (fun i => hc.image (atPlace F G i).continuous)
  intro a
  let ev : B₀ → FiniteAdeleRing (𝓞 F) F := fun x =>
    (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) x a).2
  have he : Continuous ev := continuous_snd.comp
    (G.continuous_affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) a)
  let N (S : Finset (FinitePlace F)) :=
    ev ⁻¹' {x | ∀ v, v ∉ S → x.1 v ∈ v.adicCompletionIntegers F}
  have ho : ∀ S, IsOpen (N S) := fun S =>
    (RestrictedProduct.isOpen_forall_imp_mem
      (fun v => Valued.isOpen_valuationSubring (FiniteCompletion F v))).preimage he
  have hcov : C ⊆ ⋃ S, N S := by
    intro x _
    have hs := (ev x).2
    rw [eventually_cofinite] at hs
    refine Set.mem_iUnion.mpr ⟨hs.toFinset, fun v hv => ?_⟩
    exact of_not_not fun hn => hv (hs.mem_toFinset.mpr hn)
  have hdir : Directed (· ⊆ ·) N := fun S T =>
    ⟨S ∪ T, fun _ hx v hv => hx v fun h => hv (Finset.mem_union_left _ h),
      fun _ hx v hv => hx v fun h => hv (Finset.mem_union_right _ h)⟩
  obtain ⟨S, hS⟩ := hc.elim_directed_cover N ho hcov hdir
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv k hk
  obtain ⟨x, hx, rfl⟩ := hk
  rw [atPlace_evaluation, adeleProjection_inr]
  exact hS hx v hv

/-- On a compact set, being trivial on enough places implies membership in
any given identity neighborhood. -/
theorem eventually_away_mem_nhds {C U : Set B₀} (hc : IsCompact C) (hu : U ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ x ∈ C, x ∈ awayKernel F G s → x ∈ U := by
  classical
  let O (v : Place F) := {x : B₀ | atPlace F G v x ≠ 1}
  have ho (v : Place F) : IsOpen (O v) :=
    (isClosed_eq (atPlace F G v).continuous continuous_const).isOpen_compl
  have hcov : C \ interior U ⊆ ⋃ v, O v := by
    intro x hx
    by_contra hn
    have he : x = 1 := by
      apply ext_atPlace F G
      intro v
      rw [map_one]
      exact Classical.byContradiction fun h => hn (Set.mem_iUnion.mpr ⟨v, h⟩)
    exact hx.2 (he.symm ▸ mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨t, ht⟩ := (hc.diff isOpen_interior).elim_finite_subcover O ho hcov
  filter_upwards [eventually_ge_atTop t] with s hts x hx hxs
  apply interior_subset
  by_contra hn
  obtain ⟨v, hv, hne⟩ := Set.mem_iUnion₂.mp (ht ⟨hx, hn⟩)
  exact hne (hxs v (hts hv))

private theorem eventually_project_mem_nhds {C U : Set B₀} (hc : IsCompact C) (hu : U ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ x ∈ C,
      ((finiteSetDecomposition F G s).symm x).2.val ∈ U := by
  filter_upwards [eventually_away_mem_nhds (isCompact_coordinateHull (hc.insert 1)) hu]
    with s hs x hx
  apply hs _ _ ((finiteSetDecomposition F G s).symm x).2.property
  intro i
  by_cases hi : i ∈ s
  · exact ⟨1, Set.mem_insert _ _, (map_one _).trans
      (((finiteSetDecomposition F G s).symm x).2.property i hi).symm⟩
  · exact ⟨x, Set.mem_insert_of_mem _ hx,
      (atPlace_finiteSetDecomposition_symm_snd_of_not_mem F G s x hi).symm⟩

end Compact

/-- The part of an ambient identity neighborhood in the outside subgroup,
viewed in the full outside factor. -/
def awayCut (S : Subgroup (AdelicGroupPoints F B)) (U : Set (AdelicGroupPoints F B))
    (s : Finset (Place F)) : Set (awayKernel F B s) := {x | x.val ∈ S ∧ x.val ∈ U}

variable {S : Subgroup (AdelicGroupPoints F B)} {T : Subgroup (AdelicGroupPoints F H)}
  {U : Set (AdelicGroupPoints F B)} {V : Set (AdelicGroupPoints F H)}
  {W : Set (AdelicGroupPoints F K)} {s : Finset (Place F)}

theorem awaySet_cut : awaySet ((Subtype.val : outside S s → _) ⁻¹' U) = awayCut S U s := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    change x.val ∈ S ∧ x.val ∈ U
    exact he ▸ And.intro ((mem_outside _ _ _).mp y.property).1 (show y.val ∈ U from hy)
  · rintro ⟨h, hu⟩
    exact ⟨⟨_, (mem_outside _ _ _).mpr ⟨h, x.property⟩⟩, hu, rfl⟩

theorem awayCut_preimage (i : B ⟶ H) :
    awayKernelMap F s i ⁻¹' awayCut (adelicImage i) V s =
      awayCut ⊤ (AdelicGroupPoints.map F B H i ⁻¹' V) s := by
  ext x
  exact ⟨fun h => ⟨Subgroup.mem_top _, h.2⟩, fun h => ⟨⟨x.val, rfl⟩, h.2⟩⟩

variable [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left]

theorem eventually_awayCut_subgroup (hU : IsCompact U) (hu : U ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop, ∃ D : Subgroup (awayKernel F B s),
      (D : Set (awayKernel F B s)) = awayCut S U s := by
  filter_upwards [eventually_away_mem_nhds (hU.mul hU) hu,
    eventually_away_mem_nhds hU.inv hu] with s hm hi
  refine ⟨{ carrier := awayCut S U s
            one_mem' := ⟨S.one_mem, mem_of_mem_nhds hu⟩
            mul_mem' := ?_
            inv_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    exact ⟨S.mul_mem hx.1 hy.1, hm _ ⟨x.val, hx.2, y.val, hy.2, rfl⟩ (x * y).property⟩
  · intro x hx
    exact ⟨S.inv_mem hx.1, hi _ (Set.inv_mem_inv.mpr hx.2) (x⁻¹).property⟩

theorem eventually_awayCut_image (π : B ⟶ H)
    (hp : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom)
    (ho : IsOpenMap (AdelicGroupPoints.map F B H π)) (hU : IsCompact U) (hu : U ∈ 𝓝 1)
    (hV : IsCompact V) (hv : V ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop, awayKernelMap F s π '' awayCut S U s = awayCut T V s := by
  let p := AdelicGroupPoints.map F B H π
  have hpu : p '' U ∈ 𝓝 1 := map_one p ▸ ho.image_mem_nhds hu
  filter_upwards [eventually_away_mem_nhds (hU.image p.continuous) hv,
    eventually_away_mem_nhds hV hpu, eventually_project_mem_nhds hU hu] with s hs ht ha
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hp.le hx.1, hs _ ⟨x.val, hx.2, rfl⟩ (awayKernelMap F s π x).property⟩
  · rintro ⟨hy, hyV⟩
    obtain ⟨x, hx, he⟩ := ht _ hyV y.property
    let a := ((finiteSetDecomposition F B s).symm x).2
    have he' : p a.val = y.val := by
      apply ext_atPlace F H
      intro i
      by_cases hi : i ∈ s
      · exact (map_mem_awayKernel F s π a.property i hi).trans (y.property i hi).symm
      · rw [← he, show p = AdelicGroupPoints.map F B H π from rfl,
          atPlace_map, atPlace_map, show a.val = ((finiteSetDecomposition F B s).symm x).2.val from rfl,
          atPlace_finiteSetDecomposition_symm_snd_of_not_mem F B s x hi]
    exact ⟨a, ⟨hp.ge (show p a.val ∈ T from he'.symm ▸ hy), ha x hx⟩, Subtype.ext he'⟩

omit [IsAffine B.X.left] in
theorem eventually_awayCut_kernel (k : K ⟶ B)
    (hk : Topology.IsClosedEmbedding (AdelicGroupPoints.map F K B k))
    (hS : ∀ u, AdelicGroupPoints.map F K B k u ∈ S)
    (hU : IsCompact U) (hu : U ∈ 𝓝 1) (hW : IsCompact W) (hw : W ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop, awayKernelMap F s k ⁻¹' awayCut S U s = Subtype.val ⁻¹' W := by
  let i := AdelicGroupPoints.map F K B k
  have hi : i ⁻¹' U ∈ 𝓝 1 := i.continuous.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (i 1) by rwa [map_one])
  filter_upwards [eventually_away_mem_nhds (hk.isCompact_preimage hU) hw,
    eventually_away_mem_nhds hW hi] with s hs ht
  ext x
  exact ⟨fun h => hs _ h.2 x.property, fun h => ⟨hS _, ht _ h x.property⟩⟩

/-- Any three fixed compact identity neighborhoods give exact outside slices
once sufficiently many places are removed. -/
theorem eventually_hasSlice_cut (k : K ⟶ B) (π : B ⟶ H)
    (hk : Topology.IsClosedEmbedding (AdelicGroupPoints.map F K B k))
    (hS : ∀ u, AdelicGroupPoints.map F K B k u ∈ S)
    (hp : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom)
    (ho : IsOpenMap (AdelicGroupPoints.map F B H π))
    (hU : IsCompact U) (hu : U ∈ 𝓝 1) (hV : IsCompact V) (hv : V ∈ 𝓝 1)
    (hW : IsCompact W) (hw : W ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop,
      HasSlice (awayKernelMap F s k) (awayKernelMap F s π)
        (awayCut S U s) (awayCut T V s) (Subtype.val ⁻¹' W) := by
  filter_upwards [eventually_awayCut_subgroup (S := S) hU hu,
    eventually_awayCut_image π hp ho hU hu hV hv,
    eventually_awayCut_kernel k hk hS hU hu hW hw] with s hd he hi
  obtain ⟨D, hD⟩ := hd
  rw [← he, ← hi, ← hD]
  exact hasSlice_subgroup _ _ D

/-- Apply the slice identity to compact cuts on the ambient spaces of two
closed subgroup presentations. -/
theorem eventually_hasSlice_image {P Q : GroupScheme (Spec (CommRingCat.of F))}
    (k : K ⟶ B) (π : B ⟶ H) (i : B ⟶ P) (j : H ⟶ Q)
    (hk : IsClosedEmbedding (AdelicGroupPoints.map F K B k))
    (ho : IsOpenMap (AdelicGroupPoints.map F B H π))
    (hi : IsClosedEmbedding (AdelicGroupPoints.map F B P i))
    (hj : IsClosedEmbedding (AdelicGroupPoints.map F H Q j))
    {C : Set (AdelicGroupPoints F P)} {E : Set (AdelicGroupPoints F Q)}
    (hC : IsCompact C) (hc : C ∈ 𝓝 1) (hE : IsCompact E) (he : E ∈ 𝓝 1)
    (hW : IsCompact W) (hw : W ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop,
      HasSlice (awayKernelMap F s k) (awayKernelMap F s π)
        (awayKernelMap F s i ⁻¹' awayCut (adelicImage i) C s)
        (awayKernelMap F s j ⁻¹' awayCut (adelicImage j) E s) (Subtype.val ⁻¹' W) := by
  have hci := (AdelicGroupPoints.map F B P i).continuous.continuousAt (x := 1)
  have hej := (AdelicGroupPoints.map F H Q j).continuous.continuousAt (x := 1)
  have hci' : AdelicGroupPoints.map F B P i ⁻¹' C ∈ 𝓝 1 :=
    hci.preimage_mem_nhds (show C ∈ 𝓝 (AdelicGroupPoints.map F B P i 1) by rwa [map_one])
  have hej' : AdelicGroupPoints.map F H Q j ⁻¹' E ∈ 𝓝 1 :=
    hej.preimage_mem_nhds (show E ∈ 𝓝 (AdelicGroupPoints.map F H Q j 1) by rwa [map_one])
  filter_upwards [eventually_hasSlice_cut (S := ⊤) (T := ⊤) k π hk
    (fun _ => Subgroup.mem_top _) rfl ho (hi.isCompact_preimage hC) hci'
    (hj.isCompact_preimage hE) hej' hW hw] with s hs
  rwa [awayCut_preimage, awayCut_preimage]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
