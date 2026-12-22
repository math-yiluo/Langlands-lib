import Langlands.TraceFormula.Ordinary.ArchSplitDerivative

/-! # Split central restriction for the compact and Hecke topologies -/

noncomputable section

open TopologicalSpace Function Langlands.RealReductive
open scoped Topology

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary.Arch.Split

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

private theorem continuous_derivative (p : Words R) :
    Continuous[smoothTopology R, inferInstance] (derivative R p) :=
  continuous_iff_le_induced.mpr (iInf_le _ p)

section Transfer

variable {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [TopologicalSpace B] [IsModuleTopology ℝ B]
    {H : Type t} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (T : RealReductiveGroup B H) (Z : Subgroup G) (χ : Z →* Circle)
    (Y : Subgroup H) (η : Y →* Circle)
    (L : smooth R →ₗ[ℂ] smooth T)
    (hc : Continuous[smoothTopology R, smoothTopology T] L)
    (hs : ∀ C : Compacts (G ⧸ Z), ∃ D : Compacts (H ⧸ Y),
      ∀ f : smooth R, f.val ∈ supportedOver Z C → (L f).val ∈ supportedOver Y D)

include hc in
private theorem continuous_piece {M : Submodule ℂ (G → ℂ)} (hM : M ≤ smooth R)
    {N : Submodule ℂ (H → ℂ)} (hN : N ≤ smooth T) (F : M → N)
    (hF : ∀ f, (F f).val = (L (Submodule.inclusion hM f)).val) :
    Continuous[pieceTopology R M hM, pieceTopology T N hN] F := by
  let : TopologicalSpace M := pieceTopology R M hM
  let : TopologicalSpace (smooth R) := smoothTopology R
  let : TopologicalSpace (smooth T) := smoothTopology T
  apply continuous_induced_rng.mpr
  have e : Submodule.inclusion hN ∘ F = L ∘ Submodule.inclusion hM :=
    funext fun f => Subtype.ext (hF f)
  rw [e]
  exact hc.comp continuous_induced_dom

include hc hs in
theorem continuous_compact_of_pieces
    (F : (archCompact R Z χ).Tests →ₗ[ℂ] (archCompact T Y η).Tests)
    (hF : ∀ f, (F f : H → ℂ) = (L ⟨f, (TestModel.mem f).1⟩).val) : Continuous F := by
  refine ((archCompact R Z χ).continuous_iff F).mpr (iSup_le fun C => ?_)
  obtain ⟨D, hD⟩ := hs C
  let M := archCompactFunctions R Z χ ⊓ supportedOver Z C
  let N := archCompactFunctions T Y η ⊓ supportedOver Y D
  have hM : M ≤ smooth R := fun _ h => h.1.1
  have hN : N ≤ smooth T := fun _ h => h.1.1
  let j : M →ₗ[ℂ] (archCompact R Z χ).Tests := Submodule.inclusion inf_le_left
  let k : N →ₗ[ℂ] (archCompact T Y η).Tests := Submodule.inclusion inf_le_left
  let : TopologicalSpace M := pieceTopology R M hM
  let : TopologicalSpace N := pieceTopology T N hN
  let P : M → N := fun f => ⟨F (j f), TestModel.mem (F (j f)), by
    rw [hF]
    exact hD (Submodule.inclusion hM f) f.property.2⟩
  have hp := continuous_piece R T L hc hM hN P (fun f => hF (j f))
  have hk : Continuous[pieceTopology T N hN, (archCompact T Y η).topology] k :=
    continuous_iff_coinduced_le.mpr (le_trans (le_iSup_of_le D le_rfl) (archCompact T Y η).final_le)
  refine coinduced_le_iff_le_induced.mpr ?_
  erw [induced_compose]
  exact continuous_iff_le_induced.mp (hk.comp hp)

include hc hs in
theorem continuous_hecke_of_pieces
    (ht : ∀ E : Types R, ∃ W : Types T, ∀ f : smooth R,
      f.val ∈ archTypes R E → (L f).val ∈ archTypes T W)
    (F : (archHecke R Z χ).Tests →ₗ[ℂ] (archHecke T Y η).Tests)
    (hF : ∀ f, (F f : H → ℂ) = (L ⟨f, (TestModel.mem f).1.1⟩).val) : Continuous F := by
  refine ((archHecke R Z χ).continuous_iff F).mpr (iSup_le fun C => iSup_le fun E => ?_)
  obtain ⟨D, hD⟩ := hs C
  obtain ⟨W, hW⟩ := ht E
  let M := archHeckeFunctions R Z χ ⊓ (supportedOver Z C ⊓ archTypes R E)
  let N := archHeckeFunctions T Y η ⊓ (supportedOver Y D ⊓ archTypes T W)
  have hM : M ≤ smooth R := fun _ h => h.1.1.1
  have hN : N ≤ smooth T := fun _ h => h.1.1.1
  let j : M →ₗ[ℂ] (archHecke R Z χ).Tests := Submodule.inclusion inf_le_left
  let k : N →ₗ[ℂ] (archHecke T Y η).Tests := Submodule.inclusion inf_le_left
  let : TopologicalSpace M := pieceTopology R M hM
  let : TopologicalSpace N := pieceTopology T N hN
  let P : M → N := fun f => ⟨F (j f), TestModel.mem (F (j f)), by
    rw [hF]
    exact ⟨hD (Submodule.inclusion hM f) f.property.2.1,
      hW (Submodule.inclusion hM f) f.property.2.2⟩⟩
  have hp := continuous_piece R T L hc hM hN P (fun f => hF (j f))
  have hk : Continuous[pieceTopology T N hN, (archHecke T Y η).topology] k :=
    by
      refine continuous_iff_coinduced_le.mpr (le_trans ?_ (archHecke T Y η).final_le)
      refine le_iSup_of_le D ?_
      refine le_iSup_of_le W ?_
      exact le_rfl
  refine coinduced_le_iff_le_induced.mpr ?_
  erw [induced_compose]
  exact continuous_iff_le_induced.mp (hk.comp hp)

end Transfer

variable (hR : R.IsInnerType) (ζ : R.splitComponent →* Circle) (hζ : Continuous ζ)

local notation "S" => R.zeroReductive hR

theorem continuous_restrictSmooth :
    Continuous[smoothTopology R, smoothTopology (S)] (restrictSmooth R hR) := by
  refine continuous_iInf_rng.mpr fun p => continuous_induced_rng.mpr ?_
  let : TopologicalSpace (smooth R) := smoothTopology R
  rcases p with ⟨l, r⟩
  let j := (l.map (R.zeroLieInclusion hR), r.map (R.zeroLieInclusion hR))
  let ι : C(R.zeroGroup, G) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ((ContinuousMap.continuous_precomp ι).comp (continuous_derivative R j)).congr ?_
  intro f
  refine ContinuousMap.ext fun m => ?_
  exact congrArg (fun x : smooth (S) => x.val m) (mixed_restrict R hR l r f).symm

open private Cutoff.mixed_append_left Cutoff.mixed_append_right from
  Langlands.TraceFormula.Ordinary.ArchTruncation

private theorem continuous_sum {E : Type*} [TopologicalSpace E] (p : Words R) (c : ℂ)
    {F H : E → smooth R} (hf : Continuous (derivative R p ∘ F))
    (hh : Continuous (derivative R p ∘ H)) :
    Continuous fun f => derivative R p (c • F f + H f) := by
  simp only [map_add, map_smul]
  exact ((continuous_const (y := c)).smul hf).add hh

private theorem continuous_left {E : Type*} [TopologicalSpace E] (l : List R.lieAlgebra)
    {F : E → smooth (S)} (h : ∀ L, Continuous (derivative (S) (L, []) ∘ F)) :
    Continuous (derivative R (l, []) ∘ extendSmooth R hR ζ hζ ∘ F) := by
  obtain ⟨D, hD⟩ := exists_map_exp R (S) (R.continuous_zeroProjection hR)
  induction l using List.reverseRecOn generalizing F with
  | nil =>
    let : LocallyCompactSpace G := by
      let := moduleNormedRing A
      let := moduleNormedAlgebra A
      let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
      exact ChartedSpace.locallyCompactSpace R.lieAlgebra G
    let π : C(G, R.zeroGroup) := ⟨_, R.continuous_zeroProjection hR⟩
    let a : C(G, ℂ) := ⟨_, (continuous_splitCharacter R ζ hζ).comp (R.continuous_splitProjection hR)⟩
    exact (continuous_const (y := a)).mul ((ContinuousMap.continuous_precomp π).comp (h []))
  | append_singleton l X ih =>
    have h' (L) : Continuous (derivative (S) (L, []) ∘ left (S) (D X) ∘ F) := by
      refine (h (L ++ [D X])).congr fun f => ContinuousMap.ext fun m => ?_
      exact congrArg (fun u : smooth (S) => u.val m) (Cutoff.mixed_append_left L (D X) (F f))
    refine (continuous_sum R (l, []) (rate R hR ζ X) (ih h)
      (ih (F := left (S) (D X) ∘ F) h')).congr fun f => ContinuousMap.ext fun x => ?_
    have he := Cutoff.mixed_append_left l X (extendSmooth R hR ζ hζ (F f))
    rw [left_extend R hR ζ hζ hD] at he
    exact congrArg (fun u : smooth R => u.val x) he.symm

private theorem continuous_mixed {E : Type*} [TopologicalSpace E] (l r : List R.lieAlgebra)
    {F : E → smooth (S)} (h : ∀ L M, Continuous (derivative (S) (L, M) ∘ F)) :
    Continuous (derivative R (l, r) ∘ extendSmooth R hR ζ hζ ∘ F) := by
  obtain ⟨D, hD⟩ := exists_map_exp R (S) (R.continuous_zeroProjection hR)
  induction r using List.reverseRecOn generalizing F with
  | nil => exact continuous_left R hR ζ hζ l (F := F) (fun L => h L [])
  | append_singleton r X ih =>
    have h' (L M) : Continuous (derivative (S) (L, M) ∘ right (S) (D X) ∘ F) := by
      refine (h L (M ++ [D X])).congr fun f => ContinuousMap.ext fun m => ?_
      exact congrArg (fun u : smooth (S) => u.val m) (Cutoff.mixed_append_right L M (D X) (F f))
    refine (continuous_sum R (l, r) (rate R hR ζ X) (ih h)
      (ih (F := right (S) (D X) ∘ F) h')).congr fun f => ContinuousMap.ext fun x => ?_
    have he := Cutoff.mixed_append_right l r X (extendSmooth R hR ζ hζ (F f))
    rw [right_extend R hR ζ hζ hD] at he
    exact congrArg (fun u : smooth R => u.val x) he.symm

theorem continuous_extendSmooth :
    Continuous[smoothTopology (S), smoothTopology R] (extendSmooth R hR ζ hζ) := by
  let : TopologicalSpace (smooth (S)) := smoothTopology (S)
  refine continuous_iInf_rng.mpr fun p => continuous_induced_rng.mpr ?_
  exact continuous_mixed R hR ζ hζ p.1 p.2 (F := id) (fun L M => continuous_derivative (S) (L, M))

private theorem support_restrict (C : Compacts (G ⧸ R.splitComponent)) :
    ∃ D : Compacts (R.zeroGroup ⧸ (⊥ : Subgroup R.zeroGroup)), ∀ f : smooth R,
      f.val ∈ supportedOver R.splitComponent C → (restrictSmooth R hR f).val ∈ supportedOver ⊥ D := by
  let : R.splitComponent.Normal := Subgroup.normal_of_le_center (R.splitComponent_le_center hR)
  let p := QuotientGroup.lift R.splitComponent (R.zeroProjection hR) (zeroProjection_ker R hR).ge
  have hp : Continuous p := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (R.continuous_zeroProjection hR)
  refine ⟨⟨QuotientGroup.mk '' (p '' C), (C.isCompact.image hp).image QuotientGroup.continuous_mk⟩,
    fun f hf m hm => hf m ?_⟩
  intro h
  exact hm ⟨m, ⟨QuotientGroup.mk (m : G), h, R.zeroProjection_zeroGroup hR m⟩, rfl⟩

private theorem support_extend (C : Compacts (R.zeroGroup ⧸ (⊥ : Subgroup R.zeroGroup))) :
    ∃ D : Compacts (G ⧸ R.splitComponent), ∀ f : smooth (S),
      f.val ∈ supportedOver ⊥ C → (extendSmooth R hR ζ hζ f).val ∈ supportedOver R.splitComponent D := by
  let : R.splitComponent.Normal := Subgroup.normal_of_le_center (R.splitComponent_le_center hR)
  let e : R.zeroGroup ⧸ (⊥ : Subgroup R.zeroGroup) ≃* R.zeroGroup := QuotientGroup.quotientBot
  have he : Continuous e := (QuotientGroup.isQuotientMap_mk ⊥).continuous_iff.mpr
    (continuous_id : Continuous (id : R.zeroGroup → R.zeroGroup))
  let q : R.zeroGroup → G ⧸ R.splitComponent := fun m => QuotientGroup.mk (m : G)
  refine ⟨⟨q '' (e '' C), (C.isCompact.image he).image
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)⟩, fun f hf g hg => ?_⟩
  rw [extendSmooth_apply, hf _ ?_, mul_zero]
  intro h
  refine hg ⟨R.zeroProjection hR g, ⟨QuotientGroup.mk _, h, rfl⟩, ?_⟩
  change QuotientGroup.mk' R.splitComponent (R.zeroProjection hR g : G) = QuotientGroup.mk' R.splitComponent g
  have ha : QuotientGroup.mk' R.splitComponent (R.splitProjection hR g : G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (R.splitProjection hR g).property
  conv_rhs => rw [← R.zeroProjection_mul_splitProjection hR g, map_mul, ha, mul_one]

open private fromCompact toCompact from Langlands.TraceFormula.Ordinary.ArchNormOne

private theorem types_restrict (E : Types R) : ∃ W : Types (S),
    ∀ f : smooth R, f.val ∈ archTypes R E → (restrictSmooth R hR f).val ∈ archTypes (S) W := by
  let L : (R.maximalCompact × R.maximalCompact → ℂ) →ₗ[ℂ]
      ((S).maximalCompact × (S).maximalCompact → ℂ) :=
    { toFun := fun u p => u (fromCompact R hR p.1, fromCompact R hR p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨⟨E.val.map L, E.property.map L⟩, fun _ hf m => ⟨_, hf m, rfl⟩⟩

private theorem types_extend (E : Types (S)) : ∃ W : Types R,
    ∀ f : smooth (S), f.val ∈ archTypes (S) E → (extendSmooth R hR ζ hζ f).val ∈ archTypes R W := by
  let L : ((S).maximalCompact × (S).maximalCompact → ℂ) →ₗ[ℂ]
      (R.maximalCompact × R.maximalCompact → ℂ) :=
    { toFun := fun u p => u (toCompact R hR p.1, toCompact R hR p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⟨E.val.map L, E.property.map L⟩, fun f hf g => ?_⟩
  let a : ℂ := (splitCharacter R ζ (R.splitProjection hR g) : ℂ)
  refine ⟨_, E.val.smul_mem a (hf (R.zeroProjection hR g)), ?_⟩
  funext p
  let k : R.zeroGroup := (toCompact R hR p.1).val
  let l : R.zeroGroup := (toCompact R hR p.2).val
  change (splitCharacter R ζ (R.splitProjection hR g) : ℂ) * f.val (k * R.zeroProjection hR g * l) =
    R.extendTestFunction hR (splitCharacter R ζ) f.val ((k : G) * g * (l : G))
  simp only [RealReductiveGroup.extendTestFunction, map_mul, R.zeroProjection_zeroGroup,
    R.splitProjection_zeroGroup, one_mul, mul_one]

/-- The compact-modulo-center topology agrees with the ordinary compact test
space topology on the real norm-one subgroup. -/
def compactEquiv (hζ : Continuous ζ) :
    (archCompact R R.splitComponent ζ).Tests ≃L[ℂ] (archCompact (S) ⊥ 1).Tests := by
  let e := (restrictCompact R hR ζ hζ).trans (LinearEquiv.ofEq _ _ (archCompact_bot (S))).symm
  exact ⟨e, continuous_compact_of_pieces R (S) R.splitComponent ζ ⊥ 1 (restrictSmooth R hR)
    (continuous_restrictSmooth R hR) (support_restrict R hR) e.toLinearMap (fun _ => rfl),
    continuous_compact_of_pieces (S) R ⊥ 1 R.splitComponent ζ (extendSmooth R hR ζ hζ)
      (continuous_extendSmooth R hR ζ hζ) (support_extend R hR ζ hζ) e.symm.toLinearMap (fun _ => rfl)⟩

/-- The Hecke topology agrees with the ordinary Hecke topology on the real
norm-one subgroup, with simultaneous control of both compact variables. -/
def heckeEquiv (hζ : Continuous ζ) :
    (archHecke R R.splitComponent ζ).Tests ≃L[ℂ] (archHecke (S) ⊥ 1).Tests := by
  let e := (restrictHecke R hR ζ hζ).trans (archBiKFiniteEquiv (S)).symm
  exact ⟨e, continuous_hecke_of_pieces R (S) R.splitComponent ζ ⊥ 1 (restrictSmooth R hR)
    (continuous_restrictSmooth R hR) (support_restrict R hR) (types_restrict R hR)
    e.toLinearMap (fun _ => rfl),
    continuous_hecke_of_pieces (S) R ⊥ 1 R.splitComponent ζ (extendSmooth R hR ζ hζ)
      (continuous_extendSmooth R hR ζ hζ) (support_extend R hR ζ hζ) (types_extend R hR ζ hζ)
      e.symm.toLinearMap (fun _ => rfl)⟩

@[simp] theorem compactEquiv_apply (f : (archCompact R R.splitComponent ζ).Tests) (m : R.zeroGroup) :
    compactEquiv R hR ζ hζ f m = f (m : G) := rfl

@[simp] theorem compactEquiv_symm_apply (φ : (archCompact (S) ⊥ 1).Tests) (g : G) :
    (compactEquiv R hR ζ hζ).symm φ g =
      (ζ (R.splitProjection hR g) : ℂ)⁻¹ * φ (R.zeroProjection hR g) := rfl

@[simp] theorem heckeEquiv_apply (f : (archHecke R R.splitComponent ζ).Tests) (m : R.zeroGroup) :
    heckeEquiv R hR ζ hζ f m = f (m : G) := rfl

@[simp] theorem heckeEquiv_symm_apply (φ : (archHecke (S) ⊥ 1).Tests) (g : G) :
    (heckeEquiv R hR ζ hζ).symm φ g =
      (ζ (R.splitProjection hR g) : ℂ)⁻¹ * φ (R.zeroProjection hR g) := rfl

end Langlands.TraceFormula.Ordinary.Arch.Split
