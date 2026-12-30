import Langlands.Analysis.Local.ProjectionFiberBox
import Langlands.Stabilization.TwistedElliptic.TraceDensityPlacewise

/-! # Assembling adelic projection boxes from local slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-- The set-theoretic slice condition for a single factor in a product. -/
def HasSlice {C G K : Type*} [Group C] [Group G] [Group K]
    (i : K →* C) (p : C →* G) (U : Set C) (V : Set G) (W : Set K) : Prop :=
  Set.MapsTo p U V ∧ ∀ y ∈ V, ∃ x, p x = y ∧ ∀ k, i k * x ∈ U ↔ k ∈ W

section Slices

variable {C G K : Type*} [Group C] [Group G] [Group K] (i : K →* C) (p : C →* G)

/-- On an outside subgroup the slice is its inverse image in the kernel. -/
theorem hasSlice_subgroup (D : Subgroup C) :
    HasSlice i p D (p '' (D : Set C)) (i ⁻¹' D) := by
  refine ⟨Set.mapsTo_image _ _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, rfl, fun _ => D.mul_mem_cancel_right hx⟩

/-- Local parameters for the quotient only need to be injective on the
chosen set. Multiplication of their lifts by kernel parameters gives the box. -/
theorem hasSlice_param {α : Type*} (U : Set α) (W : Set K) (f : α → C)
    (hi : Function.Injective i) (hker : ∀ a, p (i a) = 1) (hf : Set.InjOn (p ∘ f) U) :
    HasSlice i p {x | ∃ u ∈ U, ∃ k ∈ W, x = i k * f u} ((p ∘ f) '' U) W := by
  constructor
  · rintro _ ⟨u, hu, k, -, rfl⟩
    exact ⟨u, hu, by simp only [Function.comp_apply, map_mul, hker, one_mul]⟩
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨f v, rfl, fun a => ⟨?_, fun ha => ⟨v, hv, a, ha, rfl⟩⟩⟩
  rintro ⟨u, hu, k, hk, h⟩
  have he := congrArg p h
  rw [map_mul, map_mul, hker, hker, one_mul, one_mul] at he
  have huv := hf hv hu he
  subst u
  exact (hi (mul_right_cancel h)).symm ▸ hk

end Slices

variable {F : Type u} [Field F] [NumberField F]
  {K B H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left] {s : Finset (Place F)}

/-- Membership in an adelic set can be checked separately at each
exceptional place and in the outside group. -/
def FactorsAt (U : Set (AdelicGroupPoints F B)) (D : Set (awayKernel F B s))
    (V : ∀ i : s, Set (PlaceGroupPoints F B i)) : Prop :=
  ∀ x, finiteSetDecomposition F B s x ∈ U ↔ x.2 ∈ D ∧ ∀ i : s, x.1 i ∈ V i

theorem FactorsAt.preimage {U : Set (AdelicGroupPoints F B)} {D : Set (awayKernel F B s)}
    {V : ∀ i : s, Set (PlaceGroupPoints F B i)} (h : FactorsAt U D V) (f : K ⟶ B) :
    FactorsAt ((AdelicGroupPoints.map F K B f) ⁻¹' U) ((awayKernelMap F s f) ⁻¹' D)
      (fun i => K.affinePointsTarget f (placeCompletion F i) ⁻¹' V i) := by
  intro x
  rw [Set.mem_preimage, map_finiteSetDecomposition, h _]
  rfl

private theorem assemble_eq {b : AdelicGroupPoints F B} (hb : b ∈ awayKernel F B s)
    {f : Place F → AdelicGroupPoints F B}
    (hf : ∀ p ∈ s, f p ∈ atOnly ⊤ p) :
    finiteSetDecomposition F B s ((fun i => atPlace F B i (f i)), ⟨b, hb⟩) =
      b * (s.toList.map f).prod := by
  have h : IsPlacewise (⊤ : Subgroup (AdelicGroupPoints F B)) (fun _ => ⊤) := by simp [IsPlacewise]
  let x : ∀ i : s, atOnly (⊤ : Subgroup (AdelicGroupPoints F B)) i :=
    fun i => ⟨f i, hf i i.property⟩
  let y : outside (⊤ : Subgroup (AdelicGroupPoints F B)) s :=
    ⟨b, (mem_outside _ _ _).mpr ⟨Subgroup.mem_top _, hb⟩⟩
  exact h.split_eq_prod s (x, y) f (fun _ => rfl)

/-- Each box defined using a list product has the factorization obtained
by evaluating the one-place sets at their distinguished places. -/
theorem factorsAt_box {S : Subgroup (AdelicGroupPoints F B)}
    (C : Set (outside S s)) (U : Place F → ℝ → Set (AdelicGroupPoints F B)) (r : ℝ)
    (hU : ∀ p ∈ s, U p r ⊆ atOnly S p) :
    FactorsAt (box s (Subtype.val '' C) U r)
      ((Subtype.val : awayKernel F B s → AdelicGroupPoints F B) ⁻¹' (Subtype.val '' C))
      (fun i : s => atPlace F B i '' U i r) := by
  classical
  have hs (f : Place F → AdelicGroupPoints F B) (hf : ∀ p ∈ s, f p ∈ U p r) :
      ∀ p ∈ s, f p ∈ atOnly ⊤ p := fun p hp =>
    (mem_atOnly _ _ _).mpr ⟨Subgroup.mem_top _,
      ((mem_atOnly _ _ _).mp (hU p hp (hf p hp))).2⟩
  intro x
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, f, hf, heq⟩
    have hb' : b.val ∈ awayKernel F B s := ((mem_outside _ _ _).mp b.property).2
    have hx := (finiteSetDecomposition F B s).injective (heq.trans (assemble_eq hb' (hs f hf)).symm)
    subst x
    exact ⟨⟨b, hb, rfl⟩, fun i => ⟨f i, hf i i.property, rfl⟩⟩
  · rintro ⟨hb, h⟩
    change ∀ i : s, ∃ g ∈ U i r, atPlace F B i g = x.1 i at h
    choose g hg he using h
    let f := fun p : Place F => if hp : p ∈ s then g ⟨p, hp⟩ else 1
    have hf : ∀ p ∈ s, f p ∈ U p r := by
      intro p hp
      simpa only [f, dite_eq_left hp] using hg ⟨p, hp⟩
    refine ⟨x.2.val, hb, f, hf, ?_⟩
    rw [← assemble_eq x.2.property (hs f hf)]
    apply congrArg (finiteSetDecomposition F B s)
    refine Prod.ext (funext fun i => ?_) rfl
    simpa only [f, dite_eq_left i.property] using (he i).symm

/-- The common kernel rectangle in the full adelic group. -/
def kernelRectangle (D : Set (awayKernel F K s)) (W : ∀ i : s, Set (PlaceGroupPoints F K i)) :=
  finiteSetDecomposition F K s '' (Set.univ.pi W ×ˢ D)

theorem factorsAt_kernelRectangle (D : Set (awayKernel F K s))
    (W : ∀ i : s, Set (PlaceGroupPoints F K i)) : FactorsAt (kernelRectangle D W) D W := by
  intro x
  constructor
  · rintro ⟨z, hz, he⟩
    have heq := (finiteSetDecomposition F K s).injective he
    subst z
    exact ⟨hz.2, fun i => hz.1 i (Set.mem_univ _)⟩
  · rintro ⟨hd, hw⟩
    exact ⟨x, ⟨fun i _ => hw i, hd⟩, rfl⟩

theorem kernelRectangle_nhds {D : Set (awayKernel F K s)}
    {W : ∀ i : s, Set (PlaceGroupPoints F K i)} (hd : D ∈ 𝓝 1) (hw : ∀ i, W i ∈ 𝓝 1) :
    kernelRectangle D W ∈ 𝓝 1 := by
  have h : Set.univ.pi W ∈ 𝓝 1 := set_pi_mem_nhds (Set.finite_univ) (fun i _ => hw i)
  have he := (finiteSetDecomposition F K s).toHomeomorph.isOpenMap.image_mem_nhds
    (prod_mem_nhds h hd)
  change kernelRectangle D W ∈ 𝓝 (finiteSetDecomposition F K s 1) at he
  rwa [map_one] at he

theorem kernelRectangle_compactClosure {D : Set (awayKernel F K s)}
    {W : ∀ i : s, Set (PlaceGroupPoints F K i)}
    (hd : IsCompact D) (hw : ∀ i, IsCompact (closure (W i))) :
    IsCompact (closure (kernelRectangle D W)) := by
  have hc := ((isCompact_univ_pi hw).prod hd).image (finiteSetDecomposition F K s).continuous
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  apply Set.image_mono
  exact fun x hx => ⟨fun i hi => subset_closure (hx.1 i hi), hx.2⟩

/-- The adelic decomposition is functorial for both homomorphisms.
Consequently preferred lifts and their kernel slices assemble componentwise. -/
theorem fiberBox_of_slices (k : K ⟶ B) (π : B ⟶ H)
    {U : Set (AdelicGroupPoints F B)} {V : Set (AdelicGroupPoints F H)}
    {D : Set (awayKernel F B s)} {E : Set (awayKernel F H s)} {A : Set (awayKernel F K s)}
    {X : ∀ i : s, Set (PlaceGroupPoints F B i)} {Y : ∀ i : s, Set (PlaceGroupPoints F H i)}
    {W : ∀ i : s, Set (PlaceGroupPoints F K i)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hx : FactorsAt U D X) (hy : FactorsAt V E Y)
    (ha : HasSlice (awayKernelMap F s k) (awayKernelMap F s π) D E A)
    (hp : ∀ i : s, HasSlice (K.affinePointsTarget k (placeCompletion F i))
      (B.affinePointsTarget π (placeCompletion F i)) (X i) (Y i) (W i)) :
    FiberBox (AdelicGroupPoints.map F K B k).toMonoidHom
      (AdelicGroupPoints.map F B H π).toMonoidHom U V (kernelRectangle A W) := by
  refine ⟨hU, hV, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, rfl⟩ := (finiteSetDecomposition F B s).surjective u
    obtain ⟨hx₀, hxi⟩ := (hx x).mp hu
    change AdelicGroupPoints.map F B H π _ ∈ V
    rw [map_finiteSetDecomposition, hy _]
    exact ⟨ha.1 hx₀, fun i => (hp i).1 (hxi i)⟩
  intro v hv
  obtain ⟨y, rfl⟩ := (finiteSetDecomposition F H s).surjective v
  obtain ⟨hy₀, hyi⟩ := (hy y).mp hv
  obtain ⟨b, hb, hb'⟩ := ha.2 _ hy₀
  choose f hf hf' using fun i => (hp i).2 _ (hyi i)
  refine ⟨finiteSetDecomposition F B s (f, b), ?_, ?_⟩
  · change AdelicGroupPoints.map F B H π _ = _
    rw [map_finiteSetDecomposition]
    apply congrArg (finiteSetDecomposition F H s)
    exact Prod.ext (funext hf) hb
  intro t
  obtain ⟨a, rfl⟩ := (finiteSetDecomposition F K s).surjective t
  change AdelicGroupPoints.map F K B k _ * _ ∈ U ↔ _
  rw [map_finiteSetDecomposition, ← map_mul, hx _, factorsAt_kernelRectangle A W a]
  exact and_congr (hb' a.2) (forall_congr' fun i => hf' i (a.1 i))

end Langlands.Stabilization.TwistedElliptic.TraceDensity
