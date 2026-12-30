import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof
import Langlands.Stabilization.TwistedElliptic.InnerTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.ProjectionBoxAssembly

/-! # Compact open slices away from a finite set -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] [NumberField F]
  {K B H : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F B)} {T : Subgroup (AdelicGroupPoints F H)}
  {s : Finset (Place F)}

/-- View an outside set inside the group of all points trivial on `s`. -/
def awaySet (C : Set (outside S s)) : Set (awayKernel F B s) :=
  Subtype.val ⁻¹' (Subtype.val '' C)

theorem awaySet_subgroup (C : Subgroup (outside S s)) :
    awaySet (C : Set (outside S s)) =
      ((C.map (outside S s).subtype).comap (awayKernel F B s).subtype :
        Set (awayKernel F B s)) := rfl

/-- Restrict the projection to the outside subgroups. -/
def outsideMap (π : B ⟶ H) (h : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom)
    (s : Finset (Place F)) : outside S s →* outside T s :=
  ((AdelicGroupPoints.map F B H π).toMonoidHom.comp (outside S s).subtype).codRestrict
    (outside T s) fun x => by
      obtain ⟨hx, ha⟩ := (mem_outside S s _).mp x.property
      exact (mem_outside T s _).mpr ⟨h.le hx, map_mem_awayKernel F s π ha⟩

theorem continuous_outsideMap (π : B ⟶ H)
    (h : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom) :
    Continuous (outsideMap π h s) :=
  ((AdelicGroupPoints.map F B H π).continuous.comp continuous_subtype_val).subtype_mk _

theorem awaySet_image (π : B ⟶ H)
    (h : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom) (C : Set (outside S s)) :
    awaySet (outsideMap π h s '' C) = awayKernelMap F s π '' awaySet C := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    exact ⟨⟨x.val, ((mem_outside S s _).mp x.property).2⟩, ⟨x, hx, rfl⟩, Subtype.ext he⟩
  · rintro ⟨x, ⟨t, ht, he⟩, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, congrArg (AdelicGroupPoints.map F B H π) he⟩

theorem hasSlice_outsideMap (k : K ⟶ B) (π : B ⟶ H)
    (h : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom)
    (C : Subgroup (outside S s)) :
    HasSlice (awayKernelMap F s k) (awayKernelMap F s π) (awaySet (C : Set (outside S s)))
      (awaySet (outsideMap π h s '' (C : Set (outside S s))))
      (awayKernelMap F s k ⁻¹' awaySet (C : Set (outside S s))) := by
  rw [awaySet_image, awaySet_subgroup]
  exact hasSlice_subgroup _ _ _

variable [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left]

/-- Openness of the adelic projection passes to its outside factor. -/
theorem isOpenMap_awayKernelMap (π : B ⟶ H) (ho : IsOpenMap (AdelicGroupPoints.map F B H π)) :
    IsOpenMap (awayKernelMap F s π) := by
  have he : Prod.map (finiteSetLocalMap F s π) (awayKernelMap F s π) =
      (finiteSetDecomposition F H s).symm ∘ (AdelicGroupPoints.map F B H π) ∘
        (finiteSetDecomposition F B s) := by
    ext x : 1
    rw [Function.comp_apply, Function.comp_apply, map_finiteSetDecomposition]
    exact ((finiteSetDecomposition F H s).symm_apply_apply _).symm
  have ho' : IsOpenMap (Prod.map (finiteSetLocalMap F s π) (awayKernelMap F s π)) := by
    rw [he]
    exact (finiteSetDecomposition F H s).symm.isOpenMap.comp
      (ho.comp (finiteSetDecomposition F B s).isOpenMap)
  exact (isOpenMap_prodMap_iff.mp ho').2

private def inAway (S : Subgroup (AdelicGroupPoints F B)) (s : Finset (Place F)) :
    outside S s → awayKernel F B s :=
  fun x => ⟨x.val, ((mem_outside S s _).mp x.property).2⟩

theorem isOpenMap_outsideMap (π : B ⟶ H)
    (h : S = T.comap (AdelicGroupPoints.map F B H π).toMonoidHom)
    (ho : IsOpenMap (AdelicGroupPoints.map F B H π)) :
    IsOpenMap (outsideMap π h s) := by
  intro U hu
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hu
  have he : outsideMap π h s '' (Subtype.val ⁻¹' V) =
      inAway T s ⁻¹' (awayKernelMap F s π '' (Subtype.val ⁻¹' V)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨inAway S s x, hx, rfl⟩
    · rintro ⟨x, hx, he⟩
      have he' : AdelicGroupPoints.map F B H π x.val = y.val := congrArg Subtype.val he
      have hm : x.val ∈ S := by
        rw [h, Subgroup.mem_comap]
        exact he'.symm ▸ ((mem_outside T s _).mp y.property).1
      exact ⟨⟨_, (mem_outside S s _).mpr ⟨hm, x.property⟩⟩, hx, Subtype.ext he'⟩
  rw [he]
  exact (isOpenMap_awayKernelMap π ho _ (hv.preimage continuous_subtype_val)).preimage
    (continuous_subtype_val.subtype_mk _)

theorem exists_compact_open_outside [LocallyCompactSpace (AdelicGroupPoints F B)]
    (hS : IsClosed (S : Set (AdelicGroupPoints F B))) (hs : ∀ w, Sum.inl w ∈ s) :
    ∃ C : OpenSubgroup (outside S s), IsCompact (C : Set (outside S s)) := by
  have : LocallyCompactSpace (outside S s) := (isClosed_outside hS s).locallyCompactSpace
  let p : outside S s → FiniteAdelicGroupPoints F B := fun x => finite F B x.val
  have hp : Continuous p := (finite F B).continuous.comp continuous_subtype_val
  have hi : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    apply ext_atPlace F B
    rintro (w | v)
    · rw [((mem_outside S s _).mp x.property).2 _ (hs w),
        ((mem_outside S s _).mp y.property).2 _ (hs w)]
    · change atFinitePlace F B v x.val = atFinitePlace F B v y.val
      change finite F B x.val = finite F B y.val at he
      rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, he]
  have := finiteAdelicGroupPoints_totallyDisconnectedSpace F B
  have : TotallyDisconnectedSpace (outside S s) :=
    ⟨isTotallyDisconnected_of_image hp.continuousOn hi
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨C, hc, -⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
    (outside S s)).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2 Set.univ univ_mem
  exact ⟨C, hc⟩

omit [IsAffine B.X.left] in
theorem compact_awaySet_preimage (k : K ⟶ B)
    (hk : IsClosedEmbedding (AdelicGroupPoints.map F K B k))
    {C : Set (outside S s)} (hc : IsCompact C) :
    IsCompact (awayKernelMap F s k ⁻¹' awaySet C) :=
  (isClosed_awayKernel F K s).isClosedEmbedding_subtypeVal.isCompact_preimage
    (hk.isCompact_preimage (hc.image continuous_subtype_val))

omit [IsAffine K.X.left] [IsAffine B.X.left] in
theorem awaySet_preimage_nhds (k : K ⟶ B)
    (hk : ∀ g, AdelicGroupPoints.map F K B k g ∈ S)
    {C : Set (outside S s)} (hc : C ∈ 𝓝 1) :
    awayKernelMap F s k ⁻¹' awaySet C ∈ 𝓝 1 := by
  let i : awayKernel F K s → outside S s := fun x =>
    ⟨_, (mem_outside S s _).mpr ⟨hk x.val, map_mem_awayKernel F s k x.property⟩⟩
  have hi : Continuous i :=
    ((AdelicGroupPoints.map F K B k).continuous.comp continuous_subtype_val).subtype_mk _
  have he : i 1 = 1 := Subtype.ext (map_one (AdelicGroupPoints.map F K B k))
  exact mem_of_superset (hi.continuousAt.preimage_mem_nhds (he.symm ▸ hc))
    (fun x hx => ⟨i x, hx, rfl⟩)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
