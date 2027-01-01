import Langlands.Stabilization.TwistedElliptic.GaugeFibre
import Langlands.Global.SimilitudeNormMultiplierGeometry
import Langlands.GroupScheme.SplitSolvableSmoothExtension
import Langlands.Global.AdelicSiegelMeasureReduction

/-! # Exactness of the complementary parts of gauge rectangles -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.TwistedElliptic.GaugeQuotient
open GroupScheme Global Adelic AdelicGroupPoints TraceDensity
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F]
  {K B H A : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine A.X.left] {k b h d : ℕ}

/-- All points of a compact set trivial on sufficiently many prescribed places
are in any given identity neighborhood. -/
theorem small {C D : Set (AdelicGroupPoints F A)} (hc : IsCompact C) (hd : D ∈ 𝓝 1) :
    ∀ᶠ s : Finset (Place F) in atTop, ∀ x ∈ C, x ∈ awayKernel F A s → x ∈ D := by
  let U (p : Place F) := {x : AdelicGroupPoints F A | atPlace F A p x ≠ 1}
  have ho (p : Place F) : IsOpen (U p) :=
    isClosed_singleton.isOpen_compl.preimage (atPlace F A p).continuous
  have hcov : C \ interior D ⊆ ⋃ p, U p := by
    intro x hx
    by_contra h
    apply hx.2
    have he : x = 1 := by
      apply ext_atPlace F A
      intro p
      rw [map_one]
      exact Classical.byContradiction fun hn => h (Set.mem_iUnion.mpr ⟨p, hn⟩)
    rw [he]
    exact mem_interior_iff_mem_nhds.mpr hd
  obtain ⟨t, ht⟩ := (hc.diff isOpen_interior).elim_finite_subcover U ho hcov
  filter_upwards [eventually_ge_atTop t] with s hs
  intro x hx hxs
  apply interior_subset
  by_contra hn
  obtain ⟨p, hp, hne⟩ := Set.mem_iUnion₂.mp (ht ⟨hx, hn⟩)
  exact hne (hxs p (hs hp))

variable (s : Finset (Place F))

def part (x : AdelicGroupPoints F A) : awayKernel F A s :=
  ((finiteSetDecomposition F A s).symm x).2

theorem part_mul (x y : AdelicGroupPoints F A) : part s (x*y) = part s x * part s y := by
  unfold part
  rw [map_mul]; rfl

theorem part_mem (l : GaugeLevel A d) {x : AdelicGroupPoints F A} (hx : x ∈ l.K) :
    (part s x).val ∈ l.K := by
  obtain ⟨U,hu⟩ := l.rectangle
  refine (hu _).mpr fun p => ?_
  by_cases hp : p ∈ s
  · rw [(part s x).property p hp]
    simpa only [map_one] using (hu _).mp (mem_of_mem_nhds l.nhds) p
  · unfold part
    rw [atPlace_finiteSetDecomposition_symm_snd_of_not_mem F A s x hp]
    exact (hu _).mp hx p

variable [IsAffine K.X.left] [IsAffine B.X.left] [IsAffine H.X.left]
  (i : K ⟶ B) (π : B ⟶ H)

theorem part_map (x : AdelicGroupPoints F K) :
    part s (AdelicGroupPoints.map F K B i x) = awayKernelMap F s i (part s x) := by
  obtain ⟨a,rfl⟩ := (finiteSetDecomposition F K s).surjective x
  rw [map_finiteSetDecomposition]
  simp only [part, ContinuousMulEquiv.symm_apply_apply]

omit [IsAffine K.X.left] in
theorem open_map (hi : IsClosedSubgroup i)
    (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (hK : IsConnectedReductive K) (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) :
    IsOpenMap (AdelicGroupPoints.map F B H π) := by
  have := hK.smooth
  have := hK.isAffineHom
  have := hB.smooth
  have := hB.isAffineHom
  have := hH.smooth
  have := hH.isAffineHom
  have := hK.connectedSpace
  have hrep : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨hi.mono_overHom, rfl⟩
  have : Smooth π.hom.hom.left := hπ.smooth_of_smooth_kernel hrep hK.smooth
  have : Surjective π.hom.hom.left := hπ.2.1
  have : GeometricallyConnected π.hom.hom.left := hπ.geometricallyConnected_of_connected_kernel hrep
  exact AdelicGroupPoints.isOpenMap_of_smooth_surjective_geometricallyConnected π

theorem outside_fibres (hi : IsClosedSubgroup i)
    (hπ : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) π)
    (l : GaugeLevel K k) (m : GaugeLevel B b) (n : GaugeLevel H h) :
    ∀ᶠ s in atTop, Fibres (awayKernelMap F s i) (awayKernelMap F s π)
      (Subtype.val ⁻¹' l.K) (Subtype.val ⁻¹' m.K) (Subtype.val ⁻¹' n.K) := by
  let I := AdelicGroupPoints.map F K B i
  let P := AdelicGroupPoints.map F B H π
  have ho : IsOpenMap P := open_map i π hi hπ l.reductive m.reductive n.reductive
  have hp : P '' m.K ∈ 𝓝 1 := by
    rw [← map_one P]; exact ho.image_mem_nhds m.nhds
  have he : IsClosedEmbedding I := isClosedEmbedding_map_of_isClosedSubgroup F i hi
  filter_upwards [small (m.compact.image P.continuous) n.nhds, small n.compact hp,
    small (he.isCompact_preimage (m.compact.mul m.compact.inv)) l.nhds,
    small ((l.compact.image I.continuous).mul m.compact) m.nhds] with s a b c d
  constructor
  · exact fun y hy => a _ ⟨y.val,hy,rfl⟩ (awayKernelMap F s π y).property
  · intro z hz
    obtain ⟨y,hy,hyz⟩ := b z.val hz z.property
    refine ⟨part s y, ?_, fun t => ?_⟩
    · rw [← part_map]
      change part s (P y) = z
      rw [hyz]
      apply Subtype.ext
      apply ext_atPlace F H
      intro p
      by_cases h : p ∈ s
      · exact ((part s z.val).property p h).trans (z.property p h).symm
      · exact atPlace_finiteSetDecomposition_symm_snd_of_not_mem F H s z.val h
    · have hym := part_mem s m hy
      constructor
      · intro ht
        apply c _ _ t.property
        exact ⟨I t.val * (part s y).val, ht, (part s y).val⁻¹, by simpa using hym,
          mul_inv_cancel_right _ _⟩
      · intro ht
        exact d _ ⟨I t.val, ⟨t.val,ht,rfl⟩, _, hym, rfl⟩ ((awayKernelMap F s i t) * part s y).property

/-- Keep the original rectangle off the finite set and test the specified sets on it. -/
def patch (l : GaugeLevel A d) (U : ∀ p, Set (PlaceGroupPoints F A p)) :
    Set (AdelicGroupPoints F A) :=
  {x | (part s x).val ∈ l.K ∧ ∀ p ∈ s, atPlace F A p x ∈ U p}

theorem measurable_patch (l : GaugeLevel A d) {U : ∀ p, Set (PlaceGroupPoints F A p)}
    (ho : ∀ p ∈ s, IsOpen (U p)) : MeasurableSet (patch s l U) := by
  have hc : Continuous (fun x : AdelicGroupPoints F A => (part s x).val) :=
    continuous_subtype_val.comp (continuous_snd.comp (finiteSetDecomposition F A s).symm.continuous)
  have he : patch s l U = (fun x => (part s x).val) ⁻¹' l.K ∩
      ⋂ p ∈ s, atPlace F A p ⁻¹' U p := by ext x; simp [patch]
  rw [he]
  exact (l.compact.isClosed.preimage hc).measurableSet.inter
    (isOpen_biInter_finset fun p hp => (ho p hp).preimage (atPlace F A p).continuous).measurableSet

theorem patch_fibres (l : GaugeLevel K k) (m : GaugeLevel B b) (n : GaugeLevel H h)
    {U : ∀ p, Set (PlaceGroupPoints F K p)} {V : ∀ p, Set (PlaceGroupPoints F B p)}
    {W : ∀ p, Set (PlaceGroupPoints F H p)}
    (hout : Fibres (awayKernelMap F s i) (awayKernelMap F s π)
      (Subtype.val ⁻¹' l.K) (Subtype.val ⁻¹' m.K) (Subtype.val ⁻¹' n.K))
    (hlocal : ∀ p ∈ s, Fibres (K.affinePointsTarget i (placeCompletion F p))
      (B.affinePointsTarget π (placeCompletion F p)) (U p) (V p) (W p)) :
    Fibres (AdelicGroupPoints.map F K B i).toMonoidHom (AdelicGroupPoints.map F B H π).toMonoidHom
      (patch s l U) (patch s m V) (patch s n W) := by
  constructor
  · intro y hy
    refine ⟨?_, fun p hp => ?_⟩
    · change (part s (AdelicGroupPoints.map F B H π y)).val ∈ n.K
      rw [part_map]
      exact hout.1 hy.1
    · change atPlace F H p (AdelicGroupPoints.map F B H π y) ∈ W p
      rw [atPlace_map]
      exact (hlocal p hp).1 (hy.2 p hp)
  · intro z hz
    obtain ⟨b₀,hb₀,hout'⟩ := hout.2 (part s z) hz.1
    choose y hy hy' using fun p : s => (hlocal p p.property).2 _ (hz.2 p p.property)
    let b' := finiteSetDecomposition F B s (y,b₀)
    refine ⟨b', ?_, fun t => ?_⟩
    · change AdelicGroupPoints.map F B H π (finiteSetDecomposition F B s _) = z
      rw [map_finiteSetDecomposition]
      exact ((finiteSetDecomposition F H s).eq_symm_apply).mp
        (Prod.ext (funext hy) hb₀)
    · change (part s (AdelicGroupPoints.map F K B i t * b')).val ∈ m.K ∧
        (∀ p ∈ s, atPlace F B p (AdelicGroupPoints.map F K B i t * b') ∈ V p) ↔ _
      have hb : part s b' = b₀ := by simp only [part, b', ContinuousMulEquiv.symm_apply_apply]
      rw [part_mul, part_map, hb]
      apply and_congr (hout' (part s t))
      apply forall_congr'
      intro p
      apply forall_congr'
      intro hp
      rw [map_mul, atPlace_map, atPlace_finiteSetDecomposition_of_mem F B s (y,b₀) hp]
      exact hy' ⟨p,hp⟩ _

end Langlands.Stabilization.TwistedElliptic.GaugeQuotient
