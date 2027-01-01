import Langlands.Stabilization.TwistedElliptic.ProjectionQuotientChart
import Langlands.Stabilization.TwistedElliptic.SpecialProjectionCharts

/-! # Restriction of an open projection to the inverse image of a subgroup -/

noncomputable section

open Topology Filter Metric CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {X Y H A B : Type*} [Group X] [Group Y] [Group H] [Group A] [Group B]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [TopologicalSpace A] [TopologicalSpace B]

/-- Restriction of a projection and its kernel inclusion along embeddings.
The two commuting squares express compatibility with the ambient maps. -/
structure RestrictedProjection (i : H →* X) (p : X →* Y) (a : A →* X) (b : B →* Y) where
  incl : H →* A
  proj : A →* B
  incl_eq : ∀ t, a (incl t) = i t
  proj_eq : ∀ x, b (proj x) = p (a x)
  embedding : IsEmbedding incl
  continuous : Continuous proj
  openMap : IsOpenMap proj
  exact : incl.range = proj.ker

theorem exists_restrictedProjection (i : H →* X) (p : X →* Y) (a : A →* X) (b : B →* Y)
    (hi : IsEmbedding i) (hp : Continuous p) (ho : IsOpenMap p) (he : i.range = p.ker)
    (ha : IsEmbedding a) (hb : IsEmbedding b) (hr : a.range = b.range.comap p) :
    Nonempty (RestrictedProjection i p a b) := by
  have h₁ (t) : i t ∈ a.range := by
    rw [hr, Subgroup.mem_comap]
    have h : i t ∈ p.ker := he ▸ (show i t ∈ i.range from ⟨t, rfl⟩)
    rw [MonoidHom.mem_ker.mp h]
    exact b.range.one_mem
  have h₂ (x) : p (a x) ∈ b.range := by
    change a x ∈ b.range.comap p
    rw [← hr]
    exact ⟨x, rfl⟩
  let j := (MonoidHom.ofInjective ha.injective).symm.toMonoidHom.comp (i.codRestrict a.range h₁)
  let q := (MonoidHom.ofInjective hb.injective).symm.toMonoidHom.comp
    ((p.comp a).codRestrict b.range h₂)
  have hj (t) : a (j t) = i t := congrArg Subtype.val
    ((MonoidHom.ofInjective ha.injective).apply_symm_apply ⟨i t, h₁ t⟩)
  have hq (x) : b (q x) = p (a x) := congrArg Subtype.val
    ((MonoidHom.ofInjective hb.injective).apply_symm_apply ⟨p (a x), h₂ x⟩)
  refine ⟨j, q, hj, hq, ?_, ?_, ?_, ?_⟩
  · rw [← ha.of_comp_iff, show a ∘ j = i from funext hj]
    exact hi
  · rw [hb.continuous_iff, show b ∘ q = p ∘ a from funext hq]
    exact hp.comp ha.continuous
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := ha.isInducing.isOpen_iff.mp hU
    have hEq : q '' (a ⁻¹' V) = b ⁻¹' (p '' V) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨a x, hx, (hq x).symm⟩
      · rintro ⟨x, hx, he⟩
        have hx' : x ∈ a.range := by
          rw [hr]
          exact ⟨y, he.symm⟩
        obtain ⟨x, rfl⟩ := hx'
        exact ⟨x, hx, hb.injective ((hq x).trans he)⟩
    rw [hEq]
    exact (ho V hV).preimage hb.continuous
  · ext x
    rw [MonoidHom.mem_ker, ← hb.injective.eq_iff, hq, map_one, ← MonoidHom.mem_ker, ← he]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hj t).symm⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, ha.injective ((hj t).trans ht)⟩

variable {K : Type*} [NontriviallyNormedField K] {k : ℕ}
  {S : Subgroup A} {T : Subgroup B} {i : H →* X} {p : X →* Y} {a : S →* X} {b : T →* Y}

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem RestrictedProjection.parameters (f : RestrictedProjection i p a b)
    {u : (Fin k → K) → H} (hu : u 0 = 1) (hn : ∀ r : ℝ, 0 < r → u '' ball 0 r ∈ 𝓝 1) :
    KernelParameters f.proj (fun v => f.incl (u v)) :=
  kernelParameters_of_embedding f.continuous f.openMap f.incl f.embedding f.exact u hu hn

theorem isOpenMap_of_section [ContinuousMul X] [ContinuousMul Y]
    (q : X →* Y) (s : Y →* X) (hs : Continuous s) (he : ∀ y, q (s y) = y) :
    IsOpenMap q := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hc : Continuous fun y => x * s ((q x)⁻¹ * y) :=
    continuous_const.mul (hs.comp (continuous_const.mul continuous_id))
  have hm : x * s ((q x)⁻¹ * q x) ∈ U := by simpa using hx
  filter_upwards [hc.continuousAt (hU.mem_nhds hm)] with y hy
  exact ⟨_, hy, by simp [he]⟩

open Global AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine J.X.left]

theorem isOpenMap_atPlace (v : Place F) : IsOpenMap (atPlace F G v) :=
  isOpenMap_of_section (atPlace F G v).toMonoidHom (ofPlace F G v)
    (continuous_ofPlace F G v) (atPlace_ofPlace_same F G v)

theorem isOpenMap_placeMap (π : G ⟶ J) (ho : IsOpenMap (AdelicGroupPoints.map F G J π))
    (v : Place F) : IsOpenMap (G.affinePointsTarget π (placeCompletion F v)) := by
  apply IsOpenMap.of_comp (atPlace F G v).continuous
    (fun y => ⟨ofPlace F G v y, atPlace_ofPlace_same F G v y⟩)
  have e : G.affinePointsTarget π (placeCompletion F v) ∘ atPlace F G v =
      atPlace F J v ∘ AdelicGroupPoints.map F G J π :=
    funext fun x => (atPlace_map F G π v x).symm
  exact e.symm ▸ (isOpenMap_atPlace v).comp ho

end Langlands.Stabilization.TwistedElliptic.TraceDensity
