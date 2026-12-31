import Langlands.Stabilization.TwistedElliptic.AdelicStabilizerModel
import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReductionProof
import Langlands.AlgebraicGeometry.PointTopology.RationalLocalDensityProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof

/-! # Equality of the stabilizers away from one place under a refinement -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.AdelicPair

open GroupScheme Global Adelic AdelicGroupPoints TraceDensity
open Langlands.AlgebraicGeometry.PointTopology

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private local instance (priority := high) pointsTopology {R K : Type u} [CommRing R] [CommRing K]
    [Algebra R K] [t : TopologicalSpace K] (G : GroupScheme (Spec (CommRingCat.of R))) :
    TopologicalSpace (Lie.AffinePoints G K) :=
  @GroupScheme.affinePointsTopologicalSpace _ G (CommAlgCat.of R K) t

section Density

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
  {J H D : GroupScheme (Spec (CommRingCat.of K))}

private theorem vanishes_of_eventually [IsAffine J.X.left] (hJ : IsConnectedReductive J)
    (a : AffineCoordinateRing K J.X)
    (h : ∀ᶠ x : Lie.AffinePoints J K in 𝓝 1,
      J.affinePointEvaluation (CommAlgCat.of K K) x a = 0) : a = 0 := by
  have := hJ.smooth
  have := hJ.connectedSpace
  have := hJ.isAffineHom
  have : IsLocallyNoetherian J.X.left := LocallyOfFiniteType.isLocallyNoetherian J.X.hom
  have : IsIntegral J.X.left := CharacterLatticeProof.isIntegral_of_smooth K J.X.hom
  have : IsDomain (AffineCoordinateRing K J.X) := inferInstanceAs (IsDomain Γ(J.X.left, ⊤))
  have := smooth_affineCoordinateRing K J.X
  let e := J.affinePointsAlgebraHomeomorph (CommAlgCat.of K K)
  have he : ∀ᶠ x in 𝓝 (e 1), x a = 0 := by
    rw [← e.map_nhds_eq]
    exact h.mono fun x hx => (J.affinePointsAlgebraHomeomorph_apply _ x a).trans hx
  by_contra ha
  obtain ⟨x,hx,hn⟩ := Langlands.RingTheory.LocalFieldDensity.exists_algPoint_mem_apply_ne_zero
    (e 1).toAlgHom {x | x a = 0} he ha
  exact hn hx

private theorem range_of_eventually [IsAffine J.X.left] [IsAffine D.X.left] [IsAffine H.X.left]
    (hJ : IsConnectedReductive J) (j : J ⟶ H) (d : D ⟶ H) (hd : IsClosedSubgroup d)
    (h : ∀ᶠ x : Lie.AffinePoints J K in 𝓝 1,
      x ≫ j.hom.hom ∈ (D.affinePointsTarget d (CommAlgCat.of K K)).range)
    (x : Lie.AffinePoints J K) : x ≫ j.hom.hom ∈ (D.affinePointsTarget d (CommAlgCat.of K K)).range := by
  have : IsClosedImmersion d.hom.hom.left := hd
  rw [mem_range_affinePointsTarget_iff]
  intro a ha
  have hz : j.hom.hom.left.appTop a = 0 := by
    apply vanishes_of_eventually hJ
    exact h.mono fun y hy => (mem_range_affinePointsTarget_iff d _ _).mp hy a ha
  rw [affinePointEvaluation_postcomp, hz, map_zero]

end Density

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R S : TorusResolution i}
  {P : AdelicPair R} {Q : AdelicPair S}

private theorem projectedStab_le {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    [Algebra F K] (π : 𝔸[F] →ₐ[F] K) (z w : P.Rep)
    (h : ∀ᶠ g in 𝓝 (1 : Lie.AffinePoints P.H K),
      g ∈ P.projectedStab z π → g ∈ P.projectedStab w π) :
    P.projectedStab z π ≤ P.projectedStab w π := by
  obtain ⟨M⟩ := P.nonempty_localModel z π
  obtain ⟨N⟩ := P.nonempty_localModel w π
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := M.reductive.isAffineHom
  have : IsAffine M.J.X.left := isAffine_of_isAffineHom M.J.X.hom
  have := N.reductive.isAffineHom
  have : IsAffine N.J.X.left := isAffine_of_isAffineHom N.J.X.hom
  have : IsAffine ((GroupScheme.baseChange (algebraBaseMap F K)).obj P.H).X.left := by
    change IsAffine (Limits.pullback P.H.X.hom (algebraBaseMap F K))
    infer_instance
  have hm := (isEmbedding_modelMap K M.j M.closed).continuous.tendsto 1
  rw [map_one] at hm
  rw [← M.range, ← N.range] at h ⊢
  have he := (Lie.affineBaseChangeEquiv F K P.H K).injective
  rintro _ ⟨x,rfl⟩
  have hr := range_of_eventually M.reductive M.j N.j N.closed (by
    filter_upwards [hm.eventually h] with y hy
    obtain ⟨z,hz⟩ := hy ⟨y,rfl⟩
    exact ⟨z,he hz⟩) x
  obtain ⟨u, hu⟩ := hr
  exact ⟨u, congrArg (Lie.affineBaseChangeEquiv F K P.H K) hu⟩

private theorem stabAt_le (q : Place F) (z w : P.Rep)
    (h : ∀ᶠ g in 𝓝 (1 : PlaceGroupPoints F P.H q),
      g ∈ P.stabAt z q → g ∈ P.stabAt w q) : P.stabAt z q ≤ P.stabAt w q := by
  cases q with
  | inl a =>
    let : NontriviallyNormedField a.Completion := infiniteCompletionNontriviallyNormedField a
    exact projectedStab_le (P := P) (K := a.Completion) (adeleProjection F (.inl a)) z w h
  | inr a =>
    let : NontriviallyNormedField (FiniteCompletion F a) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F a) (WithZero (Multiplicative ℤ))
    exact projectedStab_le (P := P) (K := FiniteCompletion F a) (adeleProjection F (.inr a)) z w h

namespace Refinement

variable (r : Q.Refinement P)

theorem stabAt_le_of_away {x y : Q.Rep} {v : Place F}
    (h : away (Q.stab x) v ≤ away (Q.stab y) v) (q : Place F) (hq : q ≠ v) :
    P.stabAt (r.rep x) q ≤ P.stabAt (r.rep y) q := by
  have := Q.reductive.isAffineHom
  have : IsAffine Q.H.X.left := isAffine_of_isAffineHom Q.H.X.hom
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have ho : IsOpenMap r.proj := r.ambient.isOpenMap r.torus Q.reductive P.reductive
  have hn : Set.range r.proj ∈ 𝓝 1 := ho.isOpen_range.mem_nhds ⟨1,map_one _⟩
  have ht := (continuous_ofPlace F P.H q).tendsto 1
  rw [map_one] at ht
  apply stabAt_le
  filter_upwards [ht hn] with g hg
  intro hgz
  obtain ⟨u,hu⟩ := hg
  have hx : u ∈ Q.stab x := by
    rw [r.stab_comap, Subgroup.mem_comap]
    change r.proj u ∈ _
    rw [hu]
    exact ((P.stab_isPlacewise _).ofPlace_mem q ⟨g,hgz⟩).1
  let s := ofPlace F Q.H q (atPlace F Q.H q u)
  have hs : s ∈ away (Q.stab x) v :=
    ⟨((Q.stab_isPlacewise x).ofPlace_mem q ⟨_, (Q.stab_isPlacewise x u).mp hx q⟩).1,
      atPlace_ofPlace_of_ne F Q.H q v hq.symm _⟩
  have hy := (h hs).1
  rw [r.stab_comap] at hy
  have hy' := (P.stab_isPlacewise (r.rep y) (r.proj s)).mp hy q
  have he := congrArg (atPlace F P.H q) hu
  rw [atPlace_ofPlace_same] at he
  rw [← he, atPlace_map]
  rw [atPlace_map, show atPlace F Q.H q s = atPlace F Q.H q u from atPlace_ofPlace_same _ _ _ _] at hy'
  exact hy'

theorem away_le {x y : Q.Rep} {v : Place F}
    (h : away (Q.stab x) v ≤ away (Q.stab y) v) :
    away (P.stab (r.rep x)) v ≤ away (P.stab (r.rep y)) v := by
  rintro g ⟨hg,hv⟩
  refine ⟨(P.stab_isPlacewise _ _).mpr ?_, hv⟩
  intro q
  by_cases hq : q = v
  · subst q
    change atPlace F P.H v g = 1 at hv
    rw [hv]
    exact Subgroup.one_mem _
  exact r.stabAt_le_of_away h q hq ((P.stab_isPlacewise _ _).mp hg q)

theorem away_eq {x y : Q.Rep} {v : Place F}
    (h : away (Q.stab x) v = away (Q.stab y) v) :
    away (P.stab (r.rep x)) v = away (P.stab (r.rep y)) v :=
  le_antisymm (r.away_le h.le) (r.away_le h.ge)

end Refinement

end Langlands.Stabilization.TwistedElliptic.AdelicPair
