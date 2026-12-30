import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportReduction
import Langlands.Stabilization.TwistedElliptic.MarkedAmbientFrame
import Langlands.Stabilization.TwistedElliptic.MarkedOrbits
import Langlands.GroupScheme.Torus.SplitSubtorusRetract

/-! # Lifting a geometric comparison to the four tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus
open MarkedIndex (Frame points points_apply inner inner_apply pairs_iff mem_span_iff)
open FixedTate (at_comp at_base)

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T S : EndoscopicTorus L}

namespace GeometricLift

section Orbits

variable [CharZero F]

/-- A projected coroot determines the orbit, hence the norm coroot and the long condition. -/
private theorem projected_eq (a b : T.OrbitRoot) (h : a.toRoot.projected = b.toRoot.projected) :
    a.normCoroot = b.normCoroot ∧ (a.toRoot.Long ↔ b.toRoot.Long) := by
  obtain ⟨g⟩ := T.nonempty_geom
  have hp : ∀ e, g.P.toLinearMap (g.twist.N e) (g.P.coroot (g.idx a.toRoot)) =
      g.P.toLinearMap (g.twist.N e) (g.P.coroot (g.idx b.toRoot)) := by
    intro e
    rw [← g.norm_normsOf e, g.toLinearMap_eq, ← pairing_norm, ← pairing_norm,
      g.coroot_idx, g.coroot_idx, Category.assoc, Category.assoc]
    exact congrArg (latticePairing (geometric T.coinv) (g.normsOf e).1) h
  obtain ⟨n,hn⟩ := g.twist.flip.orbit_of_forall_eq _ _ hp
  have horb : (g.twist.σ ^ n) (g.idx a.toRoot) = g.idx b.toRoot := hn
  constructor
  · apply toTorusX_injective
    change a.normCoroot ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r =
      b.normCoroot ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r
    rw [g.Nc_eq _ a.norms, g.Nc_eq _ b.norms, ← horb, g.twist.Nc_pow]
  · have hr := g.resCh_pow n (g.idx a.toRoot)
    have he : (g.σ ^ n) (g.idx a.toRoot) = g.idx b.toRoot := hn
    rw [he, g.root_idx, g.root_idx] at hr
    have hr' : b.toRoot.restricted = a.toRoot.restricted := hr
    rw [Root.Long, Root.Long, hr']

private theorem selected_of_mem (κ : T.DualPoint) (a : T.OrbitRoot)
    (h : a.endoPair ∈ T.endoPairs κ) : a.value κ = a.toRoot.sign := by
  classical
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨hc,hl⟩ := projected_eq a b (congrArg Prod.snd he.symm)
  simpa only [OrbitRoot.value, Root.sign, hc, hl] using hb

/-- The two orbits over a multipliable restricted root have the same norm coroot. -/
private theorem normCoroot_double (a b : T.OrbitRoot)
    (h : a.toRoot.restricted + a.toRoot.restricted = b.toRoot.restricted) :
    a.normCoroot = b.normCoroot := by
  obtain ⟨g⟩ := T.nonempty_geom
  have := g.reduced
  obtain ⟨hs,n,hn⟩ := g.twist.orbit_of_forall_two (g.idx a.toRoot) (g.idx b.toRoot) fun e => by
    have hp := g.pairing_Nc (g.P.root (g.idx a.toRoot) + g.P.root (g.idx a.toRoot))
      (g.P.root (g.idx b.toRoot)) (by rw [resCh_add, g.root_idx, g.root_idx]; exact h) e
    rw [map_add, LinearMap.add_apply] at hp
    rw [two_mul]
    exact hp
  apply toTorusX_injective
  change a.normCoroot ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r =
    b.normCoroot ≫ geomTorusMap T.j ≫ geomTorusMap T.R.r
  rw [g.Nc_eq _ a.norms, g.Nc_eq _ b.norms, ← hn, g.twist.Nc_pow, g.twist.Nc_c _ hs]

private theorem selected_generator (κ : T.DualPoint) (x : X T.Usc) (hx : x ∈ T.preCoroots κ) :
    ∃ a : T.OrbitRoot, a.endoPair ∈ T.endoPairs κ ∧
      ((¬ a.toRoot.Long ∧ x = a.normCoroot) ∨
        (a.toRoot.Long ∧ x = a.normCoroot + a.normCoroot)) := by
  classical
  obtain ⟨g⟩ := T.nonempty_geom
  obtain ⟨a,ha⟩ := hx
  rcases ha with ⟨hv,rfl⟩ | ⟨hv,ht,rfl⟩
  · by_cases hl : a.toRoot.Long
    · obtain ⟨b,hb⟩ := hl
      obtain ⟨p,hp⟩ := g.exists_norms b
      let c : T.OrbitRoot := ⟨b,p.1,p.2,hp⟩
      have hc : ¬ c.toRoot.Long := fun h => (g.orbitProperties.2.1 c.toRoot).2.1 ⟨⟨a.toRoot,hb⟩,h⟩
      have he := normCoroot_double c a hb
      refine ⟨c, ⟨c, ?_, rfl⟩, Or.inl ⟨hc,he.symm⟩⟩
      rw [Root.sign, ite_eq_right hc, OrbitRoot.value, he]
      exact hv
    · exact ⟨a, ⟨a, by rw [Root.sign, ite_eq_right hl, hv], rfl⟩, Or.inl ⟨hl,rfl⟩⟩
  · rcases ht with ⟨b,hb⟩ | hl
    · obtain ⟨p,hp⟩ := g.exists_norms b
      let c : T.OrbitRoot := ⟨b,p.1,p.2,hp⟩
      have hl : c.toRoot.Long := ⟨a.toRoot,hb⟩
      have he := normCoroot_double a c hb
      refine ⟨c, ⟨c, ?_, rfl⟩, Or.inr ⟨hl,by rw [he]⟩⟩
      rw [Root.sign, ite_eq_left hl, OrbitRoot.value, ← he]
      exact hv
    · exact ⟨a, ⟨a, by rw [Root.sign, ite_eq_left hl, hv], rfl⟩, Or.inr ⟨hl,rfl⟩⟩

private theorem map_preLattice (B : Frame T S) (κ : T.DualPoint) (κ' : S.DualPoint)
    (h : ∀ p ∈ T.endoPairs κ, (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ S.endoPairs κ')
    (x : X T.Usc) (hx : x ∈ T.preLattice κ) : B.move x ∈ S.preLattice κ' := by
  classical
  suffices hle : T.preLattice κ ≤ (S.preLattice κ').comap B.linear.toLinearMap from hle hx
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨a,ha,he⟩ := selected_generator κ z hz
  have hv := selected_of_mem κ' (B.orbit a) (by rw [B.orbit_pair]; exact h _ ha)
  have hl : (B.orbit a).toRoot.Long ↔ a.toRoot.Long := by rw [B.orbit_root, B.long]
  change B.linear z ∈ S.preLattice κ'
  refine Submodule.subset_span ⟨B.orbit a, ?_⟩
  rcases he with ⟨hn,rfl⟩ | ⟨hy,rfl⟩
  · exact Or.inl ⟨by rw [hv,Root.sign,ite_eq_right (mt hl.mp hn)], B.orbit_coroot a⟩
  · exact Or.inr ⟨by rw [hv,Root.sign,ite_eq_left (hl.mpr hy)], Or.inr (hl.mpr hy),
      by rw [map_add]; exact congrArg₂ (· + ·) (B.orbit_coroot a) (B.orbit_coroot a)⟩

end Orbits

section Closed

variable {A C : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem range_le (hA : IsTorus A.toGrp)
    (i : overClosure A.toGrp ⟶ overClosure G) (j : overClosure C.toGrp ⟶ overClosure G)
    (hj : IsClosedSubgroup j) (h : ∀ a, ∃ b, atGeom i a = atGeom j b) :
    SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
  have : Smooth (overClosure A.toGrp).X.hom :=
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure A hA).smooth
  have : IsReduced (overClosure A.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure A.toGrp).X.hom
  apply SubgroupFunctor.range_le_of_algClosed_points hj
  intro z hz
  obtain ⟨a,rfl⟩ := SubgroupFunctor.mem_range.mp hz
  obtain ⟨b,hb⟩ := h (geomEquiv A.toGrp a)
  unfold atGeom at hb
  rw [MulEquiv.symm_apply_apply] at hb
  exact SubgroupFunctor.mem_range.mpr ⟨(geomEquiv C.toGrp).symm b, ((geomEquiv G).injective hb).symm⟩

private theorem closed_iso (hA : IsTorus A.toGrp) (hC : IsTorus C.toGrp)
    (i : overClosure A.toGrp ⟶ overClosure G) (j : overClosure C.toGrp ⟶ overClosure G)
    (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j)
    (h : ∀ a, ∃ b, atGeom i a = atGeom j b) (k : ∀ b, ∃ a, atGeom j b = atGeom i a) :
    ∃ t : geometric A ≅ geometric C, i = CommGroupScheme.groupHom t.hom ≫ j := by
  have hr := le_antisymm (range_le hA i j hj h) (range_le hC j i hi k)
  exact ⟨CommGroupScheme.isoOfGroupIso (hi.sourceIsoOfRangeEq hj hr),
    (hi.sourceIsoOfRangeEq_hom_comp hj hr).symm⟩

/-- Restrict the inner automorphism and use the given algebraic map of coinvariants. -/
private theorem comparison (hS : S.Geometric) (x : Geom L.group) (w : T.Target ≃* S.Target)
    (hx : T.Carries S x w) (e : geometric T.coinv ≅ geometric S.coinv)
    (he : ∀ a, atGeom (CommGroupScheme.groupHom e.hom) a = w a) :
    ∃ B : Frame T S, B.e = e ∧ ∀ z, S.incl (points B.t z) = x * T.incl z * x⁻¹ := by
  have h₁ (a : T.Points) : atGeom (T.geomT ≫ (inner x).hom) a = x * T.incl a * x⁻¹ := by
    rw [WeylPoints.atGeom_comp',inner_apply]
    exact congrArg (fun y => x * y * x⁻¹) (WeylPoints.onPoints_eq_atGeom T.R.t a).symm
  have h₂ (b : S.Points) : atGeom S.geomT b = S.incl b :=
    (WeylPoints.onPoints_eq_atGeom S.R.t b).symm
  obtain ⟨t,ht⟩ := closed_iso (G := L.group) T.isTorus S.isTorus (T.geomT ≫ (inner x).hom) S.geomT
    (T.isMaximalTorus_geomT.2.1.comp_iso (inner x)) S.isMaximalTorus_geomT.2.1
    (fun a => by
      obtain ⟨b,hb,_⟩ := hx.1 a
      exact ⟨b, by rw [h₁,h₂,hb]⟩)
    (fun b => by
      obtain ⟨a,ha,_⟩ := hx.2 b
      exact ⟨a, by rw [h₁,h₂,← ha]; group⟩)
  have ha (z : T.Points) : S.incl (points t z) = x * T.incl z * x⁻¹ := by
    rw [← h₁,ht,WeylPoints.atGeom_comp',h₂,points_apply]
  have ht' : geomTorusMap T.twistT.hom ≫ t.hom = t.hom ≫ geomTorusMap S.twistT.hom := by
    apply WeylPoints.hom_ext_atGeom T.isSplitTorus S.isSplitTorus
    intro z
    obtain ⟨b,hb,hb',_⟩ := hx.1 z
    rw [at_comp,at_comp]
    change points t (T.twist z) = S.twist (points t z)
    rw [hS.1 ((ha z).trans hb)]
    exact hS.1 ((ha _).trans hb')
  have hn : geomTorusMap T.norm ≫ e.hom = t.hom ≫ geomTorusMap S.norm := by
    apply WeylPoints.hom_ext_atGeom T.isSplitTorus S.isSplitTorus_coinv
    intro z
    obtain ⟨b,hb,_,hc⟩ := hx.1 z
    rw [at_comp,at_comp,at_base,at_base,he]
    change w (T.conorm z) = S.conorm (points t z)
    rw [hS.1 ((ha z).trans hb),hc]
  exact ⟨⟨t,e,ht',hn,pairs_iff L.quasiSplit.isConnectedReductive T.R.t S.R.t t (inner x) ht⟩,
    rfl,ha⟩

/-- Realize the quotient by the fixed subgroup as the closed image of the difference map. -/
private theorem quotient_iso (B : Frame T S) (hT : T.Geometric) (hS : S.Geometric) :
    ∃ c : geometric T.R.V ≅ geometric S.R.V,
      ∀ z, onPoints S.R.v (points B.t z) = points c (onPoints T.R.v z) := by
  let i := (GroupScheme.baseChange (toAlgebraicClosure F)).map T.image ≫
    CommGroupScheme.groupHom B.t.hom
  let j := (GroupScheme.baseChange (toAlgebraicClosure F)).map S.image
  have hi : IsClosedSubgroup i := (T.closedImage.baseChange (toAlgebraicClosure F)).comp_iso
    (CommGroupScheme.groupIso B.t)
  have hj : IsClosedSubgroup j := S.closedImage.baseChange _
  have hs (z : T.Points) : atGeom i (onPoints T.R.v z) =
      atGeom j (onPoints S.R.v (points B.t z)) := by
    dsimp only [i,j]
    rw [WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom,
      hT.2.2.2.2.2.2, hS.2.2.2.2.2.2, ← points_apply, map_mul, map_inv, B.twist_at]
  obtain ⟨c,hc⟩ := closed_iso (G := S.R.T.toGrp) T.R.torusV S.R.torusV i j hi hj
    (fun a => by
      obtain ⟨z,hz⟩ := (hT.2.2.2.1 (AlgebraicClosure F)).1 a
      change onPoints T.R.v z = a at hz
      exact ⟨onPoints S.R.v (points B.t z),by rw [← hz]; exact hs z⟩)
    (fun b => by
      obtain ⟨y,hy⟩ := (hS.2.2.2.1 (AlgebraicClosure F)).1 b
      change onPoints S.R.v y = b at hy
      obtain ⟨z,rfl⟩ := (points B.t).surjective y
      exact ⟨onPoints T.R.v z,by rw [← hy]; exact (hs z).symm⟩)
  refine ⟨c,fun z => ?_⟩
  have : Mono S.image.hom.hom := S.closedImage.mono_overHom
  apply StableIndexCount.onPoints_injective S.image
  have he := hs z
  rw [hc,WeylPoints.atGeom_comp'] at he
  unfold j at he
  rw [← WeylPoints.onPoints_eq_atGeom, ← WeylPoints.onPoints_eq_atGeom] at he
  exact he.symm

end Closed

section Sublattices

variable {A C U V : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Factor a morphism on split tori through an injection on cocharacters.
The image need not be saturated. -/
private theorem factor (hA : IsSplitTorus A.toGrp) (f : A ⟶ V) (j : C ⟶ V)
    (hj : Function.Injective fun y : cocharacterLattice C => y ≫ j)
    (h : ∀ x : cocharacterLattice A, ∃ y : cocharacterLattice C, y ≫ j = x ≫ f) :
    ∃ g : A ⟶ C, g ≫ j = f := by
  choose l hl using h
  let d : cocharacterLattice A →+ cocharacterLattice C := AddMonoidHom.mk' l (by
    intro x y
    apply hj
    change l (x + y) ≫ j = (l x + l y) ≫ j
    rw [hl, Preadditive.add_comp, Preadditive.add_comp, hl, hl])
  obtain ⟨g,hg⟩ := hA.exists_hom_of_cocharacterMap d.toIntLinearMap
  refine ⟨g,hA.hom_ext_of_cocharacters_over_field fun x => ?_⟩
  rw [← Category.assoc, hg]
  exact hl x

private theorem round_trip (hA : IsSplitTorus A.toGrp) (i : A ⟶ U) (j : C ⟶ V)
    (hi : Function.Injective fun x : cocharacterLattice A => x ≫ i)
    (t : U ≅ V) (f : A ⟶ C) (g : C ⟶ A)
    (hf : f ≫ j = i ≫ t.hom) (hg : g ≫ i = j ≫ t.inv) : f ≫ g = 𝟙 A := by
  apply hA.hom_ext_of_cocharacters_over_field
  intro x
  apply hi
  change (x ≫ f ≫ g) ≫ i = (x ≫ 𝟙 A) ≫ i
  rw [Category.assoc, Category.assoc, hg, ← Category.assoc f, hf, Category.assoc i,
    t.hom_inv_id, Category.comp_id, Category.comp_id]

private theorem lift_iso (hA : IsSplitTorus A.toGrp) (hC : IsSplitTorus C.toGrp)
    (i : A ⟶ U) (j : C ⟶ V) (t : U ≅ V)
    (hi : Function.Injective fun x : cocharacterLattice A => x ≫ i)
    (hj : Function.Injective fun y : cocharacterLattice C => y ≫ j)
    (h : ∀ x : cocharacterLattice A, ∃ y : cocharacterLattice C, y ≫ j = (x ≫ i) ≫ t.hom)
    (k : ∀ y : cocharacterLattice C, ∃ x : cocharacterLattice A, x ≫ i = (y ≫ j) ≫ t.inv) :
    ∃ b : A ≅ C, b.hom ≫ j = i ≫ t.hom := by
  obtain ⟨f,hf⟩ := factor hA (i ≫ t.hom) j hj (fun x => by rw [← Category.assoc]; exact h x)
  obtain ⟨g,hg⟩ := factor hC (j ≫ t.inv) i hi (fun y => by rw [← Category.assoc]; exact k y)
  exact ⟨⟨f,g,round_trip hA i j hi t f g hf hg,round_trip hC j i hj t.symm g f hg hf⟩,hf⟩

end Sublattices

variable [CharZero F]

private theorem cover_image (B : Frame T S) (x : X T.R.Tsc) :
    ∃ y : X S.R.Tsc, y ≫ geomTorusMap S.R.r = (x ≫ geomTorusMap T.R.r) ≫ B.t.hom := by
  obtain ⟨g⟩ := T.nonempty_geom
  obtain ⟨k⟩ := S.nonempty_geom
  exact (mem_span_iff k _).mp (B.map_span g k _ ((mem_span_iff g _).mpr ⟨x,rfl⟩))

private theorem cover_iso (B : Frame T S) :
    ∃ b : geometric T.R.Tsc ≅ geometric S.R.Tsc,
      b.hom ≫ geomTorusMap S.R.r = geomTorusMap T.R.r ≫ B.t.hom :=
  lift_iso (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ T.R.maxTsc.1)
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ S.R.maxTsc.1)
    _ _ B.t T.r_injective S.r_injective (cover_image B) (cover_image B.symm)

omit [CharZero F] in
private theorem pre_injective (I : PreIndex L) :
    Function.Injective fun x : X I.P.A => x ≫ geomTorusMap (I.P.i ≫ I.T.j) := by
  intro x y h
  apply I.P.injective
  apply I.T.j_comp_injective
  change (x ≫ geomTorusMap I.P.i) ≫ geomTorusMap I.T.j = (y ≫ geomTorusMap I.P.i) ≫ geomTorusMap I.T.j
  rw [Category.assoc,Category.assoc,← geomTorusMap_comp]
  exact h

private theorem pre_image (I J : PreIndex L) (B : Frame I.T J.T)
    (h : ∀ p ∈ I.T.endoPairs I.κ, (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ J.T.endoPairs J.κ)
    (b : geometric I.T.R.Tsc ≅ geometric J.T.R.Tsc)
    (hb : b.hom ≫ geomTorusMap J.T.R.r = geomTorusMap I.T.R.r ≫ B.t.hom) (x : X I.P.A) :
    ∃ y : X J.P.A, y ≫ geomTorusMap (J.P.i ≫ J.T.j) =
      (x ≫ geomTorusMap (I.P.i ≫ I.T.j)) ≫ b.hom := by
  have hx := (I.P.image _).mpr ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := (J.P.image _).mp (map_preLattice B I.κ J.κ h _ hx)
  refine ⟨y,J.T.r_injective ?_⟩
  have he := B.move_spec (x ≫ geomTorusMap I.P.i)
  rw [← hy] at he
  change (y ≫ geomTorusMap J.P.i) ≫ geomTorusMap J.T.j ≫ geomTorusMap J.T.R.r =
    ((x ≫ geomTorusMap I.P.i) ≫ geomTorusMap I.T.j ≫ geomTorusMap I.T.R.r) ≫ B.t.hom at he
  change (y ≫ geomTorusMap (J.P.i ≫ J.T.j)) ≫ geomTorusMap J.T.R.r =
    ((x ≫ geomTorusMap (I.P.i ≫ I.T.j)) ≫ b.hom) ≫ geomTorusMap J.T.R.r
  simp only [geomTorusMap_comp, Category.assoc, hb] at he ⊢
  exact he

private theorem pre_iso (I J : PreIndex L) (B : Frame I.T J.T)
    (h : ∀ p, p ∈ I.T.endoPairs I.κ ↔ (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ J.T.endoPairs J.κ)
    (b : geometric I.T.R.Tsc ≅ geometric J.T.R.Tsc)
    (hb : b.hom ≫ geomTorusMap J.T.R.r = geomTorusMap I.T.R.r ≫ B.t.hom) :
    ∃ a : geometric I.P.A ≅ geometric J.P.A,
      a.hom ≫ geomTorusMap (J.P.i ≫ J.T.j) = geomTorusMap (I.P.i ≫ I.T.j) ≫ b.hom := by
  refine lift_iso (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ I.P.torus)
    (Elliptic.DualRealization.isSplitTorus_algebraicClosure _ J.P.torus)
    _ _ b (pre_injective I) (pre_injective J) (pre_image I J B (fun p => (h p).mp) b hb)
    (pre_image J I B.symm ?_ b.symm ?_)
  · intro p hp
    rw [h]
    simp only [MarkedIndex.Frame.symm, Iso.symm_inv, Iso.symm_hom, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    exact hp
  · change b.inv ≫ geomTorusMap I.T.R.r = geomTorusMap J.T.R.r ≫ B.t.inv
    apply (cancel_epi b.hom).mp
    rw [b.hom_inv_id_assoc, ← Category.assoc b.hom, hb, Category.assoc,
      B.t.hom_inv_id, Category.comp_id]

end GeometricLift

open GeometricLift in
/-- A geometric comparison of good indices lifts to all four tori of the resolutions. -/
theorem geometricLift : LiftStatement.{u} := by
  intro F _ _ L I J hI hJ w hw
  obtain ⟨⟨x,hx⟩,⟨e,he,hp⟩,_⟩ := hw
  obtain ⟨B,rfl,ha⟩ := comparison hJ.2.1 x w hx e he
  obtain ⟨b,hb⟩ := cover_iso B
  obtain ⟨a,hi⟩ := pre_iso I J B hp b hb
  obtain ⟨c,hc⟩ := quotient_iso B hI.2.1 hJ.2.1
  refine ⟨⟨x,hx,CommGroupScheme.groupIso B.t,CommGroupScheme.groupIso a,
    CommGroupScheme.groupIso b,CommGroupScheme.groupIso c,ha,?_,?_,?_,hc⟩⟩
  · intro z
    exact (B.norm_at z).symm.trans (he _)
  · intro z
    have hz := congrArg (fun g => atGeom (CommGroupScheme.groupHom g) z) hb
    simp only [at_comp,at_base] at hz
    exact hz
  · intro z
    have hz := congrArg (fun g => atGeom (CommGroupScheme.groupHom g) z) hi
    simp only [at_comp,at_base] at hz
    exact hz

end Langlands.Stabilization.TwistedElliptic
