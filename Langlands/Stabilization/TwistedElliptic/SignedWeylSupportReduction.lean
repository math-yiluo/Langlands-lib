import Langlands.Stabilization.TwistedElliptic.SignedWeylNeutral

/-! # Reduction of twisted Weyl generation to a root support computation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot Centralizer EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

/-- Restricted roots of the neutral twisted centralizer, using Labesse's
sign test for the orbits of ambient roots. -/
def SignedSupportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    (T : EndoscopicTorus L) (q : Geom L.group) (c : T.Target), T.Represents q c →
    ∀ (H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))) [IsAffineHom H.X.hom]
      (j : H ⟶ overClosure L.group) (_hj : IsClosedSubgroup j)
      (E : H ≅ identityComponent
        (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).group),
      E.hom ≫ identityComponentι _ ≫
        (full L.reductiveClosure L.twistClosure ((geomEquiv L.group).symm q)).hom = j →
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F))))
        (i : S.toGrp ⟶ H), IsMaximalTorus i → IsSplitTorus S.toGrp →
        ∀ (e : S ⟶ GeometricRoot.geometric T.R.T) (w : GeometricRoot.geometric T.Usc ⟶ S),
          i ≫ j = CommGroupScheme.groupHom e ≫ T.geomT → w ≫ e = T.fixedMap →
          roots i = {χ | ∃ a : T.OrbitRoot, a.active c ∧ e ≫ a.α = χ}

namespace SignedWeyl

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {q : Geom L.group} (M : StableModel L q) {T : EndoscopicTorus L}
  (c : T.Target)
  {S A : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
  {i : S.toGrp ⟶ overClosure (identityComponent M.I)}
  (g : A ⟶ GeometricRoot.geometric T.Usc) (e : S ⟶ GeometricRoot.geometric T.R.T) (w : GeometricRoot.geometric T.Usc ⟶ S)

/-- Apply the same reflection comparison in the two directions of the support equality. -/
theorem compare [IsAffineHom (overClosure (identityComponent M.I)).X.hom]
    (hH : IsConnectedReductive (overClosure (identityComponent M.I)))
    (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    (he : i ≫ j M = CommGroupScheme.groupHom e ≫ T.geomT) (hw : w ≫ e = T.fixedMap)
    {J : Type u} (P : RootDatum J (characterLattice S) (cocharacterLattice S))
    (hP : IsRootDatumOf i P) (hl : ∀ a : J, ∃ ν : cocharacterLattice A, ν ≫ g ≫ w = P.coroot a)
    (hsupp : roots i = {χ | ∃ a : T.OrbitRoot, a.active c ∧ e ≫ a.α = χ}) :
    (∀ b : T.OrbitRoot, b.active c → ∃ ν : cocharacterLattice A, ν ≫ g = b.prePair.2) ∧
    actions T q = Subgroup.closure (T.signedReflections c) := by
  have ht (s : rationalPoints S.toGrp) : φ M (rationalPoints.map i s) ∈ T.incl.range := by
    apply (WeylPoints.mem_range_carrier_iff T.R.t _).mp
    refine ⟨rationalPoints.map (CommGroupScheme.groupHom e) s, ?_⟩
    change (s ≫ (CommGroupScheme.groupHom e).hom.hom) ≫ T.geomT.hom.hom =
      (s ≫ i.hom.hom) ≫ (j M).hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he]
  have key (a : J) (b : T.OrbitRoot) (hb : e ≫ b.α = P.root a) :
      (∃ ν : cocharacterLattice A, ν ≫ g = b.prePair.2) ∧
      ∃ (m : rationalPoints (overClosure (identityComponent M.I))) (σ : S ≅ S),
        IsNormalizingPoint i m σ ∧ characterAut σ = P.reflection a ∧
        ∀ r, T.Reflects b.endoPair r → T.Carries T (φ M m) r := by
    obtain ⟨m, hm⟩ := hP.exists_normalizing_latticeReflectionIso i hS a
    obtain ⟨ν, hν⟩ := hl a
    rw [← Category.assoc] at hν
    have hv := prescribed_coroot (j M) e w he hw b hm hb (ν ≫ g) hν
    rw [hv] at hν
    exact ⟨⟨ν, hv⟩, m, _, hm, WeylPoints.characterAut_reflectionIso P hP.1 a,
      fun _ hr => carries_of_stable_reflection (j M) e w he hw b hm hb hν hr⟩
  have hrange := hP.2.1.trans hsupp
  have rootOf (b : T.OrbitRoot) (hb : b.active c) : ∃ a : J, e ≫ b.α = P.root a := by
    have h : e ≫ b.α ∈ Set.range P.root := by rw [hrange]; exact ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := h
    exact ⟨a, ha.symm⟩
  refine ⟨?_, le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)⟩
  · intro b hb
    obtain ⟨a, ha⟩ := rootOf b hb
    exact (key a b ha).1
  · rintro r ⟨x, hx, hr⟩
    obtain ⟨n, hn⟩ := exists_neutral M hx hr
    refine mem_of_carries P hH hi hS (injective M) ht hP ?_ hn
    intro a
    have ha : P.root a ∈ Set.range P.root := ⟨a, rfl⟩
    rw [hrange] at ha
    obtain ⟨b, hb, heq⟩ := ha
    obtain ⟨m, σ, hm, hσ, hmr⟩ := (key a b heq).2
    obtain ⟨d⟩ := T.nonempty_geom
    have hr' := T.reflects_reflection b.endoPair (d.orbitProperties.2.2 b).2
    exact ⟨m, σ, hm, hσ, _, Subgroup.subset_closure ⟨b, hb, hr'⟩, hmr _ hr'⟩
  · rintro r ⟨b, hb, hr⟩
    obtain ⟨a, ha⟩ := rootOf b hb
    obtain ⟨m, _, _, _, hm⟩ := (key a b ha).2
    exact ⟨φ M m, mem_I M m, hm r hr⟩

end SignedWeyl

open SignedWeyl

/-- Restriction of ambient roots determines both the coroot lifts and the
stable Weyl actions in the aligned situation. -/
theorem signedWeyl_of_support (hsupp : SignedSupportStatement.{u}) : SignedWeylStatement.{u} := by
  intro F _ _ L G _ θ D X _ T _ a g hg c hc
  obtain ⟨S, i, e, w, hi, he, hw, hsq⟩ := a.exists_stable_torus g hg
  let B := GroupScheme.baseChange (toAlgebraicClosure F)
  have h := X.R.coverI
  have hH := h.isConnectedReductive
  have hC := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hH.smooth
  have := hH.isAffineHom
  have := hC.smooth
  have := hC.isAffineHom
  have hb : IsSimplyConnectedDerivedCover (B.map X.R.dI) (B.map X.R.πI) :=
    h.fieldBaseChange (AlgebraicClosure F)
  have hHb := hb.isConnectedReductive
  have := hHb.isAffineHom
  have hi' : IsMaximalTorus (T := GeometricRoot.geometric S) (B.map i) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) _ S i hi.1 hi.2.1).mp hi
  have hs := X.R.maxSsc
  have hs' : IsMaximalTorus (T := GeometricRoot.geometric X.R.Ssc) (B.map X.R.s) :=
    (maximalTorusBaseChange F (AlgebraicClosure F) _ X.R.Ssc X.R.s hs.1 hs.2.1).mp hs
  have hS := Stabilization.Elliptic.DualRealization.isSplitTorus_algebraicClosure S hi.1
  have hj : IsClosedSubgroup (j X.model) :=
    ((IdentityComponent.isClosedSubgroup_identityComponentι X.model.I).comp X.model.closed).baseChange _
  have he' : B.map i ≫ j X.model = CommGroupScheme.groupHom (geomTorusMap e) ≫ T.geomT := by
    change B.map i ≫ B.map _ = B.map e ≫ B.map T.R.t
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  have hw' : geomTorusMap w ≫ geomTorusMap e = T.fixedMap := by
    rw [← geomTorusMap_comp, hw, geomTorusMap_comp]
  have hg' : B.map X.R.s ≫ B.map X.R.πI ≫ B.map X.R.dI =
      CommGroupScheme.groupHom (geomTorusMap (g ≫ w)) ≫ B.map i := by
    change B.map X.R.s ≫ B.map X.R.πI ≫ B.map X.R.dI = B.map (g ≫ w) ≫ B.map i
    rw [← B.map_comp X.R.πI, ← Functor.map_comp, ← Functor.map_comp, hsq]
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence (AlgebraicClosure F) _ hHb (GeometricRoot.geometric S)
    hS (B.map i) hi'
  have hl := StableCoroot.lift_coroot hb hs' hi' hS _ hg' hP hred
  rw [geomTorusMap_comp] at hl
  obtain ⟨E, hE⟩ := exists_iso X.model
  have hsupp' := hsupp T _ _ hc _ (j X.model) hj E hE _ (B.map i) hi' hS _ _ he' hw'
  obtain ⟨hv, hr⟩ := SignedWeyl.compare X.model c (geomTorusMap g) (geomTorusMap e)
    (geomTorusMap w) hHb hi' hS he' hw' P hP hl hsupp'
  exact ⟨hv, fun r => SetLike.ext_iff.mp hr r⟩

end Langlands.Stabilization.TwistedElliptic
