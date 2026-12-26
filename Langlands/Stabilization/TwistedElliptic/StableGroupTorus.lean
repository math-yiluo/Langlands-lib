import Langlands.Stabilization.TwistedElliptic.StableGroupTransport
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # The marked torus and the stable centralizer in an endoscopic group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Centralizer Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableGroupTorus

variable {k : Type u} [Field k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A connected family of points through the identity lies in the identity component. -/
theorem neutral_lift {H : GroupScheme (Spec (CommRingCat.of k))} [Smooth H.X.hom]
    [IsAffineHom H.X.hom] {V : Over (Spec (CommRingCat.of k))} [ConnectedSpace V.left]
    (y : V ⟶ H.X) (e : pt ⟶ V) (he : e ≫ y = 1) :
    ∃ d : V ⟶ (identityComponent H).X, d ≫ (identityComponentι H).hom.hom = y := by
  have hr : Set.range y.left ⊆ Set.range (identityComponentι H).hom.hom.left := by
    rw [IdentityComponent.range_identityComponentι]
    apply (isConnected_range y.left.continuous).isPreconnected.subset_connectedComponent
    let a : (pt).left := IsLocalRing.closedPoint k
    refine ⟨e.left a, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, he, CategoryTheory.Hom.one_def,
      Over.comp_left, Scheme.Hom.comp_apply, IdentityComponent.unit_left_apply]
  exact ⟨FiniteEtaleImage.liftOver _ y hr, FiniteEtaleImage.liftOver_fac _ _ _⟩

variable {G : GroupScheme (Spec (CommRingCat.of k))} {T : CommGroupScheme (Spec (CommRingCat.of k))}

theorem torus_commute (j : T.toGrp ⟶ G) {U : Over (Spec (CommRingCat.of k))} (x y : U ⟶ T.toGrp.X) :
    Commute (x ≫ j.hom.hom) (y ≫ j.hom.hom) := by
  change (x ≫ j.hom.hom) * (y ≫ j.hom.hom) = (y ≫ j.hom.hom) * (x ≫ j.hom.hom)
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm x y]

/-- The torus lies in the full centralizer of each of its points. -/
theorem torus_mem_full (hG : IsConnectedReductive G) (j : T.toGrp ⟶ G) (b : rationalPoints T.toGrp) :
    j.hom.hom ∈ (SubgroupFunctor.range (full hG (Iso.refl G) (rationalPoints.map j b)).hom).carrier
      T.toGrp.X := by
  rw [(full hG (Iso.refl G) _).represents.2, mem_endomorphismFixedSubgroup, adjointAt,
    Iso.trans_hom, Grp.comp_hom_hom, Iso.refl_hom, Grp.id_hom_hom, Category.id_comp,
    comp_innerIso_hom]
  have hc : G.constantPoint (rationalPoints.map j b) T.toGrp.X =
      GroupScheme.constantPoint T.toGrp b T.toGrp.X ≫ j.hom.hom := by
    rw [rationalPoints.map_apply]
    rfl
  have hcomm := (torus_commute j (GroupScheme.constantPoint T.toGrp b T.toGrp.X) (𝟙 _)).eq
  rw [Category.id_comp] at hcomm
  rw [hc, hcomm, mul_inv_cancel_right]

variable [CharZero k]

/-- A point of a torus lies in the stable centralizer of each point of the torus. -/
theorem torus_mem_stablePoints (hG : IsConnectedReductive G) {j : T.toGrp ⟶ G}
    (hj : IsMaximalTorus j) (s b : rationalPoints T.toGrp) :
    rationalPoints.map j s ∈ stablePoints hG (Iso.refl G) (rationalPoints.map j b) := by
  apply (stableCentralizer hG (Iso.refl G) _).2.2.2.2.2.1
  set C := full hG (Iso.refl G) (rationalPoints.map j b)
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp (torus_mem_full hG j b)
  have : ConnectedSpace T.toGrp.X.left := hj.1.connectedSpace
  have he : (1 : pt ⟶ T.toGrp.X) ≫ y = 1 := by
    apply C.represents.1.right_cancellation
    rw [Category.assoc, hy, MonObj.one_comp, MonObj.one_comp]
  obtain ⟨d, hd⟩ := neutral_lift y 1 he
  refine ⟨s ≫ d, ?_⟩
  change (s ≫ d) ≫ (identityComponentι C.group).hom.hom ≫ C.hom.hom.hom = s ≫ j.hom.hom
  rw [Category.assoc, ← Category.assoc d, hd, hy]

omit [CharZero k] in
/-- A rational point centralizing the rational points of a maximal torus lies in it. -/
theorem exists_of_commute (hG : IsConnectedReductive G) {j : T.toGrp ⟶ G}
    (hj : IsMaximalTorus j) [IsAlgClosed k] (m : rationalPoints G)
    (hm : ∀ s : rationalPoints T.toGrp, m * rationalPoints.map j s * m⁻¹ = rationalPoints.map j s) :
    ∃ s, rationalPoints.map j s = m := by
  have := hG.smooth
  have := hG.isAffineHom
  have hTs : Smooth T.toGrp.X.hom := hj.1.smooth
  have : IsReduced T.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      k T.toGrp.X.left T.toGrp.X.hom
  have hcen : m ∈ (torusCentralizer j).carrier pt := by
    intro V a t
    let f : T.toGrp.X ⟶ G.X := G.constantPoint m T.toGrp.X * j.hom.hom
    let g : T.toGrp.X ⟶ G.X := j.hom.hom * G.constantPoint m T.toGrp.X
    have hfg : f = g := by
      apply hom_ext_rationalPoints
      intro z
      simp only [f, g, MonObj.comp_mul, constantPoint_naturality]
      have h := hm z
      rw [rationalPoints.map_apply] at h
      rw [constantPoint_self]
      exact mul_inv_eq_iff_eq_mul.mp h
    have h := congrArg (fun q => t ≫ q) hfg
    simp only [f, g, MonObj.comp_mul, constantPoint_naturality] at h
    have ha : a ≫ m = G.constantPoint m V := by
      rw [← G.constantPoint_naturality m a, constantPoint_self]
    rw [ha]
    exact h
  rw [maximalTorusCentralizer k G hG T j hj] at hcen
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hcen
  exact ⟨s, by rw [rationalPoints.map_apply, hs]⟩

omit [CharZero k] in
theorem constantPoint_map (j : T.toGrp ⟶ G) (s : rationalPoints T.toGrp)
    (U : Over (Spec (CommRingCat.of k))) :
    G.constantPoint (rationalPoints.map j s) U = GroupScheme.constantPoint T.toGrp s U ≫ j.hom.hom := by
  rw [rationalPoints.map_apply]
  rfl

omit [CharZero k] in
/-- The group-scheme isomorphism underlying an isomorphism of commutative group schemes. -/
def toGrpIso (e : T ≅ T) : T.toGrp ≅ T.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

omit [CharZero k] in
/-- A conjugation carrying the torus to itself acts on its rational points. -/
theorem conj_map_of_eq {j : T.toGrp ⟶ G} {x : rationalPoints G} {e : T ≅ T}
    (he : j ≫ (G.innerIso x).hom = CommGroupScheme.groupHom e.hom ≫ j)
    (s : rationalPoints T.toGrp) :
    x * rationalPoints.map j s * x⁻¹ =
      rationalPoints.map j (rationalPoints.mapEquiv (toGrpIso e) s) := by
  have h : s ≫ (j ≫ (G.innerIso x).hom).hom.hom =
      s ≫ (CommGroupScheme.groupHom e.hom ≫ j).hom.hom := by rw [he]
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self, Grp.comp_hom_hom,
    ← Category.assoc] at h
  rw [rationalPoints.mapEquiv_apply, rationalPoints.map_apply, rationalPoints.map_apply,
    rationalPoints.map_apply]
  exact h

/-- A conjugator between two points of a maximal torus, corrected by the identity
component of the centralizer of the target, normalizes the torus. -/
theorem exists_normalize [IsAlgClosed k] (hG : IsConnectedReductive G) {j : T.toGrp ⟶ G}
    (hj : IsMaximalTorus j) {s₁ b : rationalPoints T.toGrp} {g : rationalPoints G}
    (hg : g * rationalPoints.map j s₁ * g⁻¹ = rationalPoints.map j b) :
    ∃ h ∈ stablePoints hG (Iso.refl G) (rationalPoints.map j b),
      h * rationalPoints.map j b * h⁻¹ = rationalPoints.map j b ∧
      ∃ e : T ≅ T, j ≫ (G.innerIso (h * g)).hom = CommGroupScheme.groupHom e.hom ≫ j := by
  have := hG.smooth
  have := hG.isAffineHom
  have : ConnectedSpace T.toGrp.X.left := hj.1.connectedSpace
  have hmem (U : Over (Spec (CommRingCat.of k))) (x : U ⟶ G.X) :
      x ∈ (endomorphismFixedSubgroup (adjointAt (Iso.refl G) (rationalPoints.map j b)).hom).carrier U ↔
        G.constantPoint (rationalPoints.map j b) U * x *
          (G.constantPoint (rationalPoints.map j b) U)⁻¹ = x := by
    rw [mem_endomorphismFixedSubgroup, adjointAt, Iso.trans_hom, Grp.comp_hom_hom, Iso.refl_hom,
      Grp.id_hom_hom, Category.id_comp, comp_innerIso_hom]
  have hjle : SubgroupFunctor.range j ≤
      endomorphismFixedSubgroup (adjointAt (Iso.refl G) (rationalPoints.map j b)).hom := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hmem, constantPoint_map, (torus_commute j _ y).eq, mul_inv_cancel_right]
  have hj'le : SubgroupFunctor.range (j ≫ (G.innerIso g).hom) ≤
      endomorphismFixedSubgroup (adjointAt (Iso.refl G) (rationalPoints.map j b)).hom := by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hmem, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, ← hg, constantPoint_mul,
      constantPoint_mul, constantPoint_inv, constantPoint_map]
    have hc := (torus_commute j (GroupScheme.constantPoint T.toGrp s₁ U) y).eq
    calc _ = G.constantPoint g U * ((GroupScheme.constantPoint T.toGrp s₁ U ≫ j.hom.hom) * (y ≫ j.hom.hom)) *
          (GroupScheme.constantPoint T.toGrp s₁ U ≫ j.hom.hom)⁻¹ * (G.constantPoint g U)⁻¹ := by group
      _ = _ := by rw [hc]; group
  set C := full hG (Iso.refl G) (rationalPoints.map j b)
  let ιC := identityComponentι C.group ≫ C.hom
  have hι : IsClosedSubgroup ιC :=
    (IdentityComponent.isClosedSubgroup_identityComponentι C.group).comp C.closed
  let j₀ := IdentityComponent.factor C.group (C.represents.factorHom j hjle)
  let j₀' := IdentityComponent.factor C.group (C.represents.factorHom _ hj'le)
  have h₀ : j₀ ≫ ιC = j := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp]
  have h₀' : j₀' ≫ ιC = j ≫ (G.innerIso g).hom := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp]
  have hj₀ : IsMaximalTorus j₀ := IsMaximalTorus.of_comp hι (by rw [h₀]; exact hj)
  have hj₀' : IsMaximalTorus j₀' :=
    IsMaximalTorus.of_comp hι (by rw [h₀']; exact hj.comp_iso (G.innerIso g))
  obtain ⟨g₀, e, he⟩ := maximalTorusConjugacy k (identityComponent C.group) T T j₀' j₀ hj₀' hj₀
  refine ⟨g₀ ≫ ιC.hom.hom, ?_, ?_, e, ?_⟩
  · apply (stableCentralizer hG (Iso.refl G) _).2.2.2.2.2.1
    exact ⟨g₀, rfl⟩
  · have hr : g₀ ≫ ιC.hom.hom ∈ (SubgroupFunctor.range C.hom).carrier pt :=
      SubgroupFunctor.mem_range.mpr ⟨g₀ ≫ (identityComponentι C.group).hom.hom, by
        rw [Category.assoc]; rfl⟩
    rw [C.represents.2, hmem, constantPoint_self, mul_inv_eq_iff_eq_mul] at hr
    rw [← hr, mul_inv_cancel_right]
  · rw [innerIso_mul_hom, ← Category.assoc, ← h₀', Category.assoc, ← innerIso_hom_comp ιC g₀,
      ← Category.assoc, he, Category.assoc, h₀]

end StableGroupTorus

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

private theorem geomMaximal :
    IsMaximalTorus (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj A.I.T.coinv)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.H.i) := by
  have := A.M.reductive.smooth
  have := A.M.reductive.isAffineHom
  exact maximalTorusBaseChangeForward F (AlgebraicClosure F) A.M.group _ A.H.i A.H.maximal

private theorem symm_incl (a : A.I.T.Target) : (geomEquiv A.M.group).symm (A.M.incl a) =
    rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.H.i)
      ((geomEquiv A.I.T.coinv.toGrp).symm a) :=
  geomEquiv_symm_onPoints A.H.i a

private theorem symm_incl_apply
    (s : rationalPoints ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj A.I.T.coinv).toGrp) :
    (geomEquiv A.M.group).symm (onPoints A.H.i (geomEquiv A.I.T.coinv.toGrp s)) =
      rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.H.i) s :=
  (geomEquiv_symm_onPoints A.H.i (geomEquiv A.I.T.coinv.toGrp s)).trans
    (congrArg (rationalPoints.map _) ((geomEquiv A.I.T.coinv.toGrp).symm_apply_apply s))

/-- The marked torus lies in the stable centralizer of each of its points. -/
theorem incl_mem_stableGroup (a b : A.I.T.Target) :
    A.M.incl a ∈ A.stableGroup (A.M.incl b) := by
  rw [mem_stableGroup_iff, symm_incl, symm_incl]
  exact StableGroupTorus.torus_mem_stablePoints A.geomReductive A.geomMaximal _ _

/-- A geometric point centralizing the marked torus lies in it. -/
theorem exists_incl_of_acts_one {m : Geom A.M.group} (hm : A.H.Acts m 1) :
    ∃ b, A.M.incl b = m := by
  obtain ⟨s, hs⟩ := StableGroupTorus.exists_of_commute A.geomReductive A.geomMaximal
    ((geomEquiv A.M.group).symm m) (fun s => by
      have h := congrArg (geomEquiv A.M.group).symm (hm (geomEquiv A.I.T.coinv.toGrp s))
      rw [map_mul, map_mul, map_inv, MulAut.one_apply, symm_incl_apply] at h
      exact h)
  refine ⟨geomEquiv A.I.T.coinv.toGrp s, ?_⟩
  apply (geomEquiv A.M.group).symm.injective
  exact (A.symm_incl_apply s).trans hs

private theorem symm_onPoints_i (a : A.E.torus.Target) :
    (geomEquiv A.M.group).symm (onPoints A.H.i a) =
      rationalPoints.map ((GroupScheme.baseChange (toAlgebraicClosure F)).map A.H.i)
        ((geomEquiv A.E.torus.coinv.toGrp).symm a) :=
  geomEquiv_symm_onPoints A.H.i a

/-- A conjugator between two points of the marked torus can be corrected by the
connected centralizer of the target so that it normalizes the torus. -/
theorem torus_normalize {c₁ c₂ : A.I.T.Target} {g : Geom A.M.group}
    (hg : g * A.M.incl c₁ * g⁻¹ = A.M.incl c₂) :
    ∃ h ∈ A.stableGroup (A.M.incl c₂), h * A.M.incl c₂ * h⁻¹ = A.M.incl c₂ ∧
      ∃ ω : MulAut A.I.T.Target, A.H.Acts (h * g) ω := by
  have hg' := congrArg (geomEquiv A.M.group).symm hg
  rw [map_mul, map_mul, map_inv, symm_incl, symm_incl] at hg'
  obtain ⟨h, hh, hc, e, he⟩ :=
    StableGroupTorus.exists_normalize A.geomReductive A.geomMaximal hg'
  refine ⟨geomEquiv A.M.group h, ?_, ?_, ?_⟩
  · rw [mem_stableGroup_iff, symm_incl, MulEquiv.symm_apply_apply]
    exact hh
  · apply (geomEquiv A.M.group).symm.injective
    rw [map_mul, map_mul, map_inv, symm_incl, MulEquiv.symm_apply_apply]
    exact hc
  · let ω : MulAut A.I.T.Target := (geomEquiv A.E.torus.coinv.toGrp).symm.trans
      ((rationalPoints.mapEquiv (StableGroupTorus.toGrpIso e)).trans
        (geomEquiv A.E.torus.coinv.toGrp))
    refine ⟨ω, fun a => ?_⟩
    apply (geomEquiv A.M.group).symm.injective
    have k := StableGroupTorus.conj_map_of_eq he ((geomEquiv A.E.torus.coinv.toGrp).symm a)
    have e1 := congrArg (fun X => (h * (geomEquiv A.M.group).symm g) * X *
      (h * (geomEquiv A.M.group).symm g)⁻¹) (A.symm_onPoints_i a)
    have e2 : (geomEquiv A.M.group).symm (onPoints A.H.i (ω a)) = _ :=
      (A.symm_onPoints_i _).trans (congrArg (rationalPoints.map _)
        ((geomEquiv A.E.torus.coinv.toGrp).symm_apply_apply _))
    refine Eq.trans ?_ (k.trans e2.symm)
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]
    exact e1

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
