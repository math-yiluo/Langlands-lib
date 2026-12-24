import Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

/-! # Changing the representative of an endoscopic pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1 EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

namespace EllipticEndoscopy

variable (A B : EllipticEndoscopy L)

/-- The ambient edge of the three-term pre-endoscopic complex. -/
def edge (z : A.E.torus.R.AmbientH0) : A.I.Space :=
  toPre A.D.torus (A.E.torus.R.ambientToClasses z)

/-- Transport of the adelic abelianization via the pre-endoscopic complex. -/
def CommonEdge (D : TwistedInnerForm θ L) (C : A.I.Space ≃ₜ* B.I.Space) : Prop :=
  ∀ g z, B.E.torus.HasInnerAb D g z →
    ∃ x, A.E.torus.HasInnerAb D g x ∧ C (A.edge x) = B.edge z

end EllipticEndoscopy

/-- Naturality of stable centralizers and of the ambient abelianization in IV.3. -/
def EndoscopicChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A B : EllipticEndoscopy L),
    (∀ (e : A.M.group ≅ B.M.group) (p x : Geom A.M.group), x ∈ A.stableGroup p →
      onPoints e.hom x ∈ B.stableGroup (onPoints e.hom p)) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (_ : IsConnectedReductive G) {θ : G ≅ G}
      (D : TwistedInnerForm θ L) (w : A.I.TorusMap B.I) C,
      A.I.Transports B.I w C → A.CommonEdge B D C

namespace EllipticEndoscopy

variable {A B K : EllipticEndoscopy L} {w : A.I.TorusMap B.I} {v : B.I.TorusMap K.I}
  {e : A.M.group ≅ B.M.group} {d : B.M.group ≅ K.M.group}

set_option maxHeartbeats 1400000 in
theorem Carries.matches (h : A.Carries B w) (hG : IsConnectedReductive G)
    (hc : EndoscopicChangeStatement.{u}) {ω : Character G} (hm : A.Matches D ω) : B.Matches D ω := by
  obtain ⟨C,hC,hχ⟩ := h
  intro g z hz
  obtain ⟨x,hx,hxz⟩ := (hc A B).2 hG D w C hC g z hz
  exact (B.D.descends _).symm.trans ((congrArg B.D.character hxz.symm).trans
    ((hχ _).trans ((A.D.descends _).trans (hm g x hx))))

theorem Carries.matches_iff (h : A.Carries B w) (hG : IsConnectedReductive G)
    (hc : EndoscopicChangeStatement.{u}) (ht : EndoscopicTransportStatement.{u})
    (D : TwistedInnerForm θ L) (ω : Character G) : A.Matches D ω ↔ B.Matches D ω :=
  ⟨h.matches hG hc,(h.symm ht).matches hG hc⟩

theorem Stable.map {p q : Geom A.M.group} (h : A.Stable p q)
    (hc : EndoscopicChangeStatement.{u}) (e : A.M.group ≅ B.M.group) :
    B.Stable (onPoints e.hom p) (onPoints e.hom q) := by
  obtain ⟨x,hx,hσ⟩ := h
  refine ⟨onPoints e.hom x,?_,fun σ => ?_⟩
  · rw [← hx, map_mul, map_mul, map_inv]
  · rw [← onPoints_smul, ← map_inv, ← map_mul]
    exact (hc A B).1 e p _ (hσ σ)

theorem inverse_apply (e : A.M.group ≅ B.M.group) (p : Geom A.M.group) :
    onPoints e.inv (onPoints e.hom p) = p := by
  rw [← StableIndexCount.onPoints_comp, e.hom_inv_id]
  change p ≫ 𝟙 _ = p
  rw [Category.comp_id]

theorem Compatible.symm (h : A.Compatible B w e) : B.Compatible A w.symm e.symm := by
  obtain ⟨y,hy⟩ := h
  refine ⟨(onPoints e.inv y)⁻¹,fun a => ?_⟩
  have k := congrArg (onPoints e.inv) (hy (w.symm a))
  rw [inverse_apply, w.apply_symm_apply, map_mul, map_mul, map_inv] at k
  rw [k]
  change onPoints e.inv (B.M.incl a) = _
  group

theorem Compatible.trans (h : A.Compatible B w e) (k : B.Compatible K v d) :
    A.Compatible K (w.trans v) (e ≪≫ d) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := k
  refine ⟨onPoints d.hom y * z,fun a => ?_⟩
  rw [Iso.trans_hom, StableIndexCount.onPoints_comp, hy, map_mul, map_mul, map_inv, hz,
    MulEquiv.trans_apply]
  group

/-- Conjugation by a comparison of the marked tori. -/
def Carries.push (h : A.Carries B w) (ht : EndoscopicTransportStatement.{u})
    (r : A.Aut) : B.Aut :=
  ⟨(w.symm.trans r.val).trans w,(B.mem_aut ht _).mpr
    (((h.symm ht).trans ((A.mem_aut ht _).mp r.property) ht).trans h ht)⟩

def Carries.autEquiv (h : A.Carries B w) (ht : EndoscopicTransportStatement.{u}) :
    A.Aut ≃* B.Aut where
  toFun := h.push ht
  invFun := (h.symm ht).push ht
  left_inv r := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro a
    change w.symm (w (r.val (w.symm (w a)))) = _
    rw [w.symm_apply_apply, w.symm_apply_apply]
  right_inv r := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro a
    change w (w.symm (r.val (w (w.symm a)))) = _
    rw [w.apply_symm_apply, w.apply_symm_apply]
  map_mul' r s := by
    apply Subtype.ext
    apply MulEquiv.ext
    intro a
    change w (r.val (s.val (w.symm a))) = w (r.val (w.symm (w (s.val (w.symm a)))))
    rw [w.symm_apply_apply]

theorem Carries.push_inner (h : A.Carries B w) (ht : EndoscopicTransportStatement.{u})
    (hy : EndoscopicWeylStatement.{u}) (hs : EndoscopicEquivalenceStatement.{u})
    (r : A.Aut) (hr : r ∈ A.inner) : h.push ht r ∈ B.inner := by
  obtain ⟨x,hx⟩ := (((hy A.I.T A.geometric A.orbits).2 A.D.κ A.system).2.2 A.H r.val).mp hr
  change Geom A.M.group at x
  obtain ⟨e,y,he⟩ := (hs A).1 B w h
  apply (((hy B.I.T B.geometric B.orbits).2 B.D.κ B.system).2.2 B.H _).mpr
  refine ⟨y⁻¹ * onPoints e.hom x * y,fun a => ?_⟩
  change _ * B.M.incl a * _ = B.M.incl (w (r.val (w.symm a)))
  have k : x * A.M.incl (w.symm a) * x⁻¹ = A.M.incl (r.val (w.symm a)) := hx _
  have t := congrArg (onPoints e.hom) k
  rw [map_mul, map_mul, map_inv, he, he, w.apply_symm_apply] at t
  calc
    _ = y⁻¹ * (onPoints e.hom x * (y * B.M.incl a * y⁻¹) * (onPoints e.hom x)⁻¹) * y := by group
    _ = _ := by rw [t]; group

theorem Carries.outerIndex_eq (h : A.Carries B w) (ht : EndoscopicTransportStatement.{u})
    (hy : EndoscopicWeylStatement.{u}) (hs : EndoscopicEquivalenceStatement.{u}) :
    A.outerIndex = B.outerIndex := by
  let f := h.autEquiv ht
  have hm : A.inner.map f.toMonoidHom = B.inner := by
    ext r
    constructor
    · rintro ⟨s,hs',rfl⟩
      exact h.push_inner ht hy hs s hs'
    · intro hr
      exact ⟨f.symm r,(h.symm ht).push_inner ht hy hs r hr,f.apply_symm_apply r⟩
  exact (A.inner.index_map_equiv f).symm.trans (congrArg Subgroup.index hm)

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
