import Langlands.Stabilization.TwistedElliptic.EndoscopicTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport

/-! # Inverse and composite of geometric comparisons of pre-endoscopic indices -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F]

section Points

variable {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem atGeom_id (x : Geom G) : atGeom (𝟙 (overClosure G)) x = x := by
  simp only [atGeom]
  exact (geomEquiv G).apply_symm_apply x

theorem geomIso_apply_symm (e : overClosure G ≅ overClosure H) (x : Geom H) :
    geomIso e (geomIso e.symm x) = x := (geomIso e).apply_symm_apply x

theorem geomIso_symm_apply (e : overClosure G ≅ overClosure H) (x : Geom G) :
    geomIso e.symm (geomIso e x) = x := (geomIso e).symm_apply_apply x

end Points

variable [NumberField F] {L : QuasiSplitChart F}

namespace PreIndex

variable {I J K : PreIndex L}

/-- Conjugation of automorphisms of the first quotient torus into the second. -/
def conjHom (w : I.TorusMap J) : MulAut I.T.Target →* MulAut J.T.Target where
  toFun r := w.symm.trans (r.trans w)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

omit [NumberField F] in
@[simp] theorem conjHom_apply (w : I.TorusMap J) (r : MulAut I.T.Target) (a : J.T.Target) :
    conjHom w r a = w (r (w.symm a)) := rfl

omit [NumberField F] in
theorem atGeom_inv {w : I.TorusMap J} {e : geometric I.T.coinv ≅ geometric J.T.coinv}
    (he : ∀ a, atGeom (CommGroupScheme.groupHom e.hom) a = w a) (a : J.T.Target) :
    atGeom (CommGroupScheme.groupHom e.inv) a = w.symm a := by
  apply w.injective
  rw [MulEquiv.apply_symm_apply, ← he, ← WeylPoints.atGeom_comp']
  change atGeom (CommGroupScheme.groupHom (e.inv ≫ e.hom)) a = a
  rw [e.inv_hom_id]
  exact atGeom_id a

omit [NumberField F] in
theorem MatchesRoots.conj_mem {w : I.TorusMap J} (h : I.MatchesRoots J w)
    {r : MulAut I.T.Target} (hr : r ∈ I.Weyl) : conjHom w r ∈ J.Weyl := by
  obtain ⟨e, he, hp⟩ := h
  suffices hle : I.Weyl ≤ J.Weyl.comap (conjHom w) from hle hr
  apply (Subgroup.closure_le _).mpr
  rintro s ⟨p, hpI, hs⟩
  refine Subgroup.subset_closure ⟨(e.inv ≫ p.1, p.2 ≫ e.hom), (hp p).mp hpI, ?_⟩
  intro a
  rw [conjHom_apply, hs, map_div, MulEquiv.apply_symm_apply]
  congr 1
  change w (atGeom (CommGroupScheme.groupHom (p.1 ≫ p.2)) (w.symm a)) =
    atGeom (CommGroupScheme.groupHom (e.inv ≫ (p.1 ≫ p.2) ≫ e.hom)) a
  change _ = atGeom (CommGroupScheme.groupHom e.inv ≫ CommGroupScheme.groupHom (p.1 ≫ p.2) ≫
    CommGroupScheme.groupHom e.hom) a
  rw [WeylPoints.atGeom_comp', WeylPoints.atGeom_comp', he, atGeom_inv he]

omit [NumberField F] in
theorem MatchesRoots.symm {w : I.TorusMap J} (h : I.MatchesRoots J w) :
    J.MatchesRoots I w.symm := by
  obtain ⟨e, he, hp⟩ := h
  refine ⟨e.symm, atGeom_inv he, fun p => ?_⟩
  have := hp (e.hom ≫ p.1, p.2 ≫ e.inv)
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] at this ⊢
  exact this.symm

omit [NumberField F] in
theorem MatchesRoots.trans {w : I.TorusMap J} {v : J.TorusMap K} (h : I.MatchesRoots J w)
    (k : J.MatchesRoots K v) : I.MatchesRoots K (w.trans v) := by
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨e', he', hp'⟩ := k
  refine ⟨e ≪≫ e', fun a => ?_, fun p => ?_⟩
  · change atGeom (CommGroupScheme.groupHom e.hom ≫ CommGroupScheme.groupHom e'.hom) a = _
    rw [WeylPoints.atGeom_comp', he, he']
    rfl
  · refine (hp p).trans ?_
    refine (hp' _).trans ?_
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]

omit [NumberField F] in
theorem discrepancy_symm (w : I.TorusMap J) (σ : Gal F) :
    J.discrepancy I w.symm σ = conjHom w.symm (I.discrepancy J w σ)⁻¹ := by
  apply MulEquiv.ext
  intro a
  simp only [discrepancy, conjHom_apply, MulAut.inv_def, MulEquiv.trans_apply,
    MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.symm_apply_apply]

omit [NumberField F] in
theorem discrepancy_trans (w : I.TorusMap J) (v : J.TorusMap K) (σ : Gal F) :
    I.discrepancy K (w.trans v) σ = conjHom v (I.discrepancy J w σ) * J.discrepancy K v σ := by
  apply MulEquiv.ext
  intro a
  simp only [discrepancy, conjHom_apply, MulAut.mul_apply, MulAut.inv_def, MulEquiv.trans_apply,
    MulEquiv.symm_trans_apply, MulEquiv.symm_apply_apply]

omit [NumberField F] in
theorem Related.symm {w : I.TorusMap J} (h : I.Related J w) : J.Related I w.symm := by
  obtain ⟨⟨x, hx⟩, hm, hd⟩ := h
  refine ⟨⟨x⁻¹, hx.symm⟩, hm.symm, fun σ => ?_⟩
  rw [discrepancy_symm]
  exact hm.symm.conj_mem (inv_mem (hd σ))

omit [NumberField F] in
theorem Related.trans {w : I.TorusMap J} {v : J.TorusMap K} (h : I.Related J w)
    (k : J.Related K v) : I.Related K (w.trans v) := by
  obtain ⟨⟨x, hx⟩, hm, hd⟩ := h
  obtain ⟨⟨y, hy⟩, km, kd⟩ := k
  refine ⟨⟨y * x, hx.trans hy⟩, hm.trans km, fun σ => ?_⟩
  rw [discrepancy_trans]
  exact mul_mem (km.conj_mem (hd σ)) (kd σ)

namespace Lift

/-- The inverse lift, conjugating by the inverse element. -/
def symm {w : I.TorusMap J} (A : I.Lift J w) : J.Lift I w.symm where
  x := A.x⁻¹
  carries := A.carries.symm
  t := A.t.symm
  a := A.a.symm
  b := A.b.symm
  c := A.c.symm
  ambient z := by
    have h := A.ambient (geomIso A.t.symm z)
    rw [geomIso_apply_symm] at h
    rw [h, inv_inv]
    group
  target z := by
    apply w.injective
    rw [MulEquiv.apply_symm_apply, ← A.target, geomIso_apply_symm]
  cover z := by
    apply (geomIso A.t).injective
    rw [geomIso_apply_symm, ← A.cover, geomIso_apply_symm]
  pre z := by
    apply (geomIso A.b).injective
    rw [geomIso_apply_symm, ← A.pre, geomIso_apply_symm]
  quotient z := by
    apply (geomIso A.c).injective
    rw [geomIso_apply_symm, ← A.quotient, geomIso_apply_symm]

/-- The composite lift, conjugating by the product of the two elements. -/
def trans {w : I.TorusMap J} {v : J.TorusMap K} (A : I.Lift J w) (B : J.Lift K v) :
    I.Lift K (w.trans v) where
  x := B.x * A.x
  carries := A.carries.trans B.carries
  t := A.t ≪≫ B.t
  a := A.a ≪≫ B.a
  b := A.b ≪≫ B.b
  c := A.c ≪≫ B.c
  ambient z := by
    rw [InnerFormTransport.geomIso_trans, B.ambient, A.ambient]
    group
  target z := by
    rw [InnerFormTransport.geomIso_trans, B.target, A.target]
    rfl
  cover z := by
    rw [InnerFormTransport.geomIso_trans, B.cover, A.cover, InnerFormTransport.geomIso_trans]
  pre z := by
    rw [InnerFormTransport.geomIso_trans, B.pre, A.pre, InnerFormTransport.geomIso_trans]
  quotient z := by
    rw [InnerFormTransport.geomIso_trans, B.quotient, A.quotient, InnerFormTransport.geomIso_trans]

end Lift

end PreIndex

end Langlands.Stabilization.TwistedElliptic
