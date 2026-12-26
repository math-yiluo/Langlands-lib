import Langlands.Stabilization.TwistedElliptic.EndoscopicLift

/-! # Endoscopic Weyl elements are geometric comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace PreIndex

variable {I : PreIndex L}

/-- The endomorphism `1 - p₁ ≫ p₂` of the geometric quotient torus attached to a pair. -/
def reflHom (p : Ch I.T.coinv × Adelic.X I.T.coinv) :
    geometric I.T.coinv ⟶ geometric I.T.coinv :=
  𝟙 _ - p.1 ≫ p.2

omit [NumberField F] in
theorem reflHom_comp_self (p : Ch I.T.coinv × Adelic.X I.T.coinv)
    (h : latticePairing (geometric I.T.coinv) p.1 p.2 = 2) : reflHom p ≫ reflHom p = 𝟙 _ := by
  have h2 : p.2 ≫ p.1 = (2 : ℤ) • 𝟙 _ := by
    rw [eq_gmEndEquiv_zsmul _ (p.2 ≫ p.1), ← latticePairing_apply, h]
  have hf : (p.1 ≫ p.2) ≫ (p.1 ≫ p.2) = (2 : ℤ) • (p.1 ≫ p.2) := by
    rw [Category.assoc, ← Category.assoc p.2, h2, Preadditive.zsmul_comp, Category.id_comp,
      Preadditive.comp_zsmul]
  unfold reflHom
  rw [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_sub, Category.id_comp,
    Category.id_comp, Category.comp_id, hf]
  abel

omit [NumberField F] in
theorem atGeom_groupHom_sub {S S' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f g : geometric S ⟶ geometric S') (a : Geom S.toGrp) :
    atGeom (CommGroupScheme.groupHom (f - g)) a =
      atGeom (CommGroupScheme.groupHom f) a / atGeom (CommGroupScheme.groupHom g) a := by
  have key : ∀ y : rationalPoints (overClosure S.toGrp),
      rationalPoints.map (CommGroupScheme.groupHom (f - g)) y =
        rationalPoints.map (CommGroupScheme.groupHom f) y /
          rationalPoints.map (CommGroupScheme.groupHom g) y := fun y =>
    congrArg Additive.toMul ((evalPoint (G := geometric S) (H := geometric S') y).map_sub f g)
  unfold atGeom
  rw [← map_div]
  exact congrArg (geomEquiv S'.toGrp) (key _)

omit [NumberField F] in
theorem atGeom_reflHom (p : Ch I.T.coinv × Adelic.X I.T.coinv) (a : I.T.Target) :
    atGeom (CommGroupScheme.groupHom (reflHom p)) a =
      a / atGeom (CommGroupScheme.groupHom (p.1 ≫ p.2)) a := by
  rw [reflHom, atGeom_groupHom_sub]
  congr 1
  exact atGeom_id a

omit [NumberField F] in
theorem reflHom_comp_char (p : Ch I.T.coinv × Adelic.X I.T.coinv) (χ : Ch I.T.coinv) :
    reflHom p ≫ χ = χ - latticePairing (geometric I.T.coinv) χ p.2 • p.1 := by
  have e : p.2 ≫ χ = latticePairing (geometric I.T.coinv) χ p.2 • 𝟙 _ := by
    rw [latticePairing_apply]
    exact eq_gmEndEquiv_zsmul _ _
  unfold reflHom
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, e, Preadditive.comp_zsmul,
    Category.comp_id]

omit [NumberField F] in
theorem cochar_comp_reflHom (p : Ch I.T.coinv × Adelic.X I.T.coinv) (ν : Adelic.X I.T.coinv) :
    ν ≫ reflHom p = ν - latticePairing (geometric I.T.coinv) p.1 ν • p.2 := by
  have e : ν ≫ p.1 = latticePairing (geometric I.T.coinv) p.1 ν • 𝟙 _ := by
    rw [latticePairing_apply]
    exact eq_gmEndEquiv_zsmul _ _
  unfold reflHom
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, e, Preadditive.zsmul_comp,
    Category.id_comp]

omit [NumberField F] in
theorem pairing_two (hR : Reduced (I.T.endoPairs I.κ)) {p : Ch I.T.coinv × Adelic.X I.T.coinv}
    (hp : p ∈ I.T.endoPairs I.κ) : latticePairing (geometric I.T.coinv) p.1 p.2 = 2 := by
  obtain ⟨J, _, P, _, hlin, hrange⟩ := hR
  rw [← hrange] at hp
  obtain ⟨i, rfl⟩ := hp
  rw [← hlin]
  exact P.root_coroot_two i

omit [NumberField F] in
/-- The reflection in an endoscopic pair permutes the endoscopic pairs. -/
theorem reflHom_mem (hR : Reduced (I.T.endoPairs I.κ)) {p q : Ch I.T.coinv × Adelic.X I.T.coinv}
    (hp : p ∈ I.T.endoPairs I.κ) (hq : q ∈ I.T.endoPairs I.κ) :
    (reflHom p ≫ q.1, q.2 ≫ reflHom p) ∈ I.T.endoPairs I.κ := by
  obtain ⟨J, _, P, _, hlin, hrange⟩ := hR
  rw [← hrange] at hp hq ⊢
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  refine ⟨P.reflectionPerm i j, Prod.ext ?_ ?_⟩
  · change P.root (P.reflectionPerm i j) = reflHom (P.root i, P.coroot i) ≫ P.root j
    rw [reflHom_comp_char, ← P.reflectionPerm_root, hlin]
  · change P.coroot (P.reflectionPerm i j) = P.coroot j ≫ reflHom (P.root i, P.coroot i)
    rw [cochar_comp_reflHom, ← P.reflectionPerm_coroot, hlin]

/-- The reflection isomorphism of a pair with pairing two. -/
def reflIso (p : Ch I.T.coinv × Adelic.X I.T.coinv)
    (h : latticePairing (geometric I.T.coinv) p.1 p.2 = 2) :
    geometric I.T.coinv ≅ geometric I.T.coinv where
  hom := reflHom p
  inv := reflHom p
  hom_inv_id := reflHom_comp_self p h
  inv_hom_id := reflHom_comp_self p h

omit [NumberField F] in
theorem matchesRoots_of_reflects (hR : Reduced (I.T.endoPairs I.κ))
    {p : Ch I.T.coinv × Adelic.X I.T.coinv} (hp : p ∈ I.T.endoPairs I.κ)
    {r : MulAut I.T.Target} (hr : I.T.Reflects p r) : I.MatchesRoots I r := by
  have h2 := pairing_two hR hp
  refine ⟨reflIso p h2, fun a => ?_, fun q => ⟨fun hq => reflHom_mem hR hp hq, fun hq => ?_⟩⟩
  · rw [hr a]
    exact atGeom_reflHom p a
  · have k := reflHom_mem hR hp hq
    change (reflHom p ≫ reflHom p ≫ q.1, (q.2 ≫ reflHom p) ≫ reflHom p) ∈ _ at k
    rwa [← Category.assoc, reflHom_comp_self p h2, Category.id_comp, Category.assoc,
      reflHom_comp_self p h2, Category.comp_id] at k

variable (I) in
/-- The comparisons of an index with itself that match the endoscopic pairs. -/
def matchesSubgroup : Subgroup (MulAut I.T.Target) where
  carrier := {w | I.MatchesRoots I w}
  one_mem' := ⟨Iso.refl _, fun a => atGeom_id a, fun p => by simp⟩
  mul_mem' {a b} ha hb := hb.trans ha
  inv_mem' {a} ha := ha.symm

omit [NumberField F] in
theorem matchesRoots_of_mem_weyl (hR : Reduced (I.T.endoPairs I.κ)) {w : MulAut I.T.Target}
    (hw : w ∈ I.Weyl) : I.MatchesRoots I w := by
  have hle : I.Weyl ≤ matchesSubgroup I := by
    apply (Subgroup.closure_le _).mpr
    rintro r ⟨p, hp, hr⟩
    exact matchesRoots_of_reflects hR hp hr
  exact hle hw

/-- An element of the endoscopic Weyl group of a good index is a geometric comparison of
the index with itself, given the comparison of Weyl groups and the existence of a
quasi-split realization of the endoscopic group. -/
theorem related_of_mem_weyl (hW : EndoscopicWeylStatement.{u})
    (hS : EndoscopicSpaceStatement.{u}) (hI : I.Good) {w : I.TorusMap I} (hw : w ∈ I.Weyl) :
    I.Related I w := by
  obtain ⟨_, hg, ho, hs⟩ := hI
  have hc : I.T.Comparison I.κ := (hW I.T hg ho).2 I.κ hs
  obtain ⟨H⟩ := (hS I.T I.κ hg ho hs).1
  refine ⟨hc.2.1 hw, matchesRoots_of_mem_weyl hs.1 hw, fun σ => ?_⟩
  have e : I.discrepancy I w σ = w * (I.T.gal σ * w⁻¹ * (I.T.gal σ)⁻¹) := rfl
  rw [e]
  exact mul_mem hw (I.T.endoWeyl_stable I.κ hc H σ (inv_mem hw))

end PreIndex

end Langlands.Stabilization.TwistedElliptic
