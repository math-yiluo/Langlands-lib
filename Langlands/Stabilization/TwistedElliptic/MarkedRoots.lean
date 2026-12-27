import Langlands.Stabilization.TwistedElliptic.MarkedEquivalence
import Langlands.Stabilization.TwistedElliptic.WeylComparisonProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylRelated

/-! # Recovering both members of a root pair from a marked matrix equivalence -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot WeylPoints Elliptic Elliptic.DualRealization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  {A A' : EllipticEndoscopy L}

namespace EllipticEndoscopy

variable (A)

/-- The coroots in the marked torus of the endoscopic space. -/
def IsMarkedCoroot (ν : cocharacterLattice A.Mark) : Prop :=
  ∃ χ, (χ,ν) ∈ A.I.T.endoPairs A.I.κ

private theorem unique_root {χ ψ : characterLattice A.Mark} {ν : cocharacterLattice A.Mark}
    (h : (χ,ν) ∈ A.I.T.endoPairs A.I.κ) (k : (ψ,ν) ∈ A.I.T.endoPairs A.I.κ) : χ = ψ := by
  obtain ⟨J,_,P,_,_,hr⟩ := A.system.1
  change (χ,ν) ∈ A.E.torus.endoPairs A.D.κ at h
  change (ψ,ν) ∈ A.E.torus.endoPairs A.D.κ at k
  rw [← hr] at h k
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  obtain ⟨hi,hi'⟩ := Prod.mk.inj hi
  obtain ⟨hj,hj'⟩ := Prod.mk.inj hj
  obtain rfl := P.coroot.injective (hi'.trans hj'.symm)
  exact hi.symm.trans hj

omit [NumberField F] in
private theorem reflection_image {I : PreIndex L} (hs : Reduced (I.T.endoPairs I.κ))
    {p q : Ch I.T.coinv × Adelic.X I.T.coinv} (hq : q ∈ I.T.endoPairs I.κ)
    (h2 : latticePairing (GeometricRoot.geometric I.T.coinv) p.1 p.2 = 2)
    (hw : torusMulAut (PreIndex.reflIso (I := I) p h2) ∈ I.Weyl) :
    (PreIndex.reflHom (I := I) p ≫ q.1, q.2 ≫ PreIndex.reflHom (I := I) p) ∈
      I.T.endoPairs I.κ := by
  let r := PreIndex.reflIso (I := I) p h2
  obtain ⟨e,he,hp⟩ := PreIndex.matchesRoots_of_mem_weyl (I := I) hs hw
  have her : e = r := by
    apply Iso.ext
    apply hom_ext_atGeom I.T.isSplitTorus_coinv I.T.isSplitTorus_coinv
    exact he
  subst e
  exact (hp q).mp hq

omit [NumberField F] in
private theorem image_eq {I : PreIndex L} (hs : Reduced (I.T.endoPairs I.κ))
    {p q : Ch I.T.coinv × Adelic.X I.T.coinv} (hq : q ∈ I.T.endoPairs I.κ)
    (h2 : latticePairing (GeometricRoot.geometric I.T.coinv) p.1 p.2 = 2)
    (he : p.2 = q.2)
    (hm : (PreIndex.reflHom (I := I) p ≫ q.1, q.2 ≫ PreIndex.reflHom (I := I) p) ∈
      I.T.endoPairs I.κ) :
    (q.1 - (2 : ℤ) • p.1, q.2 - (2 : ℤ) • q.2) ∈ I.T.endoPairs I.κ := by
  rw [PreIndex.reflHom_comp_char (I := I), PreIndex.cochar_comp_reflHom (I := I), he,
    PreIndex.pairing_two (I := I) hs hq, ← he, h2, he] at hm
  exact hm

private theorem cancel_two {χ ψ : characterLattice A.Mark} (h : (2 : ℤ) • χ = (2 : ℤ) • ψ) :
    χ = ψ := by
  obtain ⟨J,_,P,_,_,_⟩ := A.system.1
  have hf : Module.IsTorsionFree ℤ (characterLattice A.Mark) :=
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).injective.moduleIsTorsionFree
      P.toLinearMap (map_smul P.toLinearMap)
  exact smul_right_injective (characterLattice A.Mark) (by decide : (2 : ℤ) ≠ 0) h

/-- Recognition by a coroot and the action of its proposed reflection. -/
theorem pair_of_reflection (p : Ch A.I.T.coinv × Adelic.X A.I.T.coinv)
    (hν : A.IsMarkedCoroot p.2) (h2 : latticePairing A.Mark p.1 p.2 = 2)
    (hw : torusMulAut (PreIndex.reflIso (I := A.I) p h2) ∈ A.I.Weyl) :
    p ∈ A.I.T.endoPairs A.I.κ := by
  obtain ⟨ψ,hψ⟩ := hν
  have hs : Reduced (A.I.T.endoPairs A.I.κ) := A.system.1
  have h₁ := image_eq (I := A.I) (p := p) hs hψ h2 rfl (reflection_image (I := A.I) hs hψ h2 hw)
  have h₂ := image_eq (I := A.I) (p := (ψ,p.2)) hs hψ (PreIndex.pairing_two hs hψ) rfl (PreIndex.reflHom_mem hs hψ hψ)
  have hm := A.unique_root h₁ h₂
  have eq : p.1 = ψ := A.cancel_two (sub_right_injective hm)
  exact (show (p.1,p.2) ∈ A.I.T.endoPairs A.I.κ by rw [eq]; exact hψ)

end EllipticEndoscopy

namespace MatrixPairing

variable (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)

private abbrev targetL : MatrixLGroup Gal(AlgebraicClosure F/F) :=
  ⟨B.n, P.target.extension, P.target.connected⟩

theorem coroot_iff (ν : cocharacterLattice A.Mark) :
    A.IsMarkedCoroot ν ↔ IsDualRoot A.markedChoice P.targetL P.mark ν := by
  obtain ⟨h, J, _, R, hR, _, hν⟩ := (P.target.model.isDual A.markedChoice).2.2.2.2.1
  have := h.isAffineHom
  have := A.H.quasiSplit.isConnectedReductive.smooth
  have := A.H.quasiSplit.isConnectedReductive.isAffineHom
  have hm : IsMaximalTorus A.H.geomI :=
    (maximalTorusBaseChange F (AlgebraicClosure F) A.H.group A.E.torus.coinv A.H.i
      A.H.maximal.1 A.H.maximal.2.1).mp A.H.maximal
  have H (χ : characterLattice A.Mark) : (χ,ν) ∈ A.I.T.endoPairs A.I.κ ↔
      ∃ i, (R.root i, R.coroot i) = (χ,ν) := by
    change (χ,ν) ∈ A.E.torus.endoPairs A.D.κ ↔ _
    rw [← A.H.roots]
    exact WeylComparison.mem_pairs_iff A.M.reductive A.H.i A.H.isSplitTorus hm hR _
  have he : ν ∈ Set.range R.coroot ↔ IsDualRoot A.markedChoice P.targetL P.mark ν :=
    Set.ext_iff.mp hν ν
  rw [← he]
  constructor
  · rintro ⟨χ,hχ⟩
    obtain ⟨i,hi⟩ := (H χ).mp hχ
    exact ⟨i,(Prod.mk.inj hi).2⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(H _).mpr ⟨i,rfl⟩⟩

variable {e : A.Mark ≅ A'.Mark} {x : ComplexGL B.n}

theorem coroot_transport (hx : ∀ g, g ∈ U.dual ↔ x * g * x⁻¹ ∈ V.dual) (ha : P.Aligns Q e x)
    (ν : cocharacterLattice A.Mark) :
    A.IsMarkedCoroot ν ↔ A'.IsMarkedCoroot (ν ≫ e.hom) := by
  let ℓ : cocharacterLattice A.Mark ≃+ cocharacterLattice A'.Mark :=
    { toFun := fun t => t ≫ e.hom
      invFun := fun t => t ≫ e.inv
      left_inv := fun t => by change (t ≫ e.hom) ≫ e.inv = t; rw [Category.assoc, e.hom_inv_id, Category.comp_id]
      right_inv := fun t => by change (t ≫ e.inv) ≫ e.hom = t; rw [Category.assoc, e.inv_hom_id, Category.comp_id]
      map_add' := fun t u => Preadditive.add_comp _ _ _ t u _ }
  have ht (g : ComplexGL B.n) : g ∈ P.targetL.dual ↔ x * g * x⁻¹ ∈ Q.targetL.dual := by
    have hp : P.targetL.dual = U.dual := P.target.dual_eq
    have hq : Q.targetL.dual = V.dual := Q.target.dual_eq
    rw [hp, hq]
    exact hx g
  rw [P.coroot_iff, Q.coroot_iff]
  exact isDualRoot_conj_iff (𝒢 := P.target.extension) (𝒢' := Q.target.extension)
    (c := P.target.connected) (c' := Q.target.connected) A.markedChoice A'.markedChoice
    P.mark Q.mark x ht ℓ ha ν

theorem weyl_transport (hx : ∀ g, g ∈ U.dual ↔ x * g * x⁻¹ ∈ V.dual) (ha : P.Aligns Q e x)
    (r : A.Mark ≅ A.Mark) (hr : torusMulAut r.symm ∈ A.I.Weyl) :
    torusMulAut (e.symm ≪≫ r ≪≫ e).symm ∈ A'.I.Weyl := by
  obtain ⟨y, hy, hr'⟩ := (P.weyl_iff r).mp hr
  refine (Q.weyl_iff _).mpr ⟨x * y * x⁻¹, (hx y).mp hy, fun z => ?_⟩
  rw [← ha z]
  have h := (P.aligns_iff Q e x).mp ha (dualPullback A.markedChoice A.markedChoice r.hom
    (dualPullback A.markedChoice A'.markedChoice e.hom z))
  rw [← hr', dualPullback_comp, dualPullback_comp, Category.assoc] at h
  refine Eq.trans ?_ h
  group

omit [NumberField F] in
private theorem conjugate_reflection {T S : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ≅ S) (χ : characterLattice T) (ν : cocharacterLattice T) :
    (f.inv ≫ (𝟙 T - χ ≫ ν)) ≫ f.hom = 𝟙 S - (f.inv ≫ χ) ≫ ν ≫ f.hom := by
  rw [Category.assoc, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    f.inv_hom_id, Category.assoc, Category.assoc]

private theorem pair_transport (hx : ∀ g, g ∈ U.dual ↔ x * g * x⁻¹ ∈ V.dual) (ha : P.Aligns Q e x)
    (p : Ch A.I.T.coinv × Adelic.X A.I.T.coinv) (hp : p ∈ A.I.T.endoPairs A.I.κ) :
    (e.inv ≫ p.1, p.2 ≫ e.hom) ∈ A'.I.T.endoPairs A'.I.κ := by
  have hs : Reduced (A.I.T.endoPairs A.I.κ) := A.system.1
  have h2 := PreIndex.pairing_two hs hp
  let q : Ch A'.I.T.coinv × Adelic.X A'.I.T.coinv := (e.inv ≫ p.1, p.2 ≫ e.hom)
  have hq : latticePairing A'.Mark q.1 q.2 = 2 := by
    change latticePairing A'.Mark (e.inv ≫ p.1) (p.2 ≫ e.hom) = 2
    rw [latticePairing_apply, Category.assoc, e.hom_inv_id_assoc]
    exact h2
  refine A'.pair_of_reflection q ((P.coroot_transport Q hx ha p.2).mp ⟨_, hp⟩) hq ?_
  let r := PreIndex.reflIso (I := A.I) p h2
  have hr : torusMulAut r.symm ∈ A.I.Weyl := by
    apply Subgroup.subset_closure
    exact ⟨p, hp, PreIndex.atGeom_reflHom (I := A.I) p⟩
  have h := P.weyl_transport Q hx ha r hr
  have he : (e.symm ≪≫ r ≪≫ e).symm = PreIndex.reflIso (I := A'.I) q hq := by
    apply Iso.ext
    exact conjugate_reflection e p.1 p.2
  rwa [he] at h

/-- Equivalence respecting the marked dual tori identifies the marked root data. -/
theorem matchesRoots (h : P.SectionMatch Q e) : A.I.MatchesRoots A'.I (markPoints e) := by
  obtain ⟨x, hx, ha⟩ := (P.sectionMatch_iff Q e).mp h
  have hd (g : ComplexGL B.n) : g ∈ U.dual ↔ x * g * x⁻¹ ∈ V.dual := mem_conj_iff hx.2.1 g 1
  have hd' (g : ComplexGL B.n) : g ∈ V.dual ↔ x⁻¹ * g * (x⁻¹)⁻¹ ∈ U.dual := by
    rw [hd, show x * (x⁻¹ * g * (x⁻¹)⁻¹) * x⁻¹ = g by group]
  refine ⟨e, fun _ => rfl, fun p => ⟨P.pair_transport Q hd ha p, fun hp => ?_⟩⟩
  have ha' : Q.Aligns P e.symm x⁻¹ := by
    intro z
    rw [Iso.symm_hom, ← (P.aligns_iff Q e x).mp ha z]
    group
  have h' := Q.pair_transport P hd' ha' _ hp
  change (e.hom ≫ e.inv ≫ p.1, (p.2 ≫ e.hom) ≫ e.inv) ∈ A.I.T.endoPairs A.I.κ at h'
  rw [e.hom_inv_id_assoc, Category.assoc, e.hom_inv_id] at h'
  erw [Category.comp_id] at h'
  exact h'

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
