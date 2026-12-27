import Langlands.Stabilization.TwistedElliptic.MarkedGalois
import Langlands.Stabilization.Elliptic.DualRealization.Algebraicity

/-! # From a marked matrix equivalence to an ambient transporter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot WeylPoints TorusResolution
  Elliptic Elliptic.DualRealization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
  GaloisH1 Multiplicative

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] {L : QuasiSplitChart F}

private theorem dual_ext {G H : GroupScheme (Spec (CommRingCat.of F))}
    (a : Choice F G) (b : Choice F H)
    (f g : geometric a.torus ⟶ geometric b.torus)
    (he : ∀ z, dualPullback a b f z = dualPullback a b g z) : f = g := by
  apply (isSplitTorus_algebraicClosure _ a.isMaximal.1).hom_ext_of_cocharacters_over_field
  intro v
  apply eq_of_forall_char
  intro z
  exact DFunLike.congr_fun (he z) (ofAdd v)

private theorem centralizer_iff {D : Type*} [Group D] {G S T : Subgroup D}
    {x : D} (hx : x ∈ G) (h : ∀ g, g ∈ S ↔ x * g * x⁻¹ ∈ T) (g : D) :
    g ∈ G ⊓ Subgroup.centralizer (S : Set D) ↔
      x * g * x⁻¹ ∈ G ⊓ Subgroup.centralizer (T : Set D) := by
  let c := MulAut.conj x
  have hG : g ∈ G ↔ c g ∈ G := by
    change g ∈ G ↔ x * g * x⁻¹ ∈ G
    rw [Subgroup.mul_mem_cancel_right G (inv_mem hx), Subgroup.mul_mem_cancel_left G hx]
  change g ∈ G ⊓ _ ↔ c g ∈ G ⊓ _
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hG, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨fun hc t ht => ?_, fun hc s hs => ?_⟩
  · obtain ⟨s,rfl⟩ := c.surjective t
    rw [← map_mul, ← map_mul, hc s ((h s).mpr ht)]
  · apply c.injective
    rw [map_mul, map_mul]
    exact hc (c s) ((h s).mp hs)

variable [NumberField F]

omit [NumberField F] in
private theorem carries_of_squares {T S : EndoscopicTorus L}
    (e : geometric T.coinv ≅ geometric S.coinv) (f : geometric T.R.T ≅ geometric S.R.T)
    (hc : ∃ y, T.choice.IsConjugationComparison (AlgebraicClosure F) S.choice y f)
    (ht : f.hom ≫ S.geomTwist.hom = T.geomTwist.hom ≫ f.hom)
    (hn : f.hom ≫ geomTorusMap S.norm = geomTorusMap T.norm ≫ e.hom) :
    ∃ y, T.Carries S y (markPoints e) := by
  obtain ⟨y,hy⟩ := hc
  let x := geomEquiv L.group y
  have ha (a : T.Points) : x * T.incl a * x⁻¹ = S.incl (markPoints f a) := by
    change (GroupScheme.baseChange (toAlgebraicClosure F)).map T.R.t ≫
        ((overClosure L.group).innerIso y).hom = CommGroupScheme.groupHom f.hom ≫
        (GroupScheme.baseChange (toAlgebraicClosure F)).map S.R.t at hy
    unfold EndoscopicTorus.incl x
    rw [onPoints_eq_atGeom, onPoints_eq_atGeom, ← WeylComparison.atGeom_innerIso,
      ← atGeom_comp', hy, atGeom_comp']
    rfl
  have hb (a : T.Points) : markPoints f (T.twist a) = S.twist (markPoints f a) := by
    have h := congrArg CommGroupScheme.groupHom ht
    change CommGroupScheme.groupHom f.hom ≫ CommGroupScheme.groupHom S.geomTwist.hom =
      CommGroupScheme.groupHom T.geomTwist.hom ≫ CommGroupScheme.groupHom f.hom at h
    change atGeom (CommGroupScheme.groupHom f.hom)
        (atGeom (CommGroupScheme.groupHom T.geomTwist.hom) a) =
      atGeom (CommGroupScheme.groupHom S.geomTwist.hom)
        (atGeom (CommGroupScheme.groupHom f.hom) a)
    rw [← atGeom_comp', ← atGeom_comp', h]
  have hd (a : T.Points) : markPoints e (T.conorm a) = S.conorm (markPoints f a) := by
    have h : (GroupScheme.baseChange (toAlgebraicClosure F)).map T.norm ≫
        CommGroupScheme.groupHom e.hom = CommGroupScheme.groupHom f.hom ≫
          (GroupScheme.baseChange (toAlgebraicClosure F)).map S.norm :=
      congrArg CommGroupScheme.groupHom hn.symm
    change atGeom (CommGroupScheme.groupHom e.hom) (onPoints T.norm a) =
      onPoints S.norm (atGeom (CommGroupScheme.groupHom f.hom) a)
    rw [onPoints_eq_atGeom, onPoints_eq_atGeom, ← atGeom_comp', ← atGeom_comp', h]
  refine ⟨x, fun a => ⟨markPoints f a, ha a, ?_, hd a⟩, fun b => ?_⟩
  · rw [ha, hb]
  · obtain ⟨a,rfl⟩ := (markPoints f).surjective b
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [← ha]
      group
    · rw [← hb, ← ha]
      group
    · rw [← hd, MulEquiv.symm_apply_apply]

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b} {A A' : EllipticEndoscopy L}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)

/-- The full dual torus in the ambient group. -/
abbrev fullMark := P.ambient.model.embed A.E.torus.choice

/-- Compatibility of the endoscopic marking with the ambient dual torus.
The quotient map dualizes to the inclusion of the marking. Its centralizer
in the ambient dual group is the full torus, on which the twisted element
realizes the specified twist. -/
structure AmbientMarking : Prop where
  norm : ∀ z, P.mark z = P.fullMark
    (dualPullback A.E.torus.choice A.markedChoice (geomTorusMap A.E.torus.norm) z)
  centralizer : B.dual ⊓ Subgroup.centralizer (P.mark.range : Set (ComplexGL B.n)) =
    P.fullMark.range
  twist : ∀ z, U.s * P.fullMark z * U.s⁻¹ = P.fullMark
    (dualPullback A.E.torus.choice A.E.torus.choice A.E.torus.geomTwist.hom z)

variable {e : A.Mark ≅ A'.Mark} {x : ComplexGL B.n}

private theorem full_mem (z : TorusDualPoints A.E.torus.choice) : P.fullMark z ∈ B.dual := by
  have h := (P.ambient.model.isDual A.E.torus.choice).2.1
  rw [P.ambient.dual_eq] at h
  exact h ⟨z,rfl⟩

private theorem full_align (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (hx : x ∈ B.dual) (ha : P.Aligns Q e x) :
    ∃ f : geometric A.E.torus.R.T ≅ geometric A'.E.torus.R.T,
      ∀ z, x * P.fullMark (dualPullback A.E.torus.choice A'.E.torus.choice f.hom z) * x⁻¹ =
        Q.fullMark z := by
  have hr (g : ComplexGL B.n) : g ∈ P.fullMark.range ↔ x * g * x⁻¹ ∈ Q.fullMark.range := by
    rw [← hP.centralizer, ← hQ.centralizer]
    exact centralizer_iff hx ((P.aligns_iff_range Q x).mp ⟨e,ha⟩) g
  have h := P.ambient.model.isDual A.E.torus.choice
  have h' := Q.ambient.model.isDual A'.E.torus.choice
  obtain ⟨p,w,hp⟩ := h.2.2.1
  obtain ⟨p',w',hp'⟩ := h'.2.2.1
  obtain ⟨ℓ,hℓ⟩ := exists_latticeEquiv_of_conj P.fullMark Q.fullMark h.1 h'.1 p p' w w' hp hp' x hr
  obtain ⟨f,hf⟩ := exists_iso_of_cocharacterEquiv A.E.torus.isSplitTorus A'.E.torus.isSplitTorus ℓ
  refine ⟨f, fun z => ?_⟩
  have hv : dualPullback A.E.torus.choice A'.E.torus.choice f.hom z =
      z.comp ℓ.toAddMonoidHom.toMultiplicative := by
    refine MonoidHom.ext fun v => ?_
    exact congrArg (fun y => z (ofAdd y)) (hf v.toAdd)
  rw [hv, hℓ z]

private theorem conjugate_twist {D : Type*} [Group D] {s t x y z v : D}
    (hx : x * s * x⁻¹ = z * t) (hc : v * z = z * v) (hy : t * (x * y * x⁻¹) * t⁻¹ = v) :
    x * (s * y * s⁻¹) * x⁻¹ = v := by
  calc
    _ = (x * s * x⁻¹) * (x * y * x⁻¹) * (x * s * x⁻¹)⁻¹ := by group
    _ = z * (t * (x * y * x⁻¹) * t⁻¹) * z⁻¹ := by rw [hx]; group
    _ = v := by rw [hy, ← hc, mul_inv_cancel_right]

/-- An aligned equivalence induces the required transport by an ambient
geometric point. The two ambient dual models need only agree on the
second full torus embedding. -/
theorem ambient_carries (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark) (he : P.SectionMatch Q e) :
    ∃ y, A.I.T.Carries A'.I.T y (markPoints e) := by
  obtain ⟨x,hx,ha⟩ := (P.sectionMatch_iff Q e).mp he
  obtain ⟨f,hf⟩ := P.full_align Q hP hQ hx.1 ha
  refine carries_of_squares (T := A.E.torus) (S := A'.E.torus) e f ?_ ?_ ?_
  · have h := P.ambient.model.compare A.E.torus.choice A'.E.torus.choice f
    rw [P.ambient.dual_eq, agree] at h
    refine h.mpr ⟨x⁻¹, inv_mem hx.1, fun z => ?_⟩
    rw [← hf z]
    group
  · apply dual_ext A.E.torus.choice A'.E.torus.choice
    intro z
    erw [← dualPullback_comp A.E.torus.choice A'.E.torus.choice A'.E.torus.choice
      f.hom A'.E.torus.geomTwist.hom z, ← dualPullback_comp A.E.torus.choice
      A.E.torus.choice A'.E.torus.choice A.E.torus.geomTwist.hom f.hom z]
    apply (P.ambient.model.isDual A.E.torus.choice).1
    apply (MulAut.conj x).injective
    simp only [MulAut.conj_apply]
    rw [hf, ← hP.twist]
    obtain ⟨c,hc,hxc⟩ := hx.2.2
    symm
    refine conjugate_twist hxc (Subgroup.mem_centralizer_iff.mp hc.2 _ (Q.full_mem _)) ?_
    rw [hf, hQ.twist]
  · apply dual_ext A.E.torus.choice A'.markedChoice
    intro z
    erw [← dualPullback_comp A.E.torus.choice A'.E.torus.choice A'.markedChoice
      f.hom (geomTorusMap A'.E.torus.norm) z, ← dualPullback_comp A.E.torus.choice
      A.markedChoice A'.markedChoice (geomTorusMap A.E.torus.norm) e.hom z]
    apply (P.ambient.model.isDual A.E.torus.choice).1
    apply (MulAut.conj x).injective
    simp only [MulAut.conj_apply]
    rw [hf, ← hQ.norm, ← hP.norm, ha]

theorem related_of_markings (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) (he : P.SectionMatch Q e) :
    A.I.Related A'.I (markPoints e) :=
  P.related Q hp he (P.ambient_carries Q hP hQ agree he)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
