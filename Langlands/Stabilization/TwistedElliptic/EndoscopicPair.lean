import Langlands.Stabilization.TwistedElliptic.SpecialPairs
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Admissible tori, endoscopic characters and conorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

variable {F : Type u} [Field F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Admissibility is a geometric Borel pair condition on a maximal torus over `F`. -/
def QuasiSplitChart.Admissible (L : QuasiSplitChart F)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (t : T.toGrp ⟶ L.group) : Prop :=
  IsMaximalTorus t ∧ ∃ P : L.PreservedPair 1,
    SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map t) =
      SubgroupFunctor.range P.t

/-- The fixed group, its torus resolution and the coinvariant torus.
`image` identifies the quotient by the fixed group with the image of `1-θ`. -/
structure EndoscopicTorus (L : QuasiSplitChart F) where
  I : GroupScheme (Spec (CommRingCat.of F))
  i : I ⟶ L.group
  smooth : Smooth I.X.hom
  affine : IsAffineHom I.X.hom
  R : TorusResolution i
  admissible : L.Admissible R.t
  fixed : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ L.group.X),
    x ∈ (SubgroupFunctor.range i).carrier U ↔
      x ∈ (SubgroupFunctor.range R.t).carrier U ∧ x ≫ L.twist.hom.hom.hom = x
  toral : R.S = SubgroupFunctor.range i
  trivial : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ R.Ssc.toGrp.X), x = 1
  twistT : R.T.toGrp ≅ R.T.toGrp
  restricts : twistT.hom ≫ R.t = R.t ≫ L.twist.hom
  twistCover : R.CG ≅ R.CG
  lifts : twistCover.hom ≫ R.πG ≫ R.dG = (R.πG ≫ R.dG) ≫ L.twist.hom
  twistSc : R.Tsc.toGrp ≅ R.Tsc.toGrp
  restrictsSc : twistSc.hom ≫ R.tsc = R.tsc ≫ twistCover.hom
  Usc : CommGroupScheme (Spec (CommRingCat.of F))
  j : Usc.toGrp ⟶ R.Tsc.toGrp
  torusUsc : IsTorus Usc.toGrp
  closed : IsClosedSubgroup j
  fixedSc : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ R.Tsc.toGrp.X),
    x ∈ (SubgroupFunctor.range j).carrier U ↔ x ≫ twistSc.hom.hom.hom = x
  image : R.V.toGrp ⟶ R.T.toGrp
  closedImage : IsClosedSubgroup image
  difference : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ R.T.toGrp.X),
    x ≫ R.v.hom.hom ≫ image.hom.hom = x * (x ≫ twistT.hom.hom.hom)⁻¹
  coinv : CommGroupScheme (Spec (CommRingCat.of F))
  torusCoinv : IsTorus coinv.toGrp
  norm : R.T.toGrp ⟶ coinv.toGrp
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range image) norm

attribute [instance] EndoscopicTorus.smooth EndoscopicTorus.affine

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

def Elliptic : Prop := IsAnisotropic T.Usc.toGrp

abbrev Points := Adelic.Points T.R.T (AlgebraicClosure F)

abbrev Target := Adelic.Points T.coinv (AlgebraicClosure F)

def incl : T.Points →* Geom L.group := onPoints T.R.t

def conorm : T.Points →* T.Target := onPoints T.norm

def twist : T.Points ≃* T.Points := geomAut T.twistT

/-- The two geometric surjections, the kernel of the conorm and the
compatibility of the geometric point conventions. -/
def Geometric : Prop :=
  Function.Injective T.incl ∧
  (∀ z : Geom L.group, IsCentralPoint z → z ∈ T.incl.range) ∧
  (∀ x, T.incl (T.twist x) = geomAut L.twist (T.incl x)) ∧
  T.R.GeometricExact ∧ Function.Surjective T.conorm ∧
  (∀ x, T.conorm x = 1 ↔ x ∈ (onPoints T.image).range) ∧
  ∀ x, onPoints T.image (onPoints T.R.v x) = x * (T.twist x)⁻¹

theorem conorm_smul (σ : Gal F) (x : T.Points) :
    T.conorm (σ • x) = σ • T.conorm x := onPoints_smul T.norm σ x

theorem incl_smul (σ : Gal F) (x : T.Points) :
    T.incl (σ • x) = σ • T.incl x := onPoints_smul T.R.t σ x

theorem conorm_one_iff (h : T.Geometric) (x : T.Points) :
    T.conorm x = 1 ↔ ∃ y, x = y * (T.twist y)⁻¹ := by
  rw [h.2.2.2.2.2.1]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨y,hy⟩ := (h.2.2.2.1 (AlgebraicClosure F)).1 t
    have e : onPoints T.R.v y = t := hy
    exact ⟨y,ht.symm.trans ((congrArg (onPoints T.image) e.symm).trans (h.2.2.2.2.2.2 y))⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,h.2.2.2.2.2.2 y⟩

theorem conorm_twist (h : T.Geometric) (x : T.Points) : T.conorm (T.twist x) = T.conorm x := by
  have e := (T.conorm_one_iff h _).mpr ⟨x,rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  exact e.symm

theorem conorm_eq_iff (h : T.Geometric) (x y : T.Points) :
    T.conorm x = T.conorm y ↔
      ∃ a : T.Points, (geomChart L.twist).conj (T.incl a) (T.incl x) = T.incl y := by
  have e (a : T.Points) :
      (geomChart L.twist).conj (T.incl a) (T.incl x) =
        T.incl (a⁻¹ * x * T.twist a) := by
    change (T.incl a)⁻¹ * T.incl x * geomAut L.twist (T.incl a) = _
    rw [map_mul, map_mul, map_inv, h.2.2.1]
  constructor
  · intro he
    have hy : T.conorm (x * y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    obtain ⟨a,ha⟩ := (T.conorm_one_iff h _).mp hy
    refine ⟨a,(e a).trans (congrArg T.incl ?_)⟩
    rw [mul_inv_eq_iff_eq_mul] at ha
    rw [ha, ← mul_assoc, inv_mul_cancel_left, mul_comm _ y, mul_assoc, inv_mul_cancel,
      mul_one]
  · rintro ⟨a,ha⟩
    have hy := h.1 ((e a).symm.trans ha)
    rw [← hy, map_mul, map_mul, map_inv, T.conorm_twist h]
    rw [mul_comm _ (T.conorm x), mul_assoc, inv_mul_cancel, mul_one]

def Represents (q : Geom L.group) (c : T.Target) : Prop :=
  ∃ t : T.Points, T.incl t = q ∧ T.conorm t = c

theorem represents_unique (h : T.Geometric) {q : Geom L.group} {c d : T.Target}
    (hc : T.Represents q c) (hd : T.Represents q d) : c = d := by
  obtain ⟨x,hx,rfl⟩ := hc
  obtain ⟨y,hy,rfl⟩ := hd
  exact congrArg T.conorm (h.1 (hx.trans hy.symm))

def conormEquiv (h : T.Geometric) : (T.Points ⧸ T.conorm.ker) ≃* T.Target :=
  QuotientGroup.quotientKerEquivOfSurjective T.conorm h.2.2.2.2.1

variable {θ : G ≅ G} (D : TwistedInnerForm θ L)

private def liftZ (σ : Gal F) : T.Points := Function.invFun T.incl (D.z σ)

private theorem incl_liftZ (h : T.Geometric) (σ : Gal F) :
    T.incl (T.liftZ D σ) = D.z σ :=
  Function.invFun_eq (h.2.1 _ (D.z_central σ))

/-- The central twist `[z]` of the torus of the endoscopic group. -/
def centralTwist (σ : Gal F) : T.Target := T.conorm (T.liftZ D σ)

theorem centralTwist_represents (h : T.Geometric) (σ : Gal F) :
    T.Represents (D.z σ) (T.centralTwist D σ) := ⟨_,T.incl_liftZ D h σ,rfl⟩

theorem centralTwist_cont : IsLocallyConstant (T.centralTwist D) :=
  D.z_cont.comp fun z => T.conorm (Function.invFun T.incl z)

theorem centralTwist_cocycle (h : T.Geometric) (σ τ : Gal F) :
    T.centralTwist D (σ * τ) = T.centralTwist D σ * (σ • T.centralTwist D τ) := by
  obtain ⟨a,ha⟩ := h.2.1 _ (D.defect_central σ τ)
  have e : T.liftZ D σ * (σ • T.liftZ D τ) * (T.liftZ D (σ * τ))⁻¹ = a * (T.twist a)⁻¹ := by
    apply h.1
    rw [map_mul, map_mul, map_inv, T.incl_smul, T.incl_liftZ D h, T.incl_liftZ D h,
      T.incl_liftZ D h, map_mul, map_inv, h.2.2.1, ha]
    exact D.defect_eq σ τ
  have he := (T.conorm_one_iff h _).mpr ⟨a,e⟩
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one, T.conorm_smul] at he
  exact he.symm

/-- The rationality test on the torus translated by the central cocycle. -/
def Rational (c : T.Target) : Prop :=
  ∀ σ : Gal F, (T.centralTwist D σ)⁻¹ * (σ • c) = c

theorem rational_iff (h : T.Geometric) (x : T.Points) :
    T.Rational D (T.conorm x) ↔ ∀ σ : Gal F, ∃ a : T.Points,
      (geomChart L.twist).conj (T.incl a) (σ • T.incl x) = D.z σ * T.incl x := by
  unfold Rational centralTwist
  apply forall_congr'
  intro σ
  rw [inv_mul_eq_iff_eq_mul, ← T.conorm_smul, ← map_mul, T.conorm_eq_iff h,
    T.incl_smul, map_mul, T.incl_liftZ D h]

def ToralDescent (x : T.Points) : Prop :=
  ∀ σ : Gal F, ∃ a : T.Points,
    σ • T.incl x = D.z σ * (geomChart L.twist).conj (T.incl a) (T.incl x)

theorem rational_of_descent (h : T.Geometric) (x : T.Points) (hx : T.ToralDescent D x) :
    T.Rational D (T.conorm x) := by
  intro σ
  obtain ⟨a,ha⟩ := hx σ
  have e : σ • x = T.liftZ D σ * (a⁻¹ * x * T.twist a) := by
    apply h.1
    rw [T.incl_smul, ha, map_mul, T.incl_liftZ D h, map_mul, map_mul, map_inv, h.2.2.1]
    rfl
  have he := (T.conorm_eq_iff h x (a⁻¹ * x * T.twist a)).mpr (by
    refine ⟨a,?_⟩
    rw [map_mul, map_mul, map_inv, h.2.2.1]
    rfl)
  rw [← T.conorm_smul, e, map_mul, ← he, centralTwist, inv_mul_cancel_left]

end EndoscopicTorus

variable [NumberField F]

/-- Labesse IV.3, on the torus quotient by the fixed subgroup. -/
structure EndoscopicPair (L : QuasiSplitChart F) where
  torus : EndoscopicTorus L
  character : torus.R.K

abbrev EndoscopicPair.Elliptic (E : EndoscopicPair L) : Prop := E.torus.Elliptic

/-- Existence and geometric properties of the torus models in IV.3.
An elliptic special class has a representative in an elliptic admissible torus.
Toral descent applies at the given point whenever it is in the chosen torus. -/
def EndoscopicPairStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F),
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ L.group),
      L.Admissible t → ∃ Y : EndoscopicTorus L,
        SubgroupFunctor.range Y.R.t = SubgroupFunctor.range t) ∧
    (∀ Y : EndoscopicTorus L, Y.Geometric) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G)
      {θ : G ≅ G} (D : TwistedInnerForm θ L) (X : SpecialData D),
      (X.Elliptic → ∃ (Y : EndoscopicTorus L) (r y : Geom L.group),
        Y.Elliptic ∧ D.Identifies X.point r y ∧ r ∈ Y.incl.range) ∧
      ∀ (Y : EndoscopicTorus L) (x : Y.Points), Y.incl x = X.point → Y.ToralDescent D x

theorem EndoscopicTorus.rational_of_special (ht : EndoscopicPairStatement.{u})
    (hG : IsConnectedReductive G) {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (T : EndoscopicTorus L) {c : T.Target}
    (hc : T.Represents X.point c) : T.Rational D c := by
  obtain ⟨x,hx,rfl⟩ := hc
  exact T.rational_of_descent D ((ht L).2.1 T) x (((ht L).2.2 hG D X).2 T x hx)

end Langlands.Stabilization.TwistedElliptic
