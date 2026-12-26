import Langlands.Stabilization.TwistedElliptic.SpecialMeasure
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.GroupScheme.Descent.GaloisConjugateDifferential
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter

/-! # Galois equivariance of the inner transport on geometric adelic points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]

local notation "closure% " G:max =>
  Functor.obj (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))) G

/-- Transport of geometric adelic points along a homomorphism of the groups
after base change to the algebraic closure. -/
def wideTransport {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) : WidePoints G →* WidePoints H :=
  let b := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)
  let h := Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
  h.toMonoidHom.comp (((closure% G).affinePointsTarget f
    (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F))).comp b.symm.toMonoidHom)

/-- The Galois action on the left factor, as an `F̄`-linear map into the
twisted coefficient algebra. -/
def sigmaTwist (σ : Gal F) :
    GeomAdeles F →ₐ[AlgebraicClosure F] Lie.GaloisTestAlgebra σ (GeomAdeles F) where
  toRingHom := (sigma σ).toRingHom
  commutes' c := by
    change sigma σ (c ⊗ₜ 1) = algebraMap (AlgebraicClosure F) (GeomAdeles F) (σ c)
    simp [sigma, Algebra.TensorProduct.algebraMap_apply]

/-- The descent conjugate along `Spec σ`. It is notation rather than a definition: the
kernel compares a constant wrapping `descentConjugate` with `descentConjugate` itself only
after a very long unfolding. -/
local notation "galoisConj% " σ:max f:max =>
  descentConjugate (algebraBaseMap F (AlgebraicClosure F))
    (galoisBaseMap F (AlgebraicClosure F) σ) (galoisBaseMap_over F (AlgebraicClosure F) σ) f

/-- `sigmaTwist σ` acts on geometric adelic points as the Galois action. -/
theorem affineMap_sigmaTwist (σ : Gal F) (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : WidePoints G) :
    (Lie.affineMap G ((sigmaTwist σ).restrictScalars F) x : WidePoints G) = action G σ x := by
  rfl

/-- The transport written out through the base-change comparisons. -/
theorem wideTransport_apply {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) (x : WidePoints G) :
    wideTransport f x = Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm x ≫
        f.hom.hom) := by
  rfl

/-- In the chart of the base change, the Galois action on a geometric adelic point is the
Galois test point of its twist by `sigmaTwist σ`. -/
theorem sigmaTwist_point (σ : Gal F) (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : WidePoints G) :
    Lie.affineMap (closure% G) (sigmaTwist σ)
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm x) =
      Lie.galoisTestPoint F (AlgebraicClosure F) σ (GeomAdeles F) G
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
          (action G σ x)) := by
  apply (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G
    (Lie.GaloisTestAlgebra σ (GeomAdeles F))).injective
  rw [Lie.affineBaseChangeEquiv_naturality, Lie.affineBaseChangeEquiv_galoisTestPoint,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact affineMap_sigmaTwist σ G x

/-- The Galois action on a transported point, written in the twisted coefficient
algebra. -/
theorem action_wideTransport_eq (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) (x : WidePoints G) :
    action H σ (wideTransport f x) =
      Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (Lie.GaloisTestAlgebra σ (GeomAdeles F))
        (Lie.affineMap (closure% G) (sigmaTwist σ)
          ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm x) ≫
            f.hom.hom) := by
  rw [show Lie.affineMap (closure% G) (sigmaTwist σ)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm x) ≫ f.hom.hom =
    Lie.affineMap (closure% H) (sigmaTwist σ)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm x ≫ f.hom.hom) by
      rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc],
    Lie.affineBaseChangeEquiv_naturality, wideTransport_apply]
  exact (affineMap_sigmaTwist σ H _).symm

omit [NumberField F] in
/-- Descent of points along `Spec σ` turns composition with the Galois conjugate of `f`
into composition with `f`. -/
theorem descentPoint_comp_galoisConj (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) (U : Over (Spec (CommRingCat.of (AlgebraicClosure F))))
    (y : U ⟶ (closure% G).X) :
    descentPoint (algebraBaseMap F (AlgebraicClosure F)) (galoisBaseMap F (AlgebraicClosure F) σ)
        (galoisBaseMap_over F (AlgebraicClosure F) σ) H U (y ≫ (galoisConj% σ f).hom.hom) =
      descentPoint (algebraBaseMap F (AlgebraicClosure F))
        (galoisBaseMap F (AlgebraicClosure F) σ)
        (galoisBaseMap_over F (AlgebraicClosure F) σ) G U y ≫ f.hom.hom :=
  descentPoint_comp_descentConjugate _ _ _ f U y

/-- If `f'` corresponds to `f` under descent along `Spec σ` on all points, then the Galois
action intertwines the transports along `f` and `f'`. -/
theorem action_wideTransport_of (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f f' : closure% G ⟶ closure% H)
    (hf : ∀ (U : Over (Spec (CommRingCat.of (AlgebraicClosure F)))) (y : U ⟶ (closure% G).X),
      descentPoint (algebraBaseMap F (AlgebraicClosure F)) (galoisBaseMap F (AlgebraicClosure F) σ)
        (galoisBaseMap_over F (AlgebraicClosure F) σ) H U (y ≫ f'.hom.hom) =
      descentPoint (algebraBaseMap F (AlgebraicClosure F))
        (galoisBaseMap F (AlgebraicClosure F) σ)
        (galoisBaseMap_over F (AlgebraicClosure F) σ) G U y ≫ f.hom.hom)
    (x : WidePoints G) :
    action H σ (wideTransport f x) = wideTransport f' (action G σ x) := by
  rw [action_wideTransport_eq, sigmaTwist_point,
    ← galoisTestPoint_comp_of_descentPoint F (AlgebraicClosure F) σ f f' hf,
    Lie.affineBaseChangeEquiv_galoisTestPoint, wideTransport_apply]

/-- The Galois action on geometric adelic points intertwines the transport along
`f` with the transport along its Galois conjugate. -/
theorem action_wideTransport (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) (x : WidePoints G) :
    action H σ (wideTransport f x) = wideTransport (galoisConj% σ f) (action G σ x) :=
  action_wideTransport_of σ f (galoisConj% σ f) (descentPoint_comp_galoisConj σ f) x

/-- Form of `action_wideTransport` with the conjugate morphism named. -/
theorem action_wideTransport_of_eq (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f f' : closure% G ⟶ closure% H) (h : galoisConj% σ f = f') (x : WidePoints G) :
    action H σ (wideTransport f x) = wideTransport f' (action G σ x) := by
  subst h
  exact action_wideTransport σ f x

omit [NumberField F] in
/-- A constant point is the morphism to the terminal object followed by the point. -/
theorem constantPoint_eq_toUnit {S : Scheme.{u}} (C : GroupScheme S) (g : Over.mk (𝟙 S) ⟶ C.X)
    (T : Over S) : C.constantPoint g T = CartesianMonoidalCategory.toUnit T ≫ g := by
  unfold GroupScheme.constantPoint
  exact congrArg (fun a => a ≫ g) (CartesianMonoidalCategory.toUnit_unique _ _)

/-- A rational point of the base change to the algebraic closure, as a geometric adelic
point. -/
def wideConst {H : GroupScheme (Spec (CommRingCat.of F))} (m : rationalPoints (closure% H)) :
    WidePoints H :=
  Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
    ((closure% H).constantPoint m _)

/-- Composing with an inner automorphism conjugates the transport. -/
theorem wideTransport_comp_innerIso {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) (m : rationalPoints (closure% H)) (x : WidePoints G) :
    wideTransport (f ≫ ((closure% H).innerIso m).hom) x =
      wideConst m * wideTransport f x * (wideConst m)⁻¹ := by
  rw [wideTransport_apply, wideTransport_apply, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, map_mul, map_mul, map_inv]
  rfl

/-- The structure map of the geometric adeles over the algebraic closure is the left
inclusion. -/
theorem ofId_restrictScalars_eq_includeLeft :
    (Algebra.ofId (AlgebraicClosure F) (GeomAdeles F)).restrictScalars F =
      (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F) := by
  ext c
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- The geometric adelic point of a rational point over the algebraic closure is its
diagonal image. -/
theorem wideConst_eq_diagonal {H : GroupScheme (Spec (CommRingCat.of F))}
    (m : rationalPoints (closure% H)) :
    wideConst m =
      diagonal H (GaloisPointComparison.baseChangeCoeffEquiv F (AlgebraicClosure F) H m) := by
  rw [wideConst, constantPoint_eq_toUnit, Lie.affineBaseChangeEquiv_constantPoint,
    ofId_restrictScalars_eq_includeLeft]
  rfl

omit [NumberField F] in
/-- The Galois conjugate written with the base map of the point comparison. -/
theorem galoisConj_eq_baseMap (σ : Gal F) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : closure% G ⟶ closure% H) :
    galoisConj% σ f = descentConjugate (GaloisPointComparison.baseMap F (AlgebraicClosure F))
      (galoisBaseMap F (AlgebraicClosure F) σ) (galoisBaseMap_over F (AlgebraicClosure F) σ) f :=
  rfl

section SchemeIdentity

open GaloisPointComparison

variable {K : Type u} [Field K] [Algebra F K]

omit [NumberField F] in
/-- The descent conjugate unfolded: base change along the Galois automorphism, framed by the
canonical descent isomorphisms. -/
theorem descentConjugate_eq_framed (σ : K ≃ₐ[F] K) {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) :
    descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f =
      (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G).inv ≫
        (GroupScheme.baseChange (galoisBaseMap F K σ)).map f ≫
        (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) H).hom :=
  rfl

omit [NumberField F] in
/-- The coefficient conjugate of a rational point of a base change is the base change of the point
along the Galois automorphism, read through the canonical descent isomorphism. -/
theorem rationalConjugate_eq_map_baseChangeSection (σ : K ≃ₐ[F] K)
    {G : GroupScheme (Spec (CommRingCat.of F))} (x : rationalPoints (baseChanged F K G)) :
    rationalConjugate F K G σ x =
      rationalPoints.map
        (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G).hom
        (baseChangeSectionHom (galoisBaseMap F K σ) (baseChanged F K G) x) := by
  apply rationalConjugate_eq_of_fst F K G σ
  rw [rationalPoints.map_apply, Over.comp_left, Category.assoc, descentBaseChangeIso_hom_fst,
    ← Category.assoc]
  exact (congrArg (fun z => z ≫ CategoryTheory.Limits.pullback.fst G.X.hom (baseMap F K))
    (baseChangeSectionHom_fst (galoisBaseMap F K σ) (baseChanged F K G) x)).trans
    (Category.assoc _ _ _)

omit [NumberField F] in
/-- On rational points, the descent conjugate of `f` intertwines the coefficient conjugations
of source and target. -/
theorem map_descentConjugate_rationalConjugate (σ : K ≃ₐ[F] K)
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (x : rationalPoints (baseChanged F K G)) :
    rationalPoints.map
        (descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f)
        (rationalConjugate F K G σ x) =
      rationalConjugate F K H σ (rationalPoints.map f x) := by
  symm
  apply rationalConjugate_eq_of_fst F K H σ
  rw [rationalConjugate_eq_map_baseChangeSection σ x, descentConjugate_eq_framed,
    rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]
  exact baseChangeSectionHom_comp_descent_fst (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) H f x

omit [NumberField F] in
/-- On rational points, composing with the inner automorphism of `n` conjugates by `n`. -/
theorem map_comp_innerIso_hom {R : CommRingCat.{u}} {A C : GroupScheme (Spec R)}
    (f : A ⟶ C) (n : rationalPoints C) (z : rationalPoints A) :
    rationalPoints.map (f ≫ (C.innerIso n).hom) z = n * rationalPoints.map f z * n⁻¹ := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self]

omit [NumberField F] in
/-- Homomorphisms from a reduced group of locally finite type to a separated group over an
algebraically closed field are determined by their values on rational points. -/
theorem ext_of_points {L : Type u} [Field L] [IsAlgClosed L]
    {A C : GroupScheme (Spec (CommRingCat.of L))}
    [IsReduced A.X.left] [LocallyOfFiniteType A.X.hom] [IsSeparated C.X.hom]
    (g g' : A ⟶ C) (h : ∀ x, rationalPoints.map g x = rationalPoints.map g' x) : g = g' := by
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  exact h

omit [NumberField F] in
/-- Pointwise form of `descentConjugate_eq_comp_innerIso` at a conjugated point. -/
theorem map_descentConjugate_eq_map_comp_innerIso (σ : K ≃ₐ[F] K)
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ≅ baseChanged F K H) (n : rationalPoints (baseChanged F K H))
    (y : rationalPoints (baseChanged F K G))
    (h : rationalConjugate F K H σ (rationalPoints.map f.hom y) =
      n * rationalPoints.map f.hom (rationalConjugate F K G σ y) * n⁻¹) :
    rationalPoints.map
        (descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f.hom)
        (rationalConjugate F K G σ y) =
      rationalPoints.map (f.hom ≫ ((baseChanged F K H).innerIso n).hom)
        (rationalConjugate F K G σ y) :=
  (map_descentConjugate_rationalConjugate σ f.hom y).trans
    (h.trans (map_comp_innerIso_hom f.hom n (rationalConjugate F K G σ y)).symm)

omit [NumberField F] in
/-- An isomorphism of connected reductive groups over an algebraically closed field whose
Galois conjugate differs from it pointwise by conjugation with `n` differs from its descent
conjugate by the inner automorphism of `n`. -/
theorem descentConjugate_eq_comp_innerIso [IsAlgClosed K] (σ : K ≃ₐ[F] K)
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (f : baseChanged F K G ≅ baseChanged F K H) (n : rationalPoints (baseChanged F K H))
    (h : ∀ y, rationalConjugate F K H σ (rationalPoints.map f.hom y) =
      n * rationalPoints.map f.hom (rationalConjugate F K G σ y) * n⁻¹) :
    descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f.hom =
      f.hom ≫ ((baseChanged F K H).innerIso n).hom := by
  have hGK := IsConnectedReductive.baseChange_fieldPoint hG (baseMap F K)
  have hHK := IsConnectedReductive.baseChange_fieldPoint hH (baseMap F K)
  have := hGK.smooth
  have := hHK.isAffineHom
  have : IsReduced (baseChanged F K G).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ (baseChanged F K G).X.hom
  refine ext_of_points _ _ fun x => ?_
  obtain ⟨y, rfl⟩ := (rationalConjugate F K G σ).surjective x
  exact map_descentConjugate_eq_map_comp_innerIso σ f n y (h y)

end SchemeIdentity

section Bridge

open GaloisPointComparison PinnedTwist Global

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

/-- The inner transport is the geometric adelic transport along the inner isomorphism. -/
theorem wide_eq_wideTransport (Y : P.Inner D) :
    Y.wide = wideTransport (G := Y.B) (H := P.H) Y.e.hom :=
  rfl

omit [NumberField F] in
/-- Solving `a = c b c⁻¹` for `b`. -/
theorem conj_inv_of_eq {M : Type*} [Group M] {a b c : M} (h : a = c * b * c⁻¹) :
    b = c⁻¹ * a * c⁻¹⁻¹ := by
  rw [h]; group

/-- The pointwise inner descent law of `Y`, solved for the conjugate in the target. -/
theorem rationalConjugate_inner (Y : P.Inner D) (σ : Gal F)
    (y : rationalPoints (overClosure Y.B)) :
    rationalConjugate F (AlgebraicClosure F) P.H σ (rationalPoints.map Y.e.hom y) =
      ((geomEquiv P.H).symm (GaloisH1.onPoints P.j (D.u σ)))⁻¹ *
        rationalPoints.map Y.e.hom (rationalConjugate F (AlgebraicClosure F) Y.B σ y) *
        ((geomEquiv P.H).symm (GaloisH1.onPoints P.j (D.u σ)))⁻¹⁻¹ :=
  conj_inv_of_eq
    (group_descent_on_points Y.e (fun σ => GaloisH1.onPoints P.j (D.u σ)) Y.descent σ y)

/-- The Galois conjugate of the inner isomorphism of `Y` is the isomorphism followed by an
inner automorphism. -/
theorem descentConjugate_inner (Y : P.Inner D) (σ : Gal F) :
    descentConjugate (GaloisPointComparison.baseMap F (AlgebraicClosure F))
        (galoisBaseMap F (AlgebraicClosure F) σ) (galoisBaseMap_over F (AlgebraicClosure F) σ)
        Y.e.hom =
      Y.e.hom ≫ ((overClosure P.H).innerIso
        ((geomEquiv P.H).symm (GaloisH1.onPoints P.j (D.u σ)))⁻¹).hom :=
  descentConjugate_eq_comp_innerIso σ Y.reductive P.reductive Y.e _ (rationalConjugate_inner Y σ)

/-- `descentConjugate_inner` in the notation of the geometric adelic transport. -/
theorem galoisConj_inner (Y : P.Inner D) (σ : Gal F) :
    galoisConj% σ (Y.e.hom : closure% Y.B ⟶ closure% P.H) =
      Y.e.hom ≫ ((closure% P.H).innerIso
        ((geomEquiv P.H).symm (GaloisH1.onPoints P.j (D.u σ)))⁻¹).hom :=
  descentConjugate_inner Y σ

/-- The inverse of the twisting cochain value, as a geometric adelic point of the
enlargement. -/
theorem wideConst_inner (σ : Gal F) :
    wideConst (H := P.H) ((geomEquiv P.H).symm (GaloisH1.onPoints P.j (D.u σ)))⁻¹ =
      (wideMap P.j (diagonal L.group (D.u σ)))⁻¹ := by
  rw [wideConst_eq_diagonal, map_inv, map_inv, wideMap_diagonal]
  exact congrArg (fun v => (diagonal P.H v)⁻¹) ((geomEquiv P.H).apply_symm_apply _)

/-- Galois action on the inner transport conjugates the transported Galois translate
by the inverse of the twisting cochain value. -/
theorem action_wide (Y : P.Inner D) (σ : Gal F) (w : WidePoints Y.B) :
    action P.H σ (Y.wide w) =
      (wideMap P.j (diagonal L.group (D.u σ)))⁻¹ * Y.wide (action Y.B σ w) *
        wideMap P.j (diagonal L.group (D.u σ)) := by
  rw [wide_eq_wideTransport, action_wideTransport_of_eq σ _ _ (galoisConj_inner Y σ),
    wideTransport_comp_innerIso, wideConst_inner, inv_inv]

/-- Right translation by the inner group does not change the discrepancy. -/
theorem discrepancy_acts (Y : P.Inner D) (x : WidePoints P.H) (g : AdelicGroupPoints F Y.B)
    (σ : Gal F) : P.discrepancy D (Y.acts x g) σ = P.discrepancy D x σ := by
  have hw := action_wide Y σ (extend Y.B g)
  rw [action_extend] at hw
  rw [Enlargement.discrepancy, Enlargement.discrepancy, Enlargement.Inner.acts, map_mul, hw]
  group

/-- Right translation by the inner group preserves admissibility. -/
theorem admissible_acts (Y : P.Inner D) {x : WidePoints P.H} (hx : P.Admissible D x)
    (g : AdelicGroupPoints F Y.B) : P.Admissible D (Y.acts x g) := by
  obtain ⟨b, hb, hd, hc, hr⟩ := hx
  exact ⟨b, hb, hd, hc, fun σ => by rw [discrepancy_acts]; exact hr σ⟩

end Bridge

end Langlands.Stabilization.TwistedElliptic
