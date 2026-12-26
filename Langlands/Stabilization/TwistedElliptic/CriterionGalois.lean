import Langlands.Stabilization.TwistedElliptic.CriterionAdelic
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Galois descent of the chart isomorphism on geometric adelic points -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

/-- `Spec σ` on the algebraic closure. -/
abbrev specGal (σ : Gal F) :
    Spec (CommRingCat.of (AlgebraicClosure F)) ⟶ Spec (CommRingCat.of (AlgebraicClosure F)) :=
  Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)

omit [NumberField F] in
theorem specGal_comp (σ : Gal F) : specGal σ ≫ toAlgebraicClosure F = toAlgebraicClosure F := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact σ.commutes x

/-- `σ` acting on the coefficient factor of `H ×_F F̄`. -/
def galPullback (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) :
    pullback H.X.hom (toAlgebraicClosure F) ⟶ pullback H.X.hom (toAlgebraicClosure F) :=
  pullback.map _ _ _ _ (𝟙 _) (specGal σ) (𝟙 _) (by simp)
    (by rw [specGal_comp, Category.comp_id])

omit [NumberField F] in
@[reassoc (attr := simp)]
theorem galPullback_fst (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) :
    galPullback H σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [galPullback]

omit [NumberField F] in
@[reassoc (attr := simp)]
theorem galPullback_snd (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F) :
    galPullback H σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specGal σ := by
  simp [galPullback]

omit [NumberField F] in
/-- A rational point of the base change lies over the identity of `Spec F̄`. -/
@[reassoc]
theorem rationalPoint_snd (H : GroupScheme (Spec (CommRingCat.of F)))
    (w : rationalPoints (overClosure H)) :
    w.left ≫ pullback.snd H.X.hom (toAlgebraicClosure F) = 𝟙 _ :=
  Over.w w

omit [NumberField F] in
/-- Rational conjugation by `σ`, seen on the projection to the original group. -/
@[reassoc]
theorem rationalConjugate_fst (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F)
    (n : rationalPoints (overClosure H)) :
    (rationalConjugate F (AlgebraicClosure F) H σ n).left ≫
        pullback.fst H.X.hom (toAlgebraicClosure F) =
      specGal σ ≫ n.left ≫ pullback.fst H.X.hom (toAlgebraicClosure F) := by
  rw [← baseChangeCoeffEquiv_left, baseChangeCoeffEquiv_rationalConjugate]
  change galoisBaseMap F (AlgebraicClosure F) σ ≫
    (baseChangeCoeffEquiv F (AlgebraicClosure F) H n).left = _
  rw [baseChangeCoeffEquiv_left]
  rfl

omit [NumberField F] in
/-- On rational points, the coefficient action of `σ` is rational conjugation by `σ`. -/
@[reassoc]
theorem rationalConjugate_galPullback (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Gal F)
    (w : rationalPoints (overClosure H)) :
    (rationalConjugate F (AlgebraicClosure F) H σ w).left ≫ galPullback H σ =
      specGal σ ≫ w.left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, galPullback_fst, rationalConjugate_fst]
  · rw [Category.assoc, Category.assoc, galPullback_snd, rationalPoint_snd_assoc,
      rationalPoint_snd]
    exact (Category.comp_id _).symm

/-- The `σ`-conjugate of a morphism of base changes over `F̄`. -/
def galConj {H₁ H₂ : GroupScheme (Spec (CommRingCat.of F))} (σ : Gal F)
    (f : (overClosure H₁).X ⟶ (overClosure H₂).X) : (overClosure H₁).X ⟶ (overClosure H₂).X :=
  Over.homMk
    (pullback.lift (galPullback H₁ σ ≫ f.left ≫ pullback.fst _ _) (pullback.snd _ _) (by
      have hf : f.left ≫ pullback.snd H₂.X.hom (toAlgebraicClosure F) =
          pullback.snd H₁.X.hom (toAlgebraicClosure F) := Over.w f
      simp only [Category.assoc, pullback.condition, reassoc_of% hf, galPullback_snd_assoc,
        specGal_comp]))
    (pullback.lift_snd _ _ _)

omit [NumberField F] in
@[reassoc (attr := simp)]
theorem galConj_fst {H₁ H₂ : GroupScheme (Spec (CommRingCat.of F))} (σ : Gal F)
    (f : (overClosure H₁).X ⟶ (overClosure H₂).X) :
    (galConj σ f).left ≫ pullback.fst H₂.X.hom (toAlgebraicClosure F) =
      galPullback H₁ σ ≫ f.left ≫ pullback.fst _ _ :=
  pullback.lift_fst _ _ _

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

omit [NumberField F] in
/-- Galois descent of the chart isomorphism as morphisms of schemes: the
`σ`-conjugate of `ψ` is `ψ` followed by conjugation by `u_σ⁻¹`. -/
theorem galConj_groupIso (hG : IsConnectedReductive G) (σ : Gal F) :
    galConj σ D.groupIso.hom.hom.hom = D.groupIso.hom.hom.hom ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm (D.u σ))⁻¹).hom.hom.hom := by
  have := hG.smooth
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  have : GeometricallyReduced G.X.hom :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth G.X.hom
  have : IsReduced (overClosure G).X.left :=
    GeometricallyReduced.geometrically_isReduced (toAlgebraicClosure F) _ _
      (.of_hasPullback G.X.hom _)
  have : LocallyOfFiniteType (overClosure G).X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom (toAlgebraicClosure F))
    infer_instance
  have : IsSeparated (overClosure L.group).X.hom := by
    change IsSeparated (pullback.snd L.group.X.hom (toAlgebraicClosure F))
    infer_instance
  apply hom_ext_rationalPoints
  intro z
  obtain ⟨w, rfl⟩ := (rationalConjugate F (AlgebraicClosure F) G σ).surjective z
  have hd := PinnedTwist.group_descent_on_points D.groupIso D.u D.group_descent σ w
  have h2 : rationalConjugate F (AlgebraicClosure F) G σ w ≫ D.groupIso.hom.hom.hom ≫
      ((overClosure L.group).innerIso ((geomEquiv L.group).symm (D.u σ))⁻¹).hom.hom.hom =
      rationalConjugate F (AlgebraicClosure F) L.group σ
        (rationalPoints.mapEquiv D.groupIso w) := by
    rw [← Category.assoc, comp_innerIso_hom, constantPoint_self]
    change _ * rationalPoints.mapEquiv D.groupIso
      (rationalConjugate F (AlgebraicClosure F) G σ w) * _ = _
    rw [hd]
    group
  rw [h2]
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left, Category.assoc, galConj_fst, rationalConjugate_galPullback_assoc,
      rationalConjugate_fst]
    rfl
  · exact (rationalPoint_snd _ _).trans (rationalPoint_snd _ _).symm

/-- `Spec` of the Galois action on the geometric adeles lies over `Spec σ`. -/
theorem specSigma_structure (σ : Gal F) :
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op).left ≫
        ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))).hom =
      ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))).hom ≫
        specGal σ := by
  rw [algSpec_obj_hom, algSpec_map_left]
  change Spec.map (CommRingCat.ofHom (sigma σ).toRingHom) ≫ _ = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- An adelic point, extended to the geometric adeles and read on the base
change, is fixed by the Galois action on coefficients. -/
theorem specSigma_extend (σ : Gal F) (y : Lie.AffinePoints G 𝔸[F]) :
    ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op).left ≫
        ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
          (extend G y)).left =
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
          (extend G y)).left ≫ galPullback G σ := by
  have hfst : ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
      (extend G y)).left ≫ pullback.fst G.X.hom (toAlgebraicClosure F) = (extend G y).left := by
    have h := Lie.affineBaseChangeEquiv_left F (AlgebraicClosure F) G (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm (extend G y))
    rw [MulEquiv.apply_symm_apply] at h
    exact h.symm
  have hsnd : ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
      (extend G y)).left ≫ pullback.snd G.X.hom (toAlgebraicClosure F) =
      ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))).hom :=
    Over.w _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, galPullback_fst, hfst]
    exact congrArg (fun x => x.left) (action_extend G σ y)
  · rw [Category.assoc, Category.assoc, galPullback_snd, reassoc_of% hsnd, hsnd]
    exact specSigma_structure σ

/-- On geometric adelic points coming from adelic points, `ψ`
intertwines the Galois action up to conjugation by `u_σ`. -/
theorem psiAdelic_action_extend (hG : IsConnectedReductive G) (σ : Gal F)
    (y : Lie.AffinePoints G 𝔸[F]) :
    action L.group σ (D.psiAdelic (extend G y)) =
      (diagonal L.group (D.u σ))⁻¹ * D.psiAdelic (extend G y) * diagonal L.group (D.u σ) := by
  have hc : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((overClosure L.group).constantPoint ((geomEquiv L.group).symm (D.u σ))⁻¹
        ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
          (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F))))) =
      (diagonal L.group (D.u σ))⁻¹ := by
    rw [← map_inv (geomEquiv L.group).symm, affineBaseChangeEquiv_constantPoint, map_inv]
  have key : Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm (extend G y) ≫
        D.groupIso.hom.hom.hom ≫
          ((overClosure L.group).innerIso ((geomEquiv L.group).symm (D.u σ))⁻¹).hom.hom.hom) =
      (diagonal L.group (D.u σ))⁻¹ * D.psiAdelic (extend G y) * diagonal L.group (D.u σ) := by
    rw [← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv, hc, inv_inv]
    rfl
  rw [← key, ← galConj_groupIso D hG σ]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left]
  change ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom (sigma σ)).op).left ≫
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm (extend G y) ≫
        D.groupIso.hom.hom.hom)).left = _
  have h1 : (galConj σ D.groupIso.hom.hom.hom).left ≫
      pullback.fst L.group.X.hom (algebraBaseMap F (AlgebraicClosure F)) =
      galPullback G σ ≫ D.groupIso.hom.hom.hom.left ≫
        pullback.fst L.group.X.hom (algebraBaseMap F (AlgebraicClosure F)) :=
    galConj_fst σ _
  rw [Lie.affineBaseChangeEquiv_left, Over.comp_left, Over.comp_left]
  simp only [Category.assoc]
  rw [h1, reassoc_of% (specSigma_extend (G := G) σ y)]

end TwistedInnerForm

end Langlands.Stabilization.TwistedElliptic
