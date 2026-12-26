import Langlands.Stabilization.TwistedElliptic.ObstructionClass
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Adelic points under the chart isomorphism of a twisted inner form -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}

/-- A geometric point, extended as a constant family over the geometric
adeles of the base-changed group, is its diagonal geometric adelic point. -/
theorem affineBaseChangeEquiv_constantPoint (H : GroupScheme (Spec (CommRingCat.of F)))
    (o : Geom H) :
    Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
        ((overClosure H).constantPoint ((geomEquiv H).symm o)
          ((algSpec (CommRingCat.of (AlgebraicClosure F))).obj
            (Opposite.op (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F))))) =
      diagonal H o := by
  conv_rhs => rw [← (geomEquiv H).apply_symm_apply o]
  generalize (geomEquiv H).symm o = o'
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left]
  simp only [diagonal, geomEquiv, Over.comp_left, constantPoint]
  rw [Lie.affineMap_apply, Over.comp_left, GaloisPointComparison.baseChangeCoeffEquiv_left]
  exact Category.assoc _ _ _

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

/-- The group isomorphism `ψ` of the chart on geometric adelic points. -/
def psiAdelic : WidePoints G →* WidePoints L.group :=
  ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)).toMonoidHom.comp
      ((overClosure G).affinePointsTarget D.groupIso.hom
        (CommAlgCat.of (AlgebraicClosure F) (GeomAdeles F)))).comp
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm.toMonoidHom

/-- `ψ` reads a geometric adelic point on the base change over `F̄` and
composes it with the chart isomorphism. -/
theorem psiAdelic_apply (g : WidePoints G) :
    D.psiAdelic g = Lie.affineBaseChangeEquiv F (AlgebraicClosure F) L.group (GeomAdeles F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm g ≫
        D.groupIso.hom.hom.hom) := rfl

/-- The adelic chart map `φ` is `ψ` on the extended point, translated by the
diagonal origin of the chart. -/
theorem phiAdelic_eq (δ : Lie.AffinePoints G 𝔸[F]) :
    D.phiAdelic δ = D.psiAdelic (extend G δ) * diagonal L.group D.origin := rfl

/-- The compatibility of the chart with the twists, on geometric adelic
points: `ψ ∘ θ = Int(origin) ∘ θ* ∘ ψ`. -/
theorem psiAdelic_twist (g : WidePoints G) :
    D.psiAdelic (wideMap θ.hom g) =
      diagonal L.group D.origin * wideMap L.twist.hom (D.psiAdelic g) *
        (diagonal L.group D.origin)⁻¹ := by
  have h1 : (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm
      (wideMap θ.hom g) =
        (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).symm g ≫
          ((GroupScheme.baseChange (toAlgebraicClosure F)).map θ.hom).hom.hom := by
    apply (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (GeomAdeles F)).injective
    rw [MulEquiv.apply_symm_apply]
    erw [Lie.affineBaseChangeEquiv_target]
    rw [MulEquiv.apply_symm_apply]
    rfl
  have h2 : ((GroupScheme.baseChange (toAlgebraicClosure F)).map θ.hom).hom.hom ≫
      D.groupIso.hom.hom.hom =
      D.groupIso.hom.hom.hom ≫
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map L.twist.hom).hom.hom ≫
        ((overClosure L.group).innerIso ((geomEquiv L.group).symm D.origin)).hom.hom.hom := by
    have := congrArg (fun i => i.hom.hom.hom) D.compatible
    simp only [Iso.trans_hom, Functor.mapIso_hom] at this
    exact this
  rw [psiAdelic_apply, psiAdelic_apply, h1, Category.assoc, h2, ← Category.assoc,
    ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv,
    affineBaseChangeEquiv_constantPoint]
  congr 2
  exact Lie.affineBaseChangeEquiv_target F (AlgebraicClosure F) L.twist.hom _

/-- Extending coefficients from the adeles commutes with the twisting automorphism. -/
theorem extend_twist (y : Lie.AffinePoints G 𝔸[F]) :
    extend G (G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y) =
      wideMap θ.hom (extend G y) := by
  simp only [extend, wideMap, Lie.affineMap_apply, affinePointsTarget_apply, Category.assoc]

/-- Twisted conjugation by `y ∈ G(𝔸_F)` becomes twisted conjugation by `ψ(y)`
in the quasi-split chart. -/
theorem phiAdelic_conj (δ y : Lie.AffinePoints G 𝔸[F]) :
    D.phiAdelic (y⁻¹ * δ * G.affinePointsTarget θ.hom (CommAlgCat.of F 𝔸[F]) y) =
      (D.psiAdelic (extend G y))⁻¹ * D.phiAdelic δ *
        wideMap L.twist.hom (D.psiAdelic (extend G y)) := by
  simp only [phiAdelic_eq, map_mul, map_inv, extend_twist, psiAdelic_twist]
  group

end TwistedInnerForm

/-- The geometric-point comparison of the base change, written with the
affine pullback comparison over the algebraic closure. -/
theorem geomEquiv_eq_affineBaseChangeEquiv (H : GroupScheme (Spec (CommRingCat.of F)))
    (x : rationalPoints (overClosure H)) :
    geomEquiv H x = Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (AlgebraicClosure F)
      (GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure H) x) := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, GaloisPointComparison.rationalCoeffEquiv_left]
  exact GaloisPointComparison.baseChangeCoeffEquiv_left F (AlgebraicClosure F) H x

/-- The geometric isomorphism on geometric points, in affine pullback coordinates. -/
theorem geomIso_eq_affineBaseChangeEquiv {H K : GroupScheme (Spec (CommRingCat.of F))}
    (e : overClosure H ≅ overClosure K) (x : Geom H) :
    geomIso e x = Lie.affineBaseChangeEquiv F (AlgebraicClosure F) K (AlgebraicClosure F)
      ((Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (AlgebraicClosure F)).symm x ≫
        e.hom.hom.hom) := by
  have hx : (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (AlgebraicClosure F)).symm x =
      GaloisPointComparison.rationalCoeffEquiv (AlgebraicClosure F) (overClosure H)
        ((geomEquiv H).symm x) := by
    rw [MulEquiv.symm_apply_eq, ← geomEquiv_eq_affineBaseChangeEquiv, MulEquiv.apply_symm_apply]
  rw [hx, geomIso, MulEquiv.trans_apply, MulEquiv.trans_apply,
    geomEquiv_eq_affineBaseChangeEquiv]
  congr 1

/-- Geometric points of the base change, extended to the geometric adeles,
give the diagonal points. -/
theorem affineBaseChangeEquiv_diagonal (H : GroupScheme (Spec (CommRingCat.of F)))
    (x : Lie.AffinePoints (overClosure H) (AlgebraicClosure F)) :
    Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F)
        (Lie.affineMap (overClosure H) (Algebra.ofId (AlgebraicClosure F) (GeomAdeles F)) x) =
      diagonal H (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (AlgebraicClosure F) x) := by
  rw [Lie.affineBaseChangeEquiv_naturality]
  rfl

/-- Extension of a rational point to the adeles and then to the geometric
adeles is its diagonal geometric point. -/
theorem extend_adelicPoint (p : rationalPoints G) :
    extend G (adelicPoint p) = diagonal G (geometricPoint p) := by
  change Lie.affineMap G _ (Lie.affineMap G _ _) = Lie.affineMap G _ (Lie.affineMap G _ _)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  exact congrArg (fun f => Lie.affineMap G f _) (Subsingleton.elim _ _)

namespace TwistedInnerForm

variable (D : TwistedInnerForm θ L)

/-- On diagonal points, `ψ` is the geometric group isomorphism. -/
theorem psiAdelic_diagonal (x : Geom G) :
    D.psiAdelic (diagonal G x) = diagonal L.group (geomIso D.groupIso x) := by
  obtain ⟨x, rfl⟩ :=
    (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) G (AlgebraicClosure F)).surjective x
  rw [psiAdelic_apply, geomIso_eq_affineBaseChangeEquiv, MulEquiv.symm_apply_apply,
    ← affineBaseChangeEquiv_diagonal, MulEquiv.symm_apply_apply,
    ← affineBaseChangeEquiv_diagonal]
  congr 1

/-- On the adelic point of a rational point, `φ` is diagonal. -/
theorem phiAdelic_adelicPoint (p : rationalPoints G) :
    D.phiAdelic (adelicPoint p) = diagonal L.group (D.phi (geometricPoint p)) := by
  rw [phiAdelic_eq, extend_adelicPoint, psiAdelic_diagonal, phi, chartMap, map_mul]

end TwistedInnerForm

end Langlands.Stabilization.TwistedElliptic
