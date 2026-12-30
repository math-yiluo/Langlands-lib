import Langlands.Stabilization.TwistedElliptic.NormFamilyLevel
import Langlands.Stabilization.TwistedElliptic.AdelicNormFamily
import Langlands.Stabilization.TwistedElliptic.InnerComparison

/-! # Continuity and openness for the inner comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

variable {F : Type u} [Field F] [NumberField F]

namespace Adelic

variable (L : FiniteGaloisIntermediateField F (AlgebraicClosure F))
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

private theorem level_extend (x : Points T 𝔸[F]) :
    Lie.affineMap T.toGrp (Elliptic.levelMap L.1)
      (TensorGaloisPoint.extend F L 𝔸[F] T.toGrp x) = extend T.toGrp x := by
  rw [TensorGaloisPoint.extend, ← Lie.affineMap_comp, Elliptic.levelMap,
    Algebra.TensorProduct.map_comp_includeRight]
  rfl

private theorem level_action (σ : Gal F) (z : Points T (L ⊗[F] 𝔸[F])) :
    action T.toGrp σ (Lie.affineMap T.toGrp (Elliptic.levelMap L.1) z) =
      Lie.affineMap T.toGrp (Elliptic.levelMap L.1)
        (TensorGaloisPoint.conjugate F L 𝔸[F] T.toGrp (σ.restrictNormal L) z) :=
  (Elliptic.affineMap_levelMap_conjugate T.toGrp L.1 σ z).symm

variable [IsAffine T.X.left]
    [IsAffine (GaloisPointComparison.baseChanged F L T.toGrp).X.left]
    [LocallyOfFiniteType (GaloisPointComparison.baseChanged F L T.toGrp).X.hom]
    {U : GroupScheme (Spec (CommRingCat.of L))} [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]

private theorem extend_normFamily (d : U ≅ GaloisPointComparison.baseChanged F L T.toGrp)
    (s : (L ≃ₐ[F] L) → Gal F) (hs : ∀ k, (s k).restrictNormal L = k)
    (p : Global.AdelicGroupPoints F (AffineWeil.groupScheme F L U)) :
    extend T.toGrp (normFamily F L T d p) =
      ∏ k, action T.toGrp (s k) (Lie.affineMap T.toGrp (Elliptic.levelMap L.1)
        (Lie.affineBaseChangeEquiv F L T.toGrp (L ⊗[F] 𝔸[F])
          (AffineWeil.pointsEquiv F L U 𝔸[F] p ≫ d.hom.hom.hom))) := by
  let y := (AffineWeil.groupScheme F L U).affinePointsTarget
    (AffineWeil.map F L d.hom) (CommAlgCat.of F 𝔸[F]) p
  have he : normFamily F L T d p = y ≫ (GaloisNorm.norm F L T).hom.hom := by
    change p ≫ ((AffineWeil.map F L d.hom ≫ GaloisNorm.norm F L T).hom.hom) = _
    rw [Grp.comp_hom_hom, ← Category.assoc]
    rfl
  rw [he, GaloisNorm.norm_affinePoints, ← level_extend L, TensorGaloisPoint.extend_norm, map_prod]
  unfold y
  rw [AffineWeil.map_affinePoints]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [level_action, hs]
  rfl

end Adelic

private theorem transport_continuous_open
    {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
    {e : Geom G → Geom H} {A : R.Alignment S e} {B : A.Correction}
    {φ : R.tori.classes.Transport S.tori.classes} (hφ : A.Induces B φ) :
    Continuous (φ.onH0 : R.ClassH0 → S.ClassH0) ∧
      IsOpenMap (φ.onH0 : R.ClassH0 → S.ClassH0) := by
  obtain ⟨L,d,hR,hS,hl,hd⟩ :=
    exists_norm_level R.torusV S.torusV A.c (w := B.W) B.lcV B.lcW
  have := SplittingAssembly.isAffine_of_isTorus _ R.torusV
  have := SplittingAssembly.isAffine_of_isTorus _ S.torusV
  have := locallyOfFiniteType_of_isTorus R.torusV
  have := locallyOfFiniteType_of_isTorus S.torusV
  have := SplittingAssembly.isAffine_of_isTorus _ hR.isTorus
  have := SplittingAssembly.isAffine_of_isTorus _ hS.isTorus
  have := locallyOfFiniteType_of_isTorus hR.isTorus
  have := locallyOfFiniteType_of_isTorus hS.isTorus
  let U := GaloisPointComparison.baseChanged F L R.V.toGrp
  let f := normFamily F L R.V (Iso.refl U)
  let g := normFamily F L S.V d
  obtain ⟨cf, of'⟩ := normFamily_continuous_open F L R.V hR (Iso.refl U)
  obtain ⟨cg, og⟩ := normFamily_continuous_open F L S.V hS d
  refine hφ.continuous_open_of_normPair 1 f g (map_one f) (map_one g) cf of' cg og ?_
  intro p
  let r : Gal F →* (L ≃ₐ[F] L) := AlgEquiv.restrictNormalHom L
  obtain ⟨s,hs⟩ := (show Function.Surjective r from
    AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)).hasRightInverse
  let x := AffineWeil.pointsEquiv F L U 𝔸[F] p
  let z := Lie.affineBaseChangeEquiv F L R.V.toGrp (L ⊗[F] 𝔸[F]) x
  refine ⟨L ≃ₐ[F] L, inferInstance, s, Lie.affineMap R.V.toGrp (Elliptic.levelMap L.1) z,
    ?_, ?_, ?_⟩
  · rw [Adelic.extend_normFamily L R.V (Iso.refl U) s hs p]
    simp only [Iso.refl_hom, Grp.id_hom_hom, Category.comp_id]
    rfl
  · rw [Adelic.extend_normFamily L S.V d s hs p, ← hd x]
  · intro σ
    refine ⟨Equiv.mulLeft (r σ), fun k => ?_⟩
    have he : (σ * s k).restrictNormal L = (s (r σ * k)).restrictNormal L := by
      change r (σ * s k) = r (s (r σ * k))
      rw [map_mul, hs k, hs (r σ * k)]
    refine ⟨?_, hl _ _ he⟩
    rw [Adelic.level_action, Adelic.level_action, he]
    rfl

theorem innerContinuity : InnerContinuityStatement.{u} := by
  intro F _ _ G I _ _ _ i L q M e _ T R A B φ hφ
  exact transport_continuous_open hφ

end Langlands.Stabilization.TwistedElliptic
