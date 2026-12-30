import Langlands.Stabilization.TwistedElliptic.SpecialSupport
import Langlands.Stabilization.TwistedElliptic.SpecialValues
import Langlands.Stabilization.TwistedElliptic.SpecialInvariantValues
import Langlands.Stabilization.TwistedElliptic.IdeleValueMap
import Langlands.GroupScheme.FppfAffineModel

/-! # Finite invariant values of special prenorms over compact support -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic
universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 1024

namespace SpecialSupport

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i} {P : Enlargement M R} {δ : AdelicGroupPoints F G}

local notation "K" => AlgebraicClosure F

/-- An injective extension of coefficients suffices to split the transporter. -/
theorem affine_conj (h : P.LocallyEverywhere D δ) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra F A) (e : GeomAdeles F →ₐ[F] A),
      Function.Injective e ∧ ∃ g : Lie.AffinePoints L.group A,
        Lie.affineMap L.group e (D.phiAdelic δ) = g⁻¹ *
          Lie.affineMap L.group e (diagonal L.group q) * (g ≫ L.twist.hom.hom.hom) := by
  obtain ⟨U, v, g, hf, hs, hp, he⟩ := local_conj h
  have : IsAffine (geomAdelicSpec F).left := inferInstanceAs
    (IsAffine (Spec (CommRingCat.of (GeomAdeles F))))
  obtain ⟨C, p, w, hc, hfp, _, hsp, hw⟩ := FppfAffineModel.exists_affine_refinement v.left
  let A := Γ(C, ⊤)
  let e₀ : CommRingCat.of (GeomAdeles F) ⟶ A := Spec.preimage (C.isoSpec.inv ≫ p)
  have he₀ : Spec.map e₀ = C.isoSpec.inv ≫ p := Spec.map_preimage _
  have hinj : Function.Injective e₀.hom := by
    apply RingHom.FaithfullyFlat.injective
    apply (flat_and_surjective_SpecMap_iff e₀).mp
    rw [he₀]
    exact ⟨inferInstance, inferInstance⟩
  let : Algebra F A := (e₀.hom.comp (algebraMap F (GeomAdeles F))).toAlgebra
  let e : GeomAdeles F →ₐ[F] A := ⟨e₀.hom, fun _ => rfl⟩
  let b := (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom e).op
  have hb : b.left = C.isoSpec.inv ≫ w ≫ v.left := by rw [hw]; exact he₀
  let a : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F A)) ⟶ U :=
    Over.homMk (C.isoSpec.inv ≫ w) (by
      rw [← Over.w v, ← Category.assoc, Category.assoc C.isoSpec.inv w, ← hb, Over.w b])
  have ha : a ≫ v = b := Over.OverMorphism.ext (by
    change (C.isoSpec.inv ≫ w) ≫ v.left = b.left
    rw [Category.assoc, hb])
  refine ⟨A, inferInstance, inferInstance, e, hinj, a ≫ g, ?_⟩
  change b ≫ D.phiAdelic δ = _ * (b ≫ diagonal L.group q) * _
  rw [← ha, Category.assoc, he, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    Category.assoc, Category.assoc]

/-- Equality of invariant values descends from the splitting algebra. -/
theorem value_eq [IsAffineHom (overClosure L.group).X.hom]
    (s : Lie.coordinateAlgebra (overClosure L.group))
    (hs : ∀ (A : Type u) [CommRing A] [Algebra K A]
        (g p : Lie.AffinePoints (overClosure L.group) A),
        Lie.pointCoordinates (overClosure L.group) (g⁻¹ * p * (g ≫ L.twistClosure.hom.hom.hom)) s =
          Lie.pointCoordinates (overClosure L.group) p s)
    (h : P.LocallyEverywhere D δ) :
    Lie.pointCoordinates (overClosure L.group) (liftPoint L.group (GeomAdeles F) (D.phiAdelic δ)) s =
      Lie.pointCoordinates (overClosure L.group) (liftPoint L.group K q) s ⊗ₜ[F] (1 : 𝔸[F]) := by
  obtain ⟨A, cA, aA, e, hinj, g, he⟩ := affine_conj h
  let eK := e.comp (Algebra.TensorProduct.includeLeft : K →ₐ[F] GeomAdeles F)
  let : Algebra K A := eK.toRingHom.toAlgebra
  let : IsScalarTower F K A := IsScalarTower.of_algebraMap_eq fun r => (eK.commutes r).symm
  let φ : GeomAdeles F →ₐ[K] A := ⟨e.toRingHom, fun _ => rfl⟩
  have htw : liftPoint L.group A (g ≫ L.twist.hom.hom.hom) =
      liftPoint L.group A g ≫ L.twistClosure.hom.hom.hom := by
    apply (Lie.affineBaseChangeEquiv F K L.group A).injective
    refine Eq.trans ?_ (affineBaseChangeEquiv_comp F K L.twist.hom A (liftPoint L.group A g)).symm
    simp only [liftPoint, MulEquiv.apply_symm_apply]
  have hi : Lie.pointCoordinates (overClosure L.group)
        (liftPoint L.group (GeomAdeles F) (D.phiAdelic δ)) s =
      Lie.pointCoordinates (overClosure L.group)
        (liftPoint L.group (GeomAdeles F) (diagonal L.group q)) s := by
    apply (show Function.Injective φ from hinj)
    have hφeval (z : Lie.AffinePoints (overClosure L.group) (GeomAdeles F)) :
        φ (Lie.pointCoordinates (overClosure L.group) z s) =
        Lie.pointCoordinates (overClosure L.group) (Lie.affineMap (overClosure L.group) φ z) s := by
      rw [Lie.pointCoordinates_naturality, AlgHom.comp_apply]
    rw [hφeval, hφeval, liftPoint_map, liftPoint_map]
    have hφ : φ.restrictScalars F = e := rfl
    rw [hφ, he, map_mul (liftPoint L.group A), map_mul (liftPoint L.group A),
      map_inv (liftPoint L.group A), htw]
    exact hs A _ _
  rw [hi, liftPoint_diagonal, Lie.pointCoordinates_naturality, AlgHom.comp_apply]
  rfl

end SpecialSupport

open SpecialSupport

/-- After bounding the central translation, each invariant has constant
geometric adelic value on a transporter and hence only finitely many
possible values by the discreteness of the principal adeles. -/
theorem specialInvariantValues : SpecialInvariantValuesStatement.{u} := by
  intro F _ _ G hG θ L D hr Ω hΩ
  obtain ⟨C, hC, hc⟩ := compact_representatives (D := D) hG hr Ω hΩ
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := L.reductiveClosure.isAffineHom
  intro _ _ s hs
  let t := Lie.pointCoordinates (overClosure L.group) (universalImage D) s
  apply (finite_constant_values (evalAdelic G) (continuous_evalAdelic G) t hC).subset
  rintro _ ⟨r, ⟨N, W, Y, z, d, hd, hy⟩, rfl⟩
  refine ⟨d, hc Y z d hd hy, ?_⟩
  refine Eq.trans ?_ (value_eq s hs hy)
  dsimp only [t]
  rw [← specialize_image, Lie.pointCoordinates_naturality, AlgHom.comp_apply]

end Langlands.Stabilization.TwistedElliptic
