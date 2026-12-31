import Langlands.Stabilization.TwistedElliptic.AffineNeutralDescent
import Langlands.Stabilization.TwistedElliptic.RelativeTwistedFixed
import Langlands.Stabilization.TwistedElliptic.SpecialLocalSignProof
import Langlands.Stabilization.TwistedElliptic.GeomAdelicDescent

/-! # Geometry of the full twisted centralizer of a special endpoint -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.SpecialEndpoint

open GroupScheme Global Adelic Centralizer GaloisPointComparison CosetChart

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {δ : AdelicGroupPoints F G} {x : WidePoints P.H}

/-- The inverse chart point and the endpoint are twisted conjugate on an fppf
cover of the geometric adeles. -/
theorem local_twist (hx : P.IsTransporter D δ x) (p : Geom G) (hp : D.phi p = q) :
    ∃ (V : Over (Spec (CommRingCat.of F))) (v : V ⟶ geomAdelicSpec F) (y : V ⟶ G.X),
      Flat v.left ∧ Surjective v.left ∧ LocallyOfFinitePresentation v.left ∧
      y * (v ≫ extend G δ) = (v ≫ diagonal G p) * (y ≫ θ.hom.hom.hom) := by
  obtain ⟨V, v, z, f, hf, hs, hl, he⟩ := P.local_factors x
  obtain ⟨y, rfl⟩ := chart_surjective D v f
  refine ⟨V, v, y, hf, hs, hl, ?_⟩
  have ht := congrArg (fun t => v ≫ t) (mul_inv_eq_iff_eq_mul.mp hx.1)
  change v ≫ (x * (D.phiAdelic δ ≫ P.j.hom.hom)) =
    v ≫ ((diagonal L.group q ≫ P.j.hom.hom) * (x ≫ P.twist.hom.hom.hom)) at ht
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc v x, he, MonObj.mul_comp,
    Category.assoc z, ← Grp.comp_hom_hom, P.onCenter,
    Category.assoc (chart D v y), ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom] at ht
  have hz : z ≫ P.z.hom.hom ∈ (center P.H).carrier V := P.central _ ⟨z, rfl⟩
  rw [mul_assoc, ← mul_assoc (v ≫ _), ← (commute_of_mem_center hz _).eq,
    mul_assoc (z ≫ _)] at ht
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  have h : chart D v y * (v ≫ D.phiAdelic δ) =
      (v ≫ diagonal L.group q) * (chart D v y ≫ L.twist.hom.hom.hom) := by
    apply (cancel_mono P.j.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc v, Category.assoc v,
      Category.assoc (chart D v y)]
    exact mul_left_cancel ht
  apply chart_injective D v
  rw [chart_mul, chart_mul, chart_twist, chart_wide, chart_wide, D.psiAdelic_diagonal]
  change geomIso D.groupIso p * D.origin = q at hp
  rw [← hp, map_mul, D.phiAdelic_eq, MonObj.comp_mul, MonObj.comp_mul] at h
  calc
    _ = chart D v y * ((v ≫ D.psiAdelic (extend G δ)) * (v ≫ diagonal L.group D.origin)) *
        (v ≫ diagonal L.group D.origin)⁻¹ := by group
    _ = _ := by rw [h]; group

variable [IsAffineHom G.X.hom]

omit [NumberField F] in
/-- The field-valued case agrees with the centralizer used by the local sign. -/
theorem fixed_field (hG : IsConnectedReductive G) {K : Type u} [Field K] [Algebra F K]
    (p : Lie.AffinePoints G K) :
    Nonempty ((fixed θ (U := Over.mk (baseMap F K)) p).group ≅
      (full (hG.baseChange_fieldPoint (baseMap F K))
        ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
        ((baseChangeCoeffEquiv F K G).symm p)).group) := by
  exact ⟨Iso.refl _⟩

/-- The full adelic fixed group is smooth with affine relative identity component. -/
theorem affineNeutral_fixed (hG : IsConnectedReductive G) (hx : P.IsTransporter D δ x) :
    AffineNeutral (fixed θ (U := adelicSpec F) δ).group := by
  let p := (geomIso D.groupIso).symm (q * D.origin⁻¹)
  have hp : D.phi p = q := by
    change geomIso D.groupIso p * D.origin = q
    rw [show geomIso D.groupIso p = _ from MulEquiv.apply_symm_apply _ _, inv_mul_cancel_right]
  obtain ⟨V, v, y, hf, hs, hl, hy⟩ := local_twist hx p hp
  let a := AdelicPair.scalarExtension F
  have ha : Flat a.left ∧ Surjective a.left := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F).toRingHom)).mpr
    (geomAdeles_faithfullyFlat F)
  have hqc : QuasiCompact a.left := inferInstanceAs (QuasiCompact (Spec.map
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : 𝔸[F] →ₐ[F] GeomAdeles F).toRingHom)))
  apply AffineNeutral.descend (@Surjective ⊓ @Flat ⊓ @QuasiCompact) a.left ⟨⟨ha.2, ha.1⟩, hqc⟩
  apply AffineNeutral.descend (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    v.left ⟨⟨hs, hf⟩, hl⟩
  let t : geomAdelicSpec F ⟶ Over.mk (baseMap F (AlgebraicClosure F)) :=
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : AlgebraicClosure F →ₐ[F] GeomAdeles F)).op
  obtain ⟨e₁⟩ := fixed_baseChange θ (v ≫ a) δ
  obtain ⟨e₂⟩ := fixed_conj θ (v ≫ diagonal G p) (v ≫ extend G δ) y hy
  obtain ⟨e₃⟩ := fixed_baseChange θ (v ≫ t) p
  obtain ⟨e₄⟩ := fixed_field (θ := θ) hG (K := AlgebraicClosure F) p
  rw [Category.assoc v a] at e₁
  rw [Category.assoc v t] at e₃
  exact affineNeutral_field_form (v ≫ t).left
    ((baseChangeCompIso a.left v.left _).symm ≪≫ e₁ ≪≫ e₂ ≪≫ e₃.symm ≪≫
      (GroupScheme.baseChange (v ≫ t).left).mapIso e₄) (fullSmooth _ _ _) (fullAffine _ _ _)

end Langlands.Stabilization.TwistedElliptic.SpecialEndpoint
