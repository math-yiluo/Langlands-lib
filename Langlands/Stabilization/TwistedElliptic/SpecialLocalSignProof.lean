import Langlands.Stabilization.TwistedElliptic.SpecialEndpointPair
import Langlands.Stabilization.TwistedElliptic.OrbitalSignReduction
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof

/-! # Existence and uniqueness of the local signs of special endpoints -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisPointComparison OrbitalSign

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace SpecialEndpoint

open CosetChart

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {δ : AdelicGroupPoints F G} {x : WidePoints P.H}

private theorem remove_center {A : Type*} [Group A] (z y d e t : A)
    (h : z * y * d = e * (z * t)) (hz : Commute z e) : y * d = e * t := by
  rw [mul_assoc, ← mul_assoc e, ← hz.eq, mul_assoc z e] at h
  exact mul_left_cancel h

private theorem chart_equation {U : Over (Spec (CommRingCat.of F))}
    (v : U ⟶ geomAdelicSpec F) (p : Geom G) (hp : D.phi p = q) (y : U ⟶ G.X)
    (h : chart D v y * (v ≫ D.phiAdelic δ) =
      (v ≫ diagonal L.group q) * (chart D v y ≫ L.twist.hom.hom.hom)) :
    y * (v ≫ extend G δ) = (v ≫ diagonal G p) * (y ≫ θ.hom.hom.hom) := by
  apply chart_injective D v
  rw [chart_mul, chart_mul, chart_twist, chart_wide, chart_wide, D.psiAdelic_diagonal]
  change geomIso D.groupIso p * D.origin = q at hp
  rw [← hp, map_mul, D.phiAdelic_eq, MonObj.comp_mul, MonObj.comp_mul] at h
  calc
    _ = chart D v y * ((v ≫ D.psiAdelic (extend G δ)) * (v ≫ diagonal L.group D.origin)) *
        (v ≫ diagonal L.group D.origin)⁻¹ := by group
    _ = _ := by rw [h]; group

/-- A single transporter exhibits the twisted conjugacy between the endpoint
and the inverse chart point at every geometric point over the geometric adeles. -/
theorem geometric (hx : P.IsTransporter D δ x) (p : Geom G) (hp : D.phi p = q)
    {E : Type u} [Field E] [Algebra F E] [IsAlgClosed E] (β : GeomAdeles F →ₐ[F] E) :
    ∃ y : Lie.AffinePoints G E, y * Lie.affineMap G β (extend G δ) =
      Lie.affineMap G β (diagonal G p) * (y ≫ θ.hom.hom.hom) := by
  let b := baseMap F E
  let v : Over.mk b ⟶ geomAdelicSpec F :=
    (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom β).op
  obtain ⟨V, u, z, f, -, hs, hf, he⟩ := P.local_factors x
  obtain ⟨w, hw⟩ := exists_lift_of_surjective (K := E) u.left v.left
  let a : Over.mk b ⟶ V := Over.homMk w (by rw [← Over.w u, reassoc_of% hw, Over.w])
  have ha : a ≫ u = v := Over.OverMorphism.ext hw
  obtain ⟨y, hy⟩ := chart_surjective D v (a ≫ f)
  have hv := congrArg (fun t => a ≫ t) he
  dsimp only at hv
  rw [← Category.assoc, ha, MonObj.comp_mul, ← Category.assoc a z, ← Category.assoc a f,
    ← hy] at hv
  refine ⟨y, chart_equation v p hp y ?_⟩
  have ht := congrArg (fun t => v ≫ t) (mul_inv_eq_iff_eq_mul.mp hx.1)
  change v ≫ (x * (D.phiAdelic δ ≫ P.j.hom.hom)) =
    v ≫ ((diagonal L.group q ≫ P.j.hom.hom) * (x ≫ P.twist.hom.hom.hom)) at ht
  rw [MonObj.comp_mul, MonObj.comp_mul, ← Category.assoc v x, hv, MonObj.mul_comp,
    Category.assoc (a ≫ z), ← Grp.comp_hom_hom, P.onCenter,
    Category.assoc (chart D v y), ← Grp.comp_hom_hom, P.onGroup, Grp.comp_hom_hom] at ht
  have hz : (a ≫ z) ≫ P.z.hom.hom ∈ (center P.H).carrier (Over.mk b) :=
    P.central _ ⟨a ≫ z, rfl⟩
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  apply (cancel_mono P.j.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc v, Category.assoc v,
    Category.assoc (chart D v y)]
  exact remove_center _ _ _ _ _ ht (commute_of_mem_center hz _)

/-- Quasi-semisimplicity at any field-valued projection of the adelic endpoint. -/
theorem projected_quasiSemisimple (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hx : P.IsTransporter D δ x) {K : Type u} [Field K] [Algebra F K] (φ : 𝔸[F] →ₐ[F] K) :
    IsQuasiSemisimple ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G φ δ)) := by
  let p := (geomIso D.groupIso).symm (q * D.origin⁻¹)
  have hp : D.phi p = q := by
    change geomIso D.groupIso p * D.origin = q
    rw [show geomIso D.groupIso p = _ from MulEquiv.apply_symm_apply _ _, inv_mul_cancel_right]
  let i := IsScalarTower.toAlgHom F K (AlgebraicClosure K)
  let β : GeomAdeles F →ₐ[F] AlgebraicClosure K := Algebra.TensorProduct.lift
    (algebraicClosureEmbedding F K) (i.comp φ) (fun _ _ => Commute.all _ _)
  obtain ⟨y, hy⟩ := geometric hx p hp β
  apply quasiSemisimple_of_translate hG p (chart_pair hq p hp) _ y
  rw [MulEquiv.apply_symm_apply]
  rw [Adelic.extend, Adelic.diagonal, ← Lie.affineMap_comp, ← Lie.affineMap_comp,
    show β.comp Algebra.TensorProduct.includeRight = i.comp φ from
      Algebra.TensorProduct.lift_comp_includeRight' _ _ _, Lie.affineMap_comp,
    show β.comp Algebra.TensorProduct.includeLeft = algebraicClosureEmbedding F K from
      Algebra.TensorProduct.lift_comp_includeLeft _ _ _] at hy
  exact hy

end SpecialEndpoint

/-- Each special endpoint has exactly one local sign at each finite or real place. -/
theorem specialLocalSign : SpecialLocalSignStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq _ _ hD a
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  have ht := (((hD.2.2 a).2 x hx).1 (P.endpoint D a)).mpr rfl
  constructor
  · intro v
    let : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    have hp := SpecialEndpoint.projected_quasiSemisimple (K := FiniteCompletion F v) hG hq ht
      (adeleProjection F (.inr v))
    obtain ⟨e, he⟩ := exists_hasFiniteSign neutralReductive
      (hG.baseChange_fieldPoint (baseMap F (FiniteCompletion F v))) hp
    refine ⟨e, he, fun _ h => ?_⟩
    exact HasFiniteSign.eq_of_iso quasiSplitInnerFormModelUnique h he (fun _ _ => ⟨Iso.refl _⟩)
  · intro w
    let : CharZero w.val.Completion :=
      charZero_of_injective_algebraMap (algebraMap F w.val.Completion).injective
    have hp := SpecialEndpoint.projected_quasiSemisimple (K := w.val.Completion) hG hq ht
      (adeleProjection F (.inl w.val))
    obtain ⟨e, he⟩ := exists_hasRealSign neutralReductive
      (hG.baseChange_fieldPoint (baseMap F w.val.Completion)) hp
      (InfinitePlace.Completion.ringEquivRealOfIsReal w.property)
    refine ⟨e, he, fun _ h => ?_⟩
    exact HasRealSign.eq_of_iso quasiSplitInnerFormModelUnique h he (fun _ _ => ⟨Iso.refl _⟩)

end Langlands.Stabilization.TwistedElliptic
