import Langlands.Stabilization.TwistedElliptic.PeriodicityMeasure
import Langlands.Stabilization.TwistedElliptic.InnerOutsideDescent
import Langlands.Stabilization.TwistedElliptic.InnerMatchedProof
import Langlands.Stabilization.TwistedElliptic.EnlargementInnerProof
import Langlands.Stabilization.TwistedElliptic.EnlargementConjugation
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Rational.UnipotentRadicalProperties
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup

/-! # The original group and twist inside an enlarged inner form -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisPointComparison InnerFormTransport InnerAbCore
open Endoscopy.Weighted

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {G H J : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

namespace Periodicity

/-- Descend a morphism given by its equivariance on geometric points. -/
theorem descend (hG : IsConnectedReductive G) [IsAffineHom H.X.hom]
    (f : overClosure G ⟶ overClosure H)
    (he : ∀ (σ : Gal F) (x : Geom G),
      diagramExtensionPoints f (σ • x) = σ • diagramExtensionPoints f x) :
    ∃ j : G ⟶ H, (bc).map j = f := by
  have := hG.smooth
  have := hG.isAffineHom
  exact DiagramQuotientDescentProof.exists_hom_of_equivariant
    (F := F) (K := AlgebraicClosure F) (G := G) (H := H) f he

omit [NumberField F] in
theorem geom_comp (f : overClosure G ⟶ overClosure H) (g : overClosure H ⟶ overClosure J)
    (x : Geom G) : diagramExtensionPoints (f ≫ g) x =
      diagramExtensionPoints g (diagramExtensionPoints f x) := by
  change geomEquiv J (((geomEquiv G).symm x) ≫ (f.hom.hom ≫ g.hom.hom)) =
    geomEquiv J (((geomEquiv H).symm (geomEquiv H (((geomEquiv G).symm x) ≫ f.hom.hom))) ≫ g.hom.hom)
  rw [MulEquiv.symm_apply_apply, Category.assoc]

omit [NumberField F] in
theorem geom_map (j : G ⟶ H) (x : Geom G) :
    diagramExtensionPoints ((bc).map j) x = GaloisH1.onPoints j x := by
  change baseChangeCoeffEquiv F (AlgebraicClosure F) H (rationalPoints.map
    ((bc).map j) ((geomEquiv G).symm x)) = _
  rw [baseChangeCoeffEquiv_map]
  change GaloisH1.onPoints j (geomEquiv G ((geomEquiv G).symm x)) = _
  rw [MulEquiv.apply_symm_apply]

omit [NumberField F] in
theorem geom_iso (e : overClosure G ≅ overClosure H) (x : Geom G) :
    diagramExtensionPoints e.hom x = geomIso e x := rfl

omit [NumberField F] in
theorem geom_smul (j : G ⟶ H) (σ : Gal F) (x : Geom G) :
    GaloisH1.onPoints j (σ • x) = σ • GaloisH1.onPoints j x := by
  change (_ ≫ x) ≫ j.hom.hom = _ ≫ x ≫ j.hom.hom
  rw [Category.assoc]

theorem wide_comp (f : overClosure G ⟶ overClosure H) (g : overClosure H ⟶ overClosure J)
    (x : WidePoints G) : wideTransport (f ≫ g) x = wideTransport g (wideTransport f x) := by
  rw [wideTransport_apply, wideTransport_apply, wideTransport_apply, Grp.comp_hom_hom,
    MulEquiv.symm_apply_apply, Category.assoc]

theorem wide_map (j : G ⟶ H) (x : WidePoints G) :
    wideTransport ((bc).map j) x = wideMap j x := by
  rw [wideTransport_apply]
  erw [Lie.affineBaseChangeEquiv_target]
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem wide_id (x : WidePoints G) : wideTransport (𝟙 (overClosure G)) x = x := by
  rw [wideTransport_apply, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

theorem wide_injective (e : overClosure G ≅ overClosure H) :
    Function.Injective (wideTransport e.hom) := by
  intro x y h
  have h' := congrArg (wideTransport e.inv) h
  rwa [← wide_comp, ← wide_comp, Iso.hom_inv_id, wide_id, wide_id] at h'

/-- A normal subgroup pulled back through an isomorphism remains normal. -/
theorem normal_transport {S : Scheme.{u}} {A B C : GroupScheme S}
    (i : A ⟶ C) (e : C ≅ B) (hn : (SubgroupFunctor.range (i ≫ e.hom)).IsNormal)
    : (SubgroupFunctor.range i).IsNormal := by
  intro U x y _ hy
  obtain ⟨a, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  have h := hn U (x ≫ e.hom.hom.hom) (a ≫ (i ≫ e.hom).hom.hom) (by trivial) ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := SubgroupFunctor.mem_range.mp h
  refine SubgroupFunctor.mem_range.mpr ⟨b, ?_⟩
  apply (cancel_mono e.hom.hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc]
  exact hb

end Periodicity

open Periodicity

namespace Enlargement

/-- In the central enlargement the image of the original group is normal. -/
theorem normal_image (P : Enlargement M R) : (SubgroupFunctor.range P.j).IsNormal := by
  intro U x y _ hy
  obtain ⟨g, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  have h := ((SubgroupFunctor.range P.j).carrier U).div_mem
    (P.twistedConjugate_mem_range x⁻¹ g) (P.twistedConjugate_mem_range x⁻¹ 1)
  rwa [div_eq_mul_inv, inv_inv x, MonObj.one_comp, mul_one, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel_right] at h

namespace Inner

variable (Y : P.Inner D)

/-- Maps in the enlarged inner form which recover the original group and the
transported twist after base change. -/
structure Model (Y : P.Inner D) where
  j : G ⟶ Y.B
  closed : IsClosedSubgroup j
  normal : (SubgroupFunctor.range j).IsNormal
  twist : Y.B ≅ Y.B
  onGroup : j ≫ twist.hom = θ.hom ≫ j
  embed : (bc).map j ≫ Y.e.hom = D.groupIso.hom ≫ (bc).map P.j
  twisted : (bc).map twist.hom ≫ Y.e.hom = Y.e.hom ≫ (bc).map P.twist.hom ≫
    ((overClosure P.H).innerIso ((geomEquiv P.H).symm (GaloisH1.onPoints P.j D.origin))).hom

/-- The two inner actions use the same twisting cochain. -/
theorem exists_embedding (hG : IsConnectedReductive G) :
    ∃ j : G ⟶ Y.B, IsClosedSubgroup j ∧ (SubgroupFunctor.range j).IsNormal ∧
      (bc).map j ≫ Y.e.hom = D.groupIso.hom ≫ (bc).map P.j := by
  let f := D.groupIso.hom ≫ (bc).map P.j ≫ Y.e.inv
  have hf (x : Geom G) : geomIso Y.e (diagramExtensionPoints f x) =
      GaloisH1.onPoints P.j (geomIso D.groupIso x) := by
    change diagramExtensionPoints Y.e.hom (diagramExtensionPoints f x) = _
    rw [← geom_comp, show f ≫ Y.e.hom = D.groupIso.hom ≫ (bc).map P.j by simp [f],
      geom_comp, geom_map, geom_iso]
  have he (σ : Gal F) (x : Geom G) :
      diagramExtensionPoints f (σ • x) = σ • diagramExtensionPoints f x := by
    apply (geomIso Y.e).injective
    rw [hf, Y.descent, hf, D.group_descent, map_mul, map_mul, map_inv, geom_smul]
  have := hG.isAffineHom
  have := Y.reductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  obtain ⟨j, hj⟩ := descend hG f he
  have heq : (bc).map j ≫ Y.e.hom = D.groupIso.hom ≫ (bc).map P.j := by simp [hj, f]
  obtain ⟨hs, hf', hq⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have hcl : IsClosedSubgroup j := by
    apply IsClosedSubgroup.of_baseChange_of_isAffine (toAlgebraicClosure F)
    rw [hj]
    have h₁ : IsClosedSubgroup D.groupIso.hom := by
      change IsClosedImmersion D.groupIso.hom.hom.hom.left
      have := isIso_left_of_iso D.groupIso
      infer_instance
    have h₂ : IsClosedSubgroup Y.e.inv := by
      change IsClosedImmersion Y.e.symm.hom.hom.hom.left
      have := isIso_left_of_iso Y.e.symm
      infer_instance
    exact h₁.comp ((P.closedJ.baseChange _).comp h₂)
  refine ⟨j, hcl, ?_, heq⟩
  have : Mono j.hom.hom := hcl.mono_overHom
  apply SubgroupFunctor.isNormal_range_of_baseChange (toAlgebraicClosure F) j
  rw [← SubgroupFunctor.range_baseChangeHom]
  apply normal_transport _ Y.e
  rw [heq, SubgroupFunctor.range_iso_comp, SubgroupFunctor.range_baseChangeHom]
  exact P.normal_image.baseChange _

private theorem onPoints_twist (P : Enlargement M R) (x : Geom L.group) :
    GaloisH1.onPoints P.j (geomAut L.twist x) = geomAut P.twist (GaloisH1.onPoints P.j x) := by
  rw [geomAut_apply, geomAut_apply]
  change (x ≫ L.twist.hom.hom.hom) ≫ P.j.hom.hom = (x ≫ P.j.hom.hom) ≫ P.twist.hom.hom.hom
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, P.onGroup]

private theorem twist_equivariant (σ : Gal F) (x : Geom Y.B) :
    let u := GaloisH1.onPoints P.j (D.u σ)
    let r := GaloisH1.onPoints P.j D.origin
    r * geomAut P.twist (geomIso Y.e (σ • x)) * r⁻¹ =
      u * (σ • (r * geomAut P.twist (geomIso Y.e x) * r⁻¹)) * u⁻¹ := by
  intro u r
  let z := GaloisH1.onPoints P.j (D.z σ)
  have hr : σ • r = u⁻¹ * z * r * geomAut P.twist u := by
    unfold u z r
    rw [← geom_smul, D.action_origin, map_mul, map_mul, map_mul, map_inv, onPoints_twist]
  have hc : ∀ y, Commute z y := P.commute_onPoints_j (D.z_central σ)
  let a := r * geomAut P.twist (geomIso Y.e (σ • x)) * r⁻¹
  calc a = z * a * z⁻¹ := by rw [(hc a).eq, mul_inv_cancel_right]
    _ = _ := by
      unfold a
      rw [Y.descent, smul_mul', smul_mul', smul_inv', hr, smul_geomAut]
      change z * (r * geomAut P.twist (u * (σ • geomIso Y.e x) * u⁻¹) * r⁻¹) * z⁻¹ = _
      rw [map_mul, map_mul, map_inv]
      group

/-- Descent of the transported twist. The central cochain in the twisted-space
descent cancels in the conjugation. -/
theorem exists_twist :
    ∃ φ : Y.B ≅ Y.B, (bc).map φ.hom ≫ Y.e.hom = Y.e.hom ≫ (bc).map P.twist.hom ≫
      ((overClosure P.H).innerIso ((geomEquiv P.H).symm (GaloisH1.onPoints P.j D.origin))).hom := by
  let r := GaloisH1.onPoints P.j D.origin
  let α := (overClosure P.H).innerIso ((geomEquiv P.H).symm r)
  let f := Y.e.hom ≫ (bc).map P.twist.hom ≫ α.hom ≫ Y.e.inv
  have hf (x : Geom Y.B) : geomIso Y.e (diagramExtensionPoints f x) =
      r * geomAut P.twist (geomIso Y.e x) * r⁻¹ := by
    change diagramExtensionPoints Y.e.hom (diagramExtensionPoints f x) = _
    rw [← geom_comp, show f ≫ Y.e.hom = Y.e.hom ≫ (bc).map P.twist.hom ≫ α.hom by simp [f],
      geom_comp, geom_comp, geom_iso Y.e, geom_iso α]
    exact geomIso_innerIso r _
  have he (σ : Gal F) (x : Geom Y.B) :
      diagramExtensionPoints f (σ • x) = σ • diagramExtensionPoints f x := by
    apply (geomIso Y.e).injective
    conv_rhs => rw [Y.descent, hf]
    rw [hf]
    exact Y.twist_equivariant σ x
  have := Y.reductive.isAffineHom
  obtain ⟨φ, hφ⟩ := descend Y.reductive f he
  have : IsIso ((bc).map φ) := by rw [hφ]; unfold f; infer_instance
  obtain ⟨hs, hf', hq⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have : IsIso φ := isIso_of_baseChange (toAlgebraicClosure F) φ
  refine ⟨asIso φ, ?_⟩
  change (bc).map φ ≫ Y.e.hom = Y.e.hom ≫ (bc).map P.twist.hom ≫ α.hom
  simp [hφ, f]

/-- The descended embedding intertwines the two ground-field twists. -/
theorem exists_model (hG : IsConnectedReductive G) : Nonempty Y.Model := by
  obtain ⟨j, hc, hn, hj⟩ := Y.exists_embedding hG
  obtain ⟨φ, hφ⟩ := Y.exists_twist
  refine ⟨j, hc, hn, φ, ?_, hj, hφ⟩
  let := GaloisCocharacterDescent.faithful_algebraPullback F (AlgebraicClosure F)
  apply (GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).map_injective
  apply (cancel_mono Y.e.hom).mp
  change (bc).map (j ≫ φ.hom) ≫ _ = (bc).map (θ.hom ≫ j) ≫ _
  have hD := congrArg (fun e => e.hom) D.compatible
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hD
  have hr : ((geomEquiv L.group).symm D.origin) ≫ ((bc).map P.j).hom.hom =
      (geomEquiv P.H).symm (GaloisH1.onPoints P.j D.origin) := by
    apply (geomEquiv P.H).injective
    rw [MulEquiv.apply_symm_apply]
    exact geom_map P.j D.origin
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hφ, hj,
    ← Category.assoc, hj, Category.assoc, ← Category.assoc ((bc).map P.j),
    ← Functor.map_comp, P.onGroup, Functor.map_comp, ← Category.assoc ((bc).map θ.hom),
    hD]
  simp only [Category.assoc, innerIso_hom_comp, hr]

namespace Model

variable {Y} (N : Y.Model)

theorem wide_embed (x : WidePoints G) :
    Y.wide (wideMap N.j x) = wideMap P.j (D.psiAdelic x) := by
  rw [wide_eq_wideTransport, ← wide_map N.j, ← wide_comp, N.embed, wide_comp, wide_map]
  rfl

theorem wide_twist (x : WidePoints Y.B) :
    Y.wide (wideMap N.twist.hom x) =
      P.constantPoint D.origin * wideMap P.twist.hom (Y.wide x) * (P.constantPoint D.origin)⁻¹ := by
  rw [wide_eq_wideTransport, ← wide_map N.twist.hom, ← wide_comp, N.twisted,
    wide_comp, wideTransport_comp_innerIso, wide_map, wideConst_eq_diagonal]
  change diagonal P.H (geomEquiv P.H ((geomEquiv P.H).symm _)) * _ *
    (diagonal P.H (geomEquiv P.H ((geomEquiv P.H).symm _)))⁻¹ = _
  have hj : diagonal P.H (GaloisH1.onPoints P.j D.origin) = P.constantPoint D.origin :=
    (Category.assoc _ D.origin P.j.hom.hom).symm
  rw [MulEquiv.apply_symm_apply, hj]

open GeometricTransport AdelicGroupPoints

/-- Rewrite the transporter equation using only the descended embedding on the
endpoint and the constant origin of the chart. -/
theorem transporter {x : WidePoints P.H} {δ : AdelicGroupPoints F G}
    (h : P.IsTransporter D δ x) :
    x * (Y.wide (extend Y.B (map F G Y.B N.j δ)) * P.constantPoint D.origin) *
      (wideMap P.twist.hom x)⁻¹ = wideMap P.j (diagonal L.group q) := by
  rw [extend_map, N.wide_embed]
  simpa only [TwistedInnerForm.phiAdelic_eq, map_mul, constantPoint,
    MonoidHom.comp_apply] using h.1

/-- Translation acts on the embedded endpoint by twisted conjugation. -/
theorem endpoint_translate (hD : P.Descent D) (g : AdelicGroupPoints F Y.B) (a : P.Space D) :
    map F G Y.B N.j (P.endpoint D (Y.translate hD g a)) =
      g⁻¹ * map F G Y.B N.j (P.endpoint D a) * map F Y.B Y.B N.twist.hom g := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep a.val
  let b := Y.translate hD g a
  have hb : Quotient.mk _ (Y.acts x g) = b.val := (Y.translate_val hD g hx).symm
  have ha' := N.transporter ((((hD.2.2 a).2 _ hx).1 (P.endpoint D a)).mpr rfl)
  have hb' := N.transporter ((((hD.2.2 b).2 _ hb).1 (P.endpoint D b)).mpr rfl)
  have he := hb'.trans ha'.symm
  rw [acts, map_mul (wideMap P.twist.hom), mul_inv_rev,
    ← mul_assoc _ _ (wideMap P.twist.hom x)⁻¹] at he
  have he' := mul_right_cancel he
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  apply extend_inj Y.B
  apply (show Function.Injective Y.wide from wide_injective Y.e)
  change Y.wide (extend Y.B (map F G Y.B N.j (P.endpoint D b))) = _
  rw [map_mul (extend Y.B), map_mul (extend Y.B), map_inv (extend Y.B),
    extend_map N.twist.hom, map_mul Y.wide, map_mul Y.wide, map_inv Y.wide, N.wide_twist]
  generalize Y.wide (extend Y.B (map F G Y.B N.j (P.endpoint D a))) = u at he' ⊢
  generalize Y.wide (extend Y.B (map F G Y.B N.j (P.endpoint D b))) = v at he' ⊢
  generalize Y.wide (extend Y.B g) = w at he' ⊢
  generalize wideMap P.twist.hom w = t at he' ⊢
  generalize P.constantPoint D.origin = r at he' ⊢
  calc v = w⁻¹ * x⁻¹ * (x * w * (v * r) * t⁻¹) * t * r⁻¹ := by group
    _ = _ := by rw [he']; group

end Model

end Inner

end Enlargement

end Langlands.Stabilization.TwistedElliptic
