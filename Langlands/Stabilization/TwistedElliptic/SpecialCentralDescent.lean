import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescentProof
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.IntegralModel.InnerSemilinearCoherence
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.CentralIsogeny.FpqcReflectionHelpers
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.Stabilization.TwistedElliptic.InnerComparisonSubgroup
import Langlands.Stabilization.TwistedElliptic.EllipticTransport
/-! # Transporting split components by inner comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer GaloisH1 GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {F : Type u} [Field F] [NumberField F]
  {G I J : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group}

private theorem comp_eq_on_sections {k : Type u} [Field k] [IsAlgClosed k]
    {X Y Z : GroupScheme (Spec (CommRingCat.of k))} [IsReduced X.X.left]
    [LocallyOfFiniteType X.X.hom] [IsSeparated Z.X.hom]
    (d : Y ≅ X) (l : Y ⟶ Z) (r : X ⟶ Z)
    (p : MulAut (rationalPoints X)) (v : rationalPoints X → rationalPoints Y)
    (h : ∀ x, v x ≫ d.hom.hom.hom = p x)
    (h' : ∀ x, v x ≫ l.hom.hom = p x ≫ r.hom.hom) :
    l = d.hom ≫ r := by
  apply (cancel_epi d.inv).mp
  rw [Iso.inv_hom_id_assoc]
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  obtain ⟨t, rfl⟩ := p.surjective x
  rw [Grp.comp_hom_hom, ← Category.assoc, ← h t, Category.assoc _ d.hom.hom.hom d.inv.hom.hom,
    ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id, h]
  exact h' t

private theorem basePoint_map_comp {S S' : Scheme.{u}} (b : S' ⟶ S)
    {P Q : GroupScheme S} {R : GroupScheme S'} (f : P ⟶ Q) (g : (baseChange b).obj Q ⟶ R)
    (x : Over.mk (𝟙 S) ⟶ P.X) :
    baseChangeBasePoint b Q (x ≫ f.hom.hom) ≫ g.hom.hom =
      baseChangeBasePoint b P x ≫ ((baseChange b).map f ≫ g).hom.hom := by
  simpa only [GaloisPointComparison.baseChangeSectionHom_eq_baseChangeBasePoint] using
    baseChangeSectionHom_comp_map b f g x

private theorem galois_compatible_points {k E : Type u} [Field k] [Field E]
    [Algebra k E] [IsAlgClosed E]
    {A B : GroupScheme (Spec (CommRingCat.of k))}
    [IsSeparated (baseChanged k E B).X.hom]
    [IsReduced (baseChanged k E A).X.left] [LocallyOfFiniteType (baseChanged k E A).X.hom]
    (f : baseChanged k E A ⟶ baseChanged k E B) (σ : E ≃ₐ[k] E)
    (hf : ∀ (t : rationalPoints (baseChanged k E A)),
      rationalConjugate k E B σ (rationalPoints.map f t) =
        rationalPoints.map f (rationalConjugate k E A σ t)) :
    (baseChange (galoisBaseMap k E σ)).map f ≫ (galoisDescentIso k E B σ).hom =
      (galoisDescentIso k E A σ).hom ≫ f := by
  let d := galoisDescentIso k E B σ
  let v (x : rationalPoints (baseChanged k E A)) :=
    baseChangeBasePoint (galoisBaseMap k E σ) (baseChanged k E A) x
  have h (x : rationalPoints (baseChanged k E A)) :
      v x ≫ ((baseChange (galoisBaseMap k E σ)).map f ≫ d.hom).hom.hom =
        rationalConjugate k E A σ x ≫ f.hom.hom := by
    have hconj := IntegralModel.galoisDescentIso_baseChangeBasePoint k E B σ
      (rationalPoints.map f x)
    exact (basePoint_map_comp (galoisBaseMap k E σ) f d.hom x).symm.trans
      (hconj.trans (hf x))
  exact comp_eq_on_sections (galoisDescentIso k E A σ) _ f (rationalConjugate k E A σ) v
    (IntegralModel.galoisDescentIso_baseChangeBasePoint k E A σ) h

local notation "K" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- A homomorphism defined over the algebraic closure descends if its
geometric point map commutes with the Galois action. -/
theorem descends_of_geom_equivariant [Smooth I.X.hom] [IsAffineHom I.X.hom]
    [IsAffineHom J.X.hom] (f : overClosure I ⟶ overClosure J)
    (hf : ∀ (σ : Gal F) (x : Geom I),
      TorusResolution.atGeom f (σ • x) = σ • TorusResolution.atGeom f x) :
    ∃ f₀ : I ⟶ J, (bc).map f₀ = f := by
  have : IsReduced (overClosure I).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (overClosure I).X.hom
  refine Descent.GaloisHom.exists_hom (k := F) (L := K) f (fun σ => ?_)
  have he : ∀ t : rationalPoints (overClosure I),
      rationalConjugate F K J σ (rationalPoints.map f t) =
      rationalPoints.map f (rationalConjugate F K I σ t) := by
    intro t
    apply (geomEquiv J).injective
    have hI : geomEquiv I (rationalConjugate F K I σ t) = σ • geomEquiv I t :=
      baseChangeCoeffEquiv_rationalConjugate F K I σ t
    have hJ : geomEquiv J (rationalConjugate F K J σ (rationalPoints.map f t)) =
        σ • geomEquiv J (rationalPoints.map f t) :=
      baseChangeCoeffEquiv_rationalConjugate F K J σ _
    rw [hJ]
    have h' := hf σ (geomEquiv I t)
    rw [← hI] at h'
    simp only [TorusResolution.atGeom, MulEquiv.symm_apply_apply] at h'
    exact h'.symm
  simpa only [galoisDescentIso_def] using galois_compatible_points (k := F) (E := K) f σ he

namespace InnerComparison

omit [NumberField F] in
theorem atGeom_comp_iso (a : G ⟶ I) (e : overClosure I ≅ overClosure J)
    (x : Geom G) :
    TorusResolution.atGeom ((bc).map a ≫ e.hom) x = geomIso e (onPoints a x) := by
  obtain ⟨t, rfl⟩ := (geomEquiv G).surjective x
  have ht : geomEquiv I (rationalPoints.map ((bc).map a) t) = onPoints a (geomEquiv G t) :=
    baseChangeCoeffEquiv_map F K a t
  rw [← ht]
  simp only [TorusResolution.atGeom, geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  apply congrArg (geomEquiv J)
  change rationalPoints.map _ t = rationalPoints.map e.hom (rationalPoints.map _ t)
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

variable {A : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A geometric isomorphism with inner Galois discrepancy carries a central
split torus to a central split torus defined over the ground field. -/
theorem centralSplitTorus [IsAffineHom J.X.hom] (e : overClosure I ≅ overClosure J)
    (h : ∀ σ : Gal F, ∃ c : Geom J, ∀ x : Geom I,
      geomIso e (σ • x) = c * (σ • geomIso e x) * c⁻¹)
    {a : A.toGrp ⟶ I} (ha : IsCentralSplitTorus a) :
    ∃ b : A.toGrp ⟶ J, IsCentralSplitTorus b ∧ (bc).map b = (bc).map a ≫ e.hom := by
  have : Smooth A.toGrp.X.hom := ha.1.1.smooth
  have : IsAffineHom A.toGrp.X.hom := ha.1.1.isAffineHom
  have heq : ∀ (σ : Gal F) (x : Geom A.toGrp),
      TorusResolution.atGeom ((bc).map a ≫ e.hom) (σ • x) =
        σ • TorusResolution.atGeom ((bc).map a ≫ e.hom) x := by
    intro σ x
    obtain ⟨c, hc⟩ := h σ
    rw [atGeom_comp_iso, atGeom_comp_iso, onPoints_smul]
    have hz := (EllipticTransport.central_commute ha.2 (σ • x)
      ((geomIso e).symm c)).map (geomIso e)
    rw [MulEquiv.apply_symm_apply, onPoints_smul] at hz
    apply mul_left_cancel (a := c)
    rw [← hz.eq, hc, inv_mul_cancel_right]
  obtain ⟨b, hb⟩ := descends_of_geom_equivariant _ heq
  have : Surjective (toAlgebraicClosure F) := (fieldExtension_fpqc F K).1
  have : Flat (toAlgebraicClosure F) := (fieldExtension_fpqc F K).2.1
  refine ⟨b, ⟨⟨ha.1.1, ?_⟩, ?_⟩, hb⟩
  · have : IsAffine A.toGrp.X.left := isAffine_of_isAffineHom A.toGrp.X.hom
    have : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
    apply IsClosedSubgroup.of_baseChange_of_isAffine (toAlgebraicClosure F)
    rw [hb]
    exact (ha.1.2.baseChange _).comp_iso e
  · apply IsCentral.of_baseChange (toAlgebraicClosure F)
    rw [hb]
    exact (ha.2.baseChange _).comp_iso e

/-- Transport preserves maximality among central split tori, since any
factorization can be transported back along the inverse comparison. -/
theorem splitComponent [IsAffineHom I.X.hom] [IsAffineHom J.X.hom]
    (e : overClosure I ≅ overClosure J)
    (h : ∀ σ : Gal F, ∃ c : Geom J, ∀ x : Geom I,
      geomIso e (σ • x) = c * (σ • geomIso e x) * c⁻¹)
    {a : A.toGrp ⟶ I} (ha : IsSplitComponent a) :
    ∃ b : A.toGrp ⟶ J, IsSplitComponent b ∧ (bc).map b = (bc).map a ≫ e.hom := by
  obtain ⟨b, hb, he⟩ := centralSplitTorus e h ha.1
  refine ⟨b, ⟨hb, fun A' b' hb' f hf => ?_⟩, he⟩
  obtain ⟨a', ha', he'⟩ := centralSplitTorus e.symm (reverse_discrepancy e h) hb'
  apply ha.2 A' a' ha' f
  have : Surjective (toAlgebraicClosure F) := (fieldExtension_fpqc F K).1
  have : Flat (toAlgebraicClosure F) := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact (toAlgebraicClosure F) := (fieldExtension_fpqc F K).2.2
  apply Grp.hom_ext
  apply (Over.pullback (toAlgebraicClosure F)).map_injective
  change ((bc).map (f ≫ a')).hom.hom = ((bc).map a).hom.hom
  rw [Functor.map_comp, he', ← Category.assoc, ← Functor.map_comp, hf, he,
    Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]

end InnerComparison

end Langlands.Stabilization.TwistedElliptic
