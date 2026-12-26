import Langlands.Stabilization.TwistedElliptic.EnlargementInner
import Langlands.Stabilization.TwistedElliptic.InnerFormCochain
import Langlands.Endoscopy.LocalDuality.BorelSerreTwist
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # The inner model of a connected enlargement

Proof of `EnlargementInnerStatement`: the enlarged group is twisted by the
image of the cochain of the twisted inner form.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace Enlargement

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

omit [NumberField F] in
/-- A geometric point of the centre commutes with every geometric point. -/
theorem commute_of_isCentralPoint {H : GroupScheme (Spec (CommRingCat.of F))} {z : Geom H}
    (hz : IsCentralPoint z) (g : Geom H) : Commute z g :=
  commute_of_mem_center hz g

/-- The image under `j` of a central geometric point of the quasi-split group
commutes with every geometric point of the enlarged group. -/
theorem commute_onPoints_j (P : Enlargement M R) {d : Geom L.group} (hd : IsCentralPoint d)
    (g : Geom P.H) : Commute (GaloisH1.onPoints P.j d) g := by
  have hH := P.reductive
  have hL := L.quasiSplit.isConnectedReductive
  have := hH.isAffineHom
  have := hL.isAffineHom
  have : Surjective (subgroupMultiplication P.z P.j).left := P.surjective
  have : LocallyOfFinitePresentation (subgroupMultiplication P.z P.j).left := P.presentation
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine L.group.X.left := isAffine_of_isAffineHom L.group.X.hom
  have : IsAffineHom P.Z.toGrp.X.hom := P.torus.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine P.Z.toGrp.X.left := isAffine_of_isAffineHom P.Z.toGrp.X.hom
  have : CompactSpace (P.Z.toGrp.X ⊗ L.group.X).left :=
    inferInstanceAs (CompactSpace (pullback P.Z.toGrp.X.hom L.group.X.hom : Scheme.{u}))
  obtain ⟨x, hx⟩ := exists_affinePoint_lift (K := AlgebraicClosure F)
    (subgroupMultiplication P.z P.j) g
  rw [← hx, ← CartesianMonoidalCategory.lift_comp_fst_snd x, comp_subgroupMultiplication]
  refine Commute.mul_right ?_ ?_
  · have hc : (x ≫ CartesianMonoidalCategory.fst _ _) ≫ P.z.hom.hom ∈ (center P.H).carrier _ := by
      apply P.central
      rw [SubgroupFunctor.mem_range]
      exact ⟨_, rfl⟩
    exact (commute_of_mem_center hc _).symm
  · have h := (commute_of_isCentralPoint hd (x ≫ CartesianMonoidalCategory.snd _ _)).map (GaloisH1.onPoints P.j)
    exact h

/-- In a group, if `a * c⁻¹` commutes with `c` then `c⁻¹ * a = a * c⁻¹`. -/
theorem inv_mul_eq_of_commute {Γ : Type*} [Group Γ] {a c : Γ} (h : Commute (a * c⁻¹) c) :
    c⁻¹ * a = a * c⁻¹ :=
  calc c⁻¹ * a = c⁻¹ * (a * c⁻¹ * c) := by group
    _ = c⁻¹ * (c * (a * c⁻¹)) := by rw [h.eq]
    _ = a * c⁻¹ := by group

/-- Twisting `P.H` by the image of `D.u` under `P.j` gives an inner model. -/
theorem nonempty_inner (P : Enlargement M R) (D : TwistedInnerForm θ L) :
    Nonempty (P.Inner D) := by
  have hH := P.reductive
  have := hH.isAffineHom
  have := hH.smooth
  let c : Gal F → Geom P.H := fun σ => GaloisH1.onPoints P.j (D.u σ)
  have hc : IsLocallyConstant c := D.u_cont.comp _
  have hcen : ∀ σ τ : Gal F, (c (σ * τ))⁻¹ * (c σ * σ • c τ) ∈
      (center P.H).carrier (GaloisCocycle.cover F (AlgebraicClosure F)) := by
    intro σ τ
    have hw : (D.u (σ * τ))⁻¹ * (D.u σ * σ • D.u τ) = defect D.u σ τ :=
      inv_mul_eq_of_commute (commute_of_isCentralPoint (D.defect_central σ τ) (D.u (σ * τ)))
    have hz : IsCentralPoint ((c (σ * τ))⁻¹ * (c σ * σ • c τ)) := by
      apply InnerFormCochain.isCentralPoint_of_commute hH
      intro g
      have he : (c (σ * τ))⁻¹ * (c σ * σ • c τ) = GaloisH1.onPoints P.j (defect D.u σ τ) := by
        rw [← hw, map_mul, map_inv, map_mul, GaloisH1.onPoints_smul]
      rw [he]
      exact commute_onPoints_j P (D.defect_central σ τ) g
    exact hz
  obtain ⟨B, e, ha, hf, he⟩ := Endoscopy.LocalDuality.BorelSerre.twist c hc hcen
  let e₀ : P.H.LocalGroupIso B
      (AlgebraicGeometry.PointTopology.ringTest F (AlgebraicClosure F)) := e
  let e₁ : overClosure P.H ≅ overClosure B := e₀.toBaseChangeIso
  refine ⟨⟨B, ?_, e₁.symm, ?_⟩⟩
  · exact IsConnectedReductive.of_fieldExtension (K := AlgebraicClosure F)
      (IsConnectedReductive.of_iso e₁.symm
        (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) P.H hH))
  · intro σ g
    show geomIso e₁.symm (σ • g) = c σ * (σ • geomIso e₁.symm g) * (c σ)⁻¹
    obtain ⟨h, rfl⟩ := (geomIso e₁).surjective g
    have hφ : ∀ y, geomIso e₁ y = e₀.toFun (𝟙 _) y :=
      InnerFormCochain.geomIso_toBaseChangeIso e₀
    rw [InnerFormCochain.geomIso_symm_apply, InnerFormCochain.geomIso_symm_apply,
      MulEquiv.symm_apply_apply]
    apply (geomIso e₁).injective
    rw [MulEquiv.apply_symm_apply, hφ, hφ]
    exact he.point σ h

end Enlargement

/-- Every connected enlargement of a stable model has an inner model. -/
theorem enlargementInner : EnlargementInnerStatement.{u} :=
  fun D _ _ _ P => Enlargement.nonempty_inner P D

end Langlands.Stabilization.TwistedElliptic
