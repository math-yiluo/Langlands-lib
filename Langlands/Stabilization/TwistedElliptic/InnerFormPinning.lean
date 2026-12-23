import Langlands.Stabilization.TwistedElliptic.InnerForm
import Langlands.Stabilization.TwistedElliptic.PinnedTwist
import Langlands.GroupScheme.Rational.ConjugateSection
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Transporting a twisted chart to a pinned automorphism over the ground field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.GaloisPointComparison

universe u

namespace PinnedTwist

/-- Compare the two evaluations of the image of `θ (σ g)` under the geometric
isomorphism. The discrepancy of `f` with its Galois conjugate is inner. -/
theorem discrepancy {A B : Type*} [Group A] [Group B] (E : A ≃* B)
    (θ σ : A ≃* A) (f τ : B ≃* B) (u r : B)
    (hθ : ∀ g, θ (σ g) = σ (θ g))
    (hu : ∀ g, E (σ g) = u * τ (E g) * u⁻¹)
    (hr : ∀ g, E (θ g) = r * f (E g) * r⁻¹) :
    ∃ n : B, ∀ y : B, τ (f y) = n * f (τ y) * n⁻¹ := by
  refine ⟨(u * τ r)⁻¹ * (r * f u), fun y => ?_⟩
  obtain ⟨g, rfl⟩ := E.surjective y
  have h := congrArg E (hθ g)
  rw [hr, hu, hu, hr, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at h
  calc
    τ (f (E g)) = (u * τ r)⁻¹ * (u * (τ r * τ (f (E g)) * (τ r)⁻¹) * u⁻¹) *
        (u * τ r) := by group
    _ = _ := by rw [← h]; group

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

private theorem cancel_on_points {K : Type u} [Field K]
    {A B : GroupScheme (Spec (CommRingCat.of K))}
    (i : A ≅ B) (f : A ⟶ A) (x : rationalPoints A) :
    rationalPoints.map (i.inv ≫ f ≫ i.hom) (rationalPoints.map i.hom x) =
      rationalPoints.map (f ≫ i.hom) x := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
    ← Grp.comp_hom_hom, Iso.hom_inv_id_assoc]

/-- A map on points expressed by a change of base and an identification `i`
intertwines an endomorphism with the conjugate of its base change. -/
private theorem conjugate_on_points {K : Type u} [Field K]
    {A : GroupScheme (Spec (CommRingCat.of K))}
    (D : GroupScheme (Spec (CommRingCat.of K)) ⥤ GroupScheme (Spec (CommRingCat.of K)))
    (i : D.obj A ≅ A) (s : MulAut (rationalPoints A))
    (t : rationalPoints A → rationalPoints (D.obj A))
    (hs : ∀ (f : A ⟶ A) (x : rationalPoints A), s (rationalPoints.map f x) =
      rationalPoints.map (D.map f ≫ i.hom) (t x))
    (f : A ⟶ A) (x : rationalPoints A) :
    rationalPoints.map (i.inv ≫ D.map f ≫ i.hom) (s x) = s (rationalPoints.map f x) := by
  have h := hs (𝟙 _) x
  rw [D.map_id, Category.id_comp, rationalPoints.map_apply (𝟙 _),
    Grp.id_hom_hom, Category.comp_id] at h
  rw [hs, h, cancel_on_points]

private theorem inner_ext {K : Type u} [Field K] [IsAlgClosed K]
    {A : GroupScheme (Spec (CommRingCat.of K))} (hA : IsConnectedReductive A)
    (s : MulAut (rationalPoints A)) (f : A ≅ A) (n : rationalPoints A) (g : A ⟶ A)
    (hg : ∀ x, rationalPoints.map g (s x) = s (rationalPoints.map f.hom x))
    (h : ∀ y, s (rationalPoints.mapEquiv f y) =
      n * rationalPoints.mapEquiv f (s y) * n⁻¹) :
    g = f.hom ≫ (A.innerIso n).hom := by
  let := hA.smooth
  let := hA.isAffineHom
  let : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K _ A.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  obtain ⟨y, rfl⟩ := s.surjective x
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  exact (hg y).trans (h y)

section SectionComparison

variable {K : Type u} [Field K] [IsAlgClosed K]
  (b : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F))
  (a : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K)) (ha : a ≫ b = b)

local notation "A" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) H

private theorem inner_of_section (hA : IsConnectedReductive A)
    (s : MulAut (rationalPoints A))
    (hs : ∀ {J : GroupScheme (Spec (CommRingCat.of K))} (g : J ⟶ A) (x : rationalPoints J),
      s (rationalPoints.map g x) =
      rationalPoints.map ((GroupScheme.baseChange a).map g ≫ (descentBaseChangeIso b a ha H).hom)
        (baseChangeSectionHom a J x))
    (f : A ≅ A) (n : rationalPoints A)
    (h : ∀ y, s (rationalPoints.mapEquiv f y) =
      n * rationalPoints.mapEquiv f (s y) * n⁻¹) :
    descentConjugate b a ha f.hom = f.hom ≫ ((A).innerIso n).hom :=
  inner_ext hA s f n _ (conjugate_on_points (GroupScheme.baseChange a)
    (descentBaseChangeIso b a ha H) s (baseChangeSectionHom a A) (hs (J := A)) f.hom) h

end SectionComparison

-- Keep the base change explicit here and in `inner_on_schemes` so that
-- `inner_of_section` can be applied without expanding the group functor.
private theorem natural_section {K : Type u} [Field K] [Algebra F K] (σ : K ≃ₐ[F] K)
    {J : GroupScheme (Spec (CommRingCat.of K))}
    (g : J ⟶ (GroupScheme.baseChange (baseMap F K)).obj H) (x : rationalPoints J) :
    rationalConjugate F K H σ (rationalPoints.map g x) =
      rationalPoints.map ((GroupScheme.baseChange (galoisBaseMap F K σ)).map g ≫
        (descentBaseChangeIso (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H).hom)
        (baseChangeSectionHom (galoisBaseMap F K σ) J x) := by
  apply rationalConjugate_eq_of_fst F K H σ
  rw [rationalPoints.map_apply, rationalPoints.map_apply]
  exact baseChangeSectionHom_comp_descent_fst (baseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) H g x

/-- On a smooth affine group, the pointwise discrepancy identity gives the
scheme-theoretic discrepancy identity. -/
theorem inner_on_schemes {K : Type u} [Field K] [Algebra F K] [IsAlgClosed K]
    (hH : IsConnectedReductive ((GroupScheme.baseChange (baseMap F K)).obj H)) (σ : K ≃ₐ[F] K)
    (f : (GroupScheme.baseChange (baseMap F K)).obj H ≅
      (GroupScheme.baseChange (baseMap F K)).obj H)
    (n : rationalPoints ((GroupScheme.baseChange (baseMap F K)).obj H))
    (h : ∀ y, rationalConjugate F K H σ (rationalPoints.mapEquiv f y) =
      n * rationalPoints.mapEquiv f (rationalConjugate F K H σ y) * n⁻¹) :
    descentConjugate (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) f.hom =
      f.hom ≫ (((GroupScheme.baseChange (baseMap F K)).obj H).innerIso n).hom :=
  inner_of_section (H := H) (baseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) hH
    (rationalConjugate F K H σ)
    (natural_section (H := H) σ) f n h

/-- A geometric isomorphism with the supplied inner descent law has the same
law on points of the base-changed group schemes. -/
theorem group_descent_on_points (e : overClosure G ≅ overClosure H)
    (u : Gal F → Geom H)
    (hu : ∀ (σ : Gal F) (g : Geom G), geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹)
    (σ : Gal F) (x : rationalPoints (overClosure G)) :
    rationalPoints.mapEquiv e (rationalConjugate F (AlgebraicClosure F) G σ x) =
      (geomEquiv H).symm (u σ) * rationalConjugate F (AlgebraicClosure F) H σ
        (rationalPoints.mapEquiv e x) * ((geomEquiv H).symm (u σ))⁻¹ := by
  have he (y : rationalPoints (overClosure G)) : geomEquiv H (rationalPoints.mapEquiv e y) =
      geomIso e (geomEquiv G y) := by simp only [geomIso, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply]
  have hc (J : GroupScheme (Spec (CommRingCat.of F))) (y : rationalPoints (overClosure J)) :
      geomEquiv J (rationalConjugate F (AlgebraicClosure F) J σ y) = σ • geomEquiv J y :=
    baseChangeCoeffEquiv_rationalConjugate F (AlgebraicClosure F) J σ y
  apply (geomEquiv H).injective
  rw [he, hc, hu, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, hc, he]

private theorem compatible_on_points {K : Type u} [Field K]
    {A B : GroupScheme (Spec (CommRingCat.of K))} (e : A ≅ B) (θ : A ≅ A) (f : B ≅ B)
    (r : rationalPoints B) (hr : θ ≪≫ e = e ≪≫ f ≪≫ B.innerIso r) (g : rationalPoints A) :
    rationalPoints.mapEquiv e (rationalPoints.mapEquiv θ g) =
      r * rationalPoints.mapEquiv f (rationalPoints.mapEquiv e g) * r⁻¹ := by
  have h := congrArg (fun i : A ≅ B => g ≫ i.hom.hom.hom) hr
  dsimp only [Iso.trans_hom, Grp.comp_hom_hom] at h
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, comp_innerIso_hom,
    constantPoint_self] at h
  exact h

end PinnedTwist

/-- Transport `θ` through an inner twisting `e` and remove an inner factor
so that the remaining automorphism preserves an `F`-splitting. -/
theorem exists_pinnedTwist {F : Type u} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} (hH : IsQuasiSplit H) (θ : G ≅ G)
    (e : overClosure G ≅ overClosure H) (u : Gal F → Geom H)
    (hu : ∀ (σ : Gal F) (g : Geom G), geomIso e (σ • g) = u σ * (σ • geomIso e g) * (u σ)⁻¹) :
    letI := hH.isConnectedReductive.isAffineHom
    ∃ (ψ : H ≅ H) (r : Geom H) (d : GaloisCompatiblePinningData F (AlgebraicClosure F) H)
      (i : d.pinning.Iso d.pinning),
      i.groupIso = (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso ψ ∧
        (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ ≪≫ e =
          e ≪≫ (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso ψ ≪≫
            (overClosure H).innerIso ((geomEquiv H).symm r) := by
  let := hH.isConnectedReductive.isAffineHom
  obtain ⟨d⟩ := quasiSplitClosurePinning F (AlgebraicClosure F) H hH
  let θ' := (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ
  obtain ⟨i, r, hr⟩ := PinnedTwist.exists_pinned d.pinning (e.symm ≪≫ θ' ≪≫ e)
  have hs : θ' ≪≫ e = e ≪≫ i.groupIso ≪≫ (overClosure H).innerIso r := by
    rw [← hr]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  have hd (σ : Gal F) := PinnedTwist.discrepancy (rationalPoints.mapEquiv e)
    (rationalPoints.mapEquiv θ') (rationalConjugate F (AlgebraicClosure F) G σ)
    (rationalPoints.mapEquiv i.groupIso) (rationalConjugate F (AlgebraicClosure F) H σ)
    ((geomEquiv H).symm (u σ)) r
    (fun x => (rationalConjugate_naturality F (AlgebraicClosure F) θ.hom σ x).symm)
    (PinnedTwist.group_descent_on_points e u hu σ) (PinnedTwist.compatible_on_points e θ' _ r hs)
  obtain ⟨ψ, hψ⟩ := PinnedTwist.descends d i (fun σ =>
    ⟨(hd σ).choose, PinnedTwist.inner_on_schemes d.pinning.isConnectedReductive σ
      i.groupIso _ (hd σ).choose_spec⟩)
  refine ⟨ψ, geomEquiv H r, d, i, hψ, ?_⟩
  rw [MulEquiv.symm_apply_apply, hs, hψ]

end Langlands.Stabilization.TwistedElliptic
