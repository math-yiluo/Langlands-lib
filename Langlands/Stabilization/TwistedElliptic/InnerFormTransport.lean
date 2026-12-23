import Langlands.Stabilization.TwistedElliptic.InnerForm
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # Transport of twisted spaces along a twisted inner form

Labesse III.2. For a twisted inner form `D : TwistedInnerForm θ L`, the map
`D.phi p = geomIso D.groupIso p * D.origin` is a bijection of geometric
points, equivariant for the left and right actions of the two groups, and the
rationality criterion III.2.2 holds: a geometric point `p` is rational exactly
when the translated coordinate `D.translate x p` satisfies the descent condition
for the translated cochain `D.translatedCochain x`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy

universe u

namespace InnerFormTransport

variable {F : Type u} [Field F] {G H K : GroupScheme (Spec (CommRingCat.of F))}

theorem geomIso_trans (e : overClosure G ≅ overClosure H) (f : overClosure H ≅ overClosure K)
    (g : Geom G) : geomIso (e ≪≫ f) g = geomIso f (geomIso e g) := by
  simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

theorem geomIso_innerIso (r g : Geom H) :
    geomIso ((overClosure H).innerIso ((geomEquiv H).symm r)) g = r * g * r⁻¹ := by
  simp only [geomIso, MulEquiv.trans_apply]
  change geomEquiv H (((geomEquiv H).symm g) ≫ _) = _
  rw [comp_innerIso_hom]
  have hc : (overClosure H).constantPoint ((geomEquiv H).symm r) (Over.mk (𝟙 _)) =
      (geomEquiv H).symm r := by
    unfold constantPoint
    convert Category.id_comp _
    ext
    simp
  rw [hc, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

theorem geomAut_apply (θ : G ≅ G) (g : Geom G) :
    geomAut θ g = G.affinePointsTarget θ.hom _ g := by
  simp only [geomAut, geomIso, MulEquiv.trans_apply]
  have := GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) θ.hom
    ((geomEquiv G).symm g)
  exact this.trans (congrArg _ ((geomEquiv G).apply_symm_apply g))

theorem smul_geomAut (θ : G ≅ G) (σ : Gal F) (g : Geom G) :
    σ • geomAut θ g = geomAut θ (σ • g) := by
  rw [geomAut_apply, geomAut_apply]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality θ.hom (CommAlgCat.ofHom σ.toAlgHom)) g

theorem commute_of_isCentralPoint {z : Geom G} (hz : IsCentralPoint z) (g : Geom G) :
    Commute z g := by
  have := hz _ (𝟙 _) g
  simpa using this

private theorem descent_algebra {M : Type*} [Group M] {z A u x B Q P Tx Tu TA : M}
    (hz : ∀ g, Commute z g) (hP : P = u⁻¹ * z * B * Tu) :
    A * P * TA⁻¹ = z * ((x * u * A⁻¹)⁻¹ * (x * Q * Tx⁻¹) * (Tx * Tu * TA⁻¹)) ↔ B = Q := by
  subst hP
  have h1 : A * (u⁻¹ * z * B * Tu) * TA⁻¹ = z * (A * u⁻¹ * B * Tu * TA⁻¹) := by
    calc A * (u⁻¹ * z * B * Tu) * TA⁻¹ = (A * u⁻¹ * z) * (B * Tu * TA⁻¹) := by group
      _ = (z * (A * u⁻¹)) * (B * Tu * TA⁻¹) := by rw [(hz (A * u⁻¹)).eq]
      _ = _ := by group
  have h2 : z * ((x * u * A⁻¹)⁻¹ * (x * Q * Tx⁻¹) * (Tx * Tu * TA⁻¹)) =
      z * (A * u⁻¹ * Q * Tu * TA⁻¹) := by group
  rw [h1, h2, mul_right_inj, mul_left_inj, mul_left_inj, mul_right_inj]

variable [CharZero F]

theorem exists_geometricPoint_iff (hG : IsConnectedReductive G) (p : Geom G) :
    (∃ r : rationalPoints G, geometricPoint r = p) ↔ ∀ σ : Gal F, σ • p = p := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  constructor
  · rintro ⟨r, rfl⟩ σ
    exact GaloisPoint.conjugate_extend _ _ _ σ _
  · intro h
    have hf : p ∈ GaloisPoint.fixedSubgroup F (AlgebraicClosure F) G := h
    obtain ⟨z, hz⟩ :=
      (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F) G _).mpr hf
    obtain ⟨q, rfl⟩ := (GaloisPointComparison.rationalCoeffEquiv F G).surjective z
    exact ⟨q, hz⟩

end InnerFormTransport

namespace TwistedInnerForm

open InnerFormTransport

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)

theorem compatible_apply (g : Geom G) :
    geomIso D.groupIso (geomAut θ g) =
      D.origin * geomAut L.twist (geomIso D.groupIso g) * D.origin⁻¹ := by
  have hc : (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ ≪≫ D.groupIso =
      D.groupIso ≪≫ (GroupScheme.baseChange (toAlgebraicClosure F)).mapIso L.twist ≪≫
        (overClosure L.group).innerIso ((geomEquiv L.group).symm D.origin) := D.compatible
  have h := congrArg (fun e => geomIso e g) hc
  simp only [geomIso_trans, geomIso_innerIso] at h
  exact h

theorem phi_injective : Function.Injective D.phi := fun _ _ h =>
  (geomIso D.groupIso).injective (mul_right_cancel h)

theorem descent_step (σ : Gal F) (p : Geom G) (x : Geom L.group) :
    (σ • D.translate x p =
      D.z σ * (geomChart L.twist).conj (D.translatedCochain x σ) (D.translate x p)) ↔
      D.phi (σ • p) = D.phi p := by
  have hz := commute_of_isCentralPoint (D.z_central σ)
  have hs : D.phi (σ • p) = (D.z σ)⁻¹ * ((D.u σ)⁻¹⁻¹ * (σ • D.phi p) *
      geomAut L.twist (D.u σ)⁻¹) := D.space_descent σ p
  have hP : σ • D.phi p = (D.u σ)⁻¹ * D.z σ * D.phi (σ • p) * geomAut L.twist (D.u σ) := by
    rw [hs, map_inv]
    group
  show σ • (x⁻¹⁻¹ * D.phi p * geomAut L.twist x⁻¹) =
      D.z σ * ((x * D.u σ * (σ • x)⁻¹)⁻¹ * (x⁻¹⁻¹ * D.phi p * geomAut L.twist x⁻¹) *
        geomAut L.twist (x * D.u σ * (σ • x)⁻¹)) ↔ _
  simp only [inv_inv, map_mul, map_inv, smul_mul', smul_inv', smul_geomAut]
  exact descent_algebra hz hP

end TwistedInnerForm

open InnerFormTransport in
theorem twistedInnerForm_forall {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L) :
    Function.Bijective D.phi ∧
      (∀ g p, D.phi ((geomChart θ).left g p) =
        (geomChart L.twist).left (geomIso D.groupIso g) (D.phi p)) ∧
      (∀ p g, D.phi ((geomChart θ).right p g) =
        (geomChart L.twist).right (D.phi p) (geomIso D.groupIso g)) ∧
      ∀ (p : Geom G) (x : Geom L.group),
        (∃ r : rationalPoints G, geometricPoint r = p) ↔
          D.Descent (D.translate x p) (D.translatedCochain x) := by
  refine ⟨⟨D.phi_injective, fun q => ⟨(geomIso D.groupIso).symm (q * D.origin⁻¹), ?_⟩⟩,
    fun g p => ?_, fun p g => ?_, fun p x => ?_⟩
  · show geomIso D.groupIso ((geomIso D.groupIso).symm (q * D.origin⁻¹)) * D.origin = q
    rw [MulEquiv.apply_symm_apply, inv_mul_cancel_right]
  · show geomIso D.groupIso (g * p) * D.origin =
      geomIso D.groupIso g * (geomIso D.groupIso p * D.origin)
    rw [map_mul, mul_assoc]
  · show geomIso D.groupIso (p * geomAut θ g) * D.origin =
      geomIso D.groupIso p * D.origin * geomAut L.twist (geomIso D.groupIso g)
    rw [map_mul, D.compatible_apply]
    group
  · rw [exists_geometricPoint_iff hG]
    exact forall_congr' fun σ => D.phi_injective.eq_iff.symm.trans (D.descent_step σ p x).symm

end Langlands.Stabilization.TwistedElliptic
