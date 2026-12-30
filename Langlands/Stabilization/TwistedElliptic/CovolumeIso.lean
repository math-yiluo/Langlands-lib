import Langlands.Stabilization.TwistedElliptic.StripCovolume
import Langlands.Global.AdelicWeilPointTransport

/-! # Strip covolumes and localization kernels under rational isomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

namespace CovolumeIso

/-- Pullback of characters along a rational isomorphism. -/
def pull (e : G ≅ H) : rationalCharacters H ≃+ rationalCharacters G where
  toFun := characterRestrict e.hom
  invFun := characterRestrict e.inv
  map_add' := map_add _
  left_inv χ := by
    change (characterRestrict e.inv).comp (characterRestrict e.hom) χ = χ
    rw [← characterRestrict_comp, e.inv_hom_id, characterRestrict_id]
    rfl
  right_inv χ := by
    change (characterRestrict e.hom).comp (characterRestrict e.inv) χ = χ
    rw [← characterRestrict_comp, e.hom_inv_id, characterRestrict_id]
    rfl

/-- Restrict character pullback to the torsion subgroups. -/
def torsion (e : G ≅ H) : characterTorsion H ≃ characterTorsion G :=
  Equiv.subtypeEquiv (pull e).toEquiv (fun x => by
    have hinj : Function.Injective (pull e).toAddMonoidHom := (pull e).injective
    exact (hinj.isOfFinAddOrder_iff (x := x)).symm)

/-- Integral coordinates stay fixed and the torsion summand pulls back. -/
theorem basis (e : G ≅ H) {n : ℕ} {χ : Fin n → rationalCharacters H}
    (hχ : IsCharacterBasis χ) : IsCharacterBasis (pull e ∘ χ) := by
  let E := Equiv.prodCongr (Equiv.refl (Fin n → ℤ)) (torsion e)
  unfold IsCharacterBasis at hχ ⊢
  apply (Function.Bijective.of_comp_iff _ E.bijective).mp
  have hcoord :
      (fun b : (Fin n → ℤ) × characterTorsion G =>
        (∑ j, b.1 j • (pull e ∘ χ) j) + b.2.val) ∘ E =
      (pull e) ∘ (fun b : (Fin n → ℤ) × characterTorsion H =>
        (∑ j, b.1 j • χ j) + b.2.val) := by
    funext b
    change (∑ j, b.1 j • pull e (χ j)) + pull e b.2.val =
      pull e ((∑ j, b.1 j • χ j) + b.2.val)
    simp only [map_add, map_sum, map_zsmul]
  rw [hcoord]
  exact (pull e).bijective.comp hχ

variable [NumberField F]

theorem rational_mem (e : G ≅ H) {x : AdelicGroupPoints F G}
    (hx : x ∈ rationalSubgroup F G) : adelicPointsIso F e x ∈ rationalSubgroup F H := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨G.affinePointsTarget e.hom (CommAlgCat.of F F) y,
    DFunLike.congr_fun (rational_naturality F G e.hom) y⟩

/-- The bijection between the images of the two groups of rational points. -/
def principal (e : G ≅ H) : rationalSubgroup F G ≃ rationalSubgroup F H where
  toFun x := ⟨adelicPointsIso F e x.val, rational_mem e x.property⟩
  invFun y := ⟨adelicPointsIso F e.symm y.val, rational_mem e.symm y.property⟩
  left_inv x := Subtype.ext ((adelicPointsIso F e).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((adelicPointsIso F e).apply_symm_apply y.val)

/-- Pull a domain back along the equivariant map on adelic points. -/
theorem domain (e : G ≅ H) {m : AdelicMeasure G} {m' : AdelicMeasure H}
    (hm : MeasurePreserving (adelicPointsIso F e) m m') {s : Set (AdelicGroupPoints F H)}
    (hs : IsFundamentalDomain (rationalSubgroup F H) s m') :
    IsFundamentalDomain (rationalSubgroup F G) (adelicPointsIso F e ⁻¹' s) m := by
  apply hs.preimage_of_equiv hm.quasiMeasurePreserving (principal e).symm.bijective
  intro g x
  change adelicPointsIso F e ((adelicPointsIso F e).symm g.val * x) =
    g.val * adelicPointsIso F e x
  rw [map_mul, ContinuousMulEquiv.apply_symm_apply]

theorem strip (e : G ≅ H) {n : ℕ} (χ : Fin n → rationalCharacters H) :
    adelicPointsIso F e ⁻¹' logStrip χ = logStrip (pull e ∘ χ) := by
  ext x
  change (∀ j, dualEval F H (χ j) (characterLog F H
    (AdelicGroupPoints.map F G H e.hom x)) ∈ Set.Ico 0 1) ↔ _
  rw [characterLog_map]
  rfl

/-- The character torsion factor and actual fundamental strips give the same
covolume after adelic pushforward. -/
theorem covolume [IsAffine G.X.left] [IsAffine H.X.left] (e : G ≅ H)
    {m : AdelicMeasure G} {t : ℝ} (hc : IsCovolume m t) :
    IsCovolume (m.map (adelicPointsIso F e)) t := by
  obtain ⟨hm, ht, hf, ⟨n, χ, hχ⟩, ⟨s, hs⟩, h⟩ := hc
  let E := (adelicPointsIso F e).toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving E m (m.map (adelicPointsIso F e)) := ⟨E.measurable, rfl⟩
  refine ⟨inferInstance, ht, Finite.of_injective (torsion e) (torsion e).injective,
    ⟨n, _, basis e.symm hχ⟩, ⟨_, domain e.symm (MeasurePreserving.symm E hE) hs⟩, ?_⟩
  intro k ψ hψ a ha
  have he : MeasurableEmbedding (adelicPointsIso F e) := E.measurableEmbedding
  rw [Nat.card_congr (torsion e), he.map_apply, Set.preimage_inter, strip e ψ]
  exact h k _ (basis e hψ) _ (domain e hE ha)

/-- Postcomposition of cocycles and of their geometric adelic trivializations. -/
def shaMap (f : G ⟶ H) (c : ShaOne G) : ShaOne H := by
  refine ⟨GaloisH1.map f c.val, ?_⟩
  obtain ⟨z, x, hz, hx⟩ := c.property
  let m := G.affinePointsTarget f (CommAlgCat.of F (GeomAdeles F))
  refine ⟨GaloisH1.push f z, m x, congrArg (GaloisH1.map f) hz, fun σ => ?_⟩
  have hd : diagonal H (GaloisH1.onPoints f (z.val.val σ)) =
      m (diagonal G (z.val.val σ)) := (Category.assoc _ (z.val.val σ) f.hom.hom).symm
  have ha : m (action G σ x) = action H σ (m x) := Category.assoc _ x f.hom.hom
  exact hd.trans (by rw [hx, map_mul, map_inv, ha])

theorem shaMap_inv (e : G ≅ H) (c : ShaOne G) : shaMap e.inv (shaMap e.hom c) = c := by
  apply Subtype.ext
  change GaloisH1.map e.inv (GaloisH1.map e.hom c.val) = c.val
  induction c.val using Quotient.inductionOn with
  | h z =>
    have hz : GaloisH1.push e.inv (GaloisH1.push e.hom z) = z := by
      apply Subtype.ext
      apply Subtype.ext
      funext σ
      exact (isoPointsEquiv e _).symm_apply_apply (z.val.val σ)
    exact congrArg (fun w : GaloisZ1 G => (Quotient.mk _ w : GaloisH1 G)) hz

theorem sha_card (e : G ≅ H) : Nat.card (ShaOne G) = Nat.card (ShaOne H) :=
  Nat.card_congr (⟨shaMap e.hom, shaMap e.inv, shaMap_inv e, shaMap_inv e.symm⟩ :
    ShaOne G ≃ ShaOne H)

end CovolumeIso

end Langlands.Stabilization.TwistedElliptic
