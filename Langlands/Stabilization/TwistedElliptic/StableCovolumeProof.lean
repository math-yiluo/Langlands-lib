import Langlands.Stabilization.TwistedElliptic.StableCovolumeReduction
import Langlands.Stabilization.TwistedElliptic.StableStripChart
import Langlands.Stabilization.TwistedElliptic.StableIdentityIsoProof
import Langlands.GroupScheme.CentralIsogeny.AlmostSimpleTransfer
import Langlands.GroupScheme.Torus.SplitReductiveProof

/-! # The covolume argument for stable centralizers -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

section Centrality

variable {F : Type u} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
  (θ : G ≅ G) (p : rationalPoints G)

/-- The multiplication projection onto the stable centralizer is epimorphic. -/
theorem Centralizer.projection_epi :
    Epi (AffineHomImage.projection (multiplication hG θ p)).hom.hom := by
  let f := AffineHomImage.projection (multiplication hG θ p)
  obtain ⟨hf, hs⟩ := AffineHomImageHopfAdapter.flat_and_surjective
    (fun _ _ _ _ K hΔ hS =>
      HopfAlgebra.faithfullyFlat_subalgebra_of_comul_mem_span_of_antipode_mem K hΔ hS) f
  have : Epi f.hom.hom.left := Flat.epi_of_flat_of_surjective _
  exact Over.epi_of_epi_left f.hom.hom

omit [CharZero F] in
private theorem commute_central_image {A C : GroupScheme (Spec (CommRingCat.of F))}
    {a : A ⟶ C} (ha : IsCentral a) (b : C ⟶ G) {T : Over (Spec (CommRingCat.of F))}
    (x : T ⟶ C.X) (y : T ⟶ A.X) :
    Commute (x ≫ b.hom.hom) (y ≫ a.hom.hom ≫ b.hom.hom) := by
  have hh := congrArg (fun z => z ≫ b.hom.hom) (commute_of_mem_center (ha T y) x).symm.eq
  simpa only [Commute, SemiconjBy, MonObj.mul_comp, Category.assoc] using hh

/-- A central morphism to the neutral group remains central after inclusion
in the stable centralizer, since the other factor is ambient central. -/
theorem Centralizer.isCentral_stable_of_identityComponent
    {A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom]
    (a : A ⟶ identityComponent (stable hG θ p)) (ha : IsCentral a) :
    IsCentral (a ≫ identityComponentι (stable hG θ p)) := by
  have := projection_epi hG θ p
  apply isCentral_of_commute_of_epi (AffineHomImage.projection (multiplication hG θ p))
  intro T x y
  have : IsClosedImmersion (stableι hG θ p).hom.hom.left := (stableCentralizer hG θ p).1
  have : Mono (stableι hG θ p).hom.hom := Over.mono_of_mono_left _
  obtain ⟨e, he⟩ := exists_stableIdentityIso hG θ p
  have he' : identityComponentι (full hG θ p).group ≫ (full hG θ p).hom =
      e.inv ≫ identityComponentι (stable hG θ p) ≫ stableι hG θ p := by
    rw [← he, e.inv_hom_id_assoc]
  have he'' := congrArg (fun f => f.hom.hom) he'
  simp only [Grp.comp_hom_hom] at he''
  apply (cancel_mono (stableι hG θ p).hom.hom).mp
  rw [MonObj.mul_comp, MonObj.mul_comp, Category.assoc, comp_projection_stableι,
    Category.assoc, Grp.comp_hom_hom, Category.assoc, he'']
  apply Commute.mul_left
  · have hz := centralPart_mem_center hG θ p T (x ≫ fst _ _)
    rw [Category.assoc] at hz
    exact commute_of_mem_center hz _
  · have hh := commute_central_image ha (identityComponentι (stable hG θ p) ≫ stableι hG θ p)
      (x ≫ snd _ _ ≫ e.inv.hom.hom) y
    simpa only [Grp.comp_hom_hom, Category.assoc] using hh

end Centrality

/-- Character restriction for the stable group and reductivity of its
identity component imply finite positive strip covolumes at every Haar scale. -/
theorem stableCovolume_of_inputs (hR : StableIdentityReductiveStatement.{u})
    (hS : StableSplitComponentStatement.{u}) : StableCovolumeStatement.{u} := by
  intro F _ _ G hG θ p hp
  obtain ⟨hfin, hsplit⟩ := hS hG θ p hp
  have : IsAffine (stable hG θ p).X.left := isAffine_of_isAffineHom (stable hG θ p).X.hom
  refine hasCovolumes_of_splitComponent (hR hG θ p hp) ?_ hsplit
  intro A a ha
  have : IsAffineHom A.toGrp.X.hom := ha.1.1.1.isAffineHom
  exact isCentral_stable_of_identityComponent hG θ p a ha.1.2

/-- The reduction of the strip covolume to the two algebraic inputs. -/
theorem stableCovolumeReduction : StableCovolumeReductionStatement.{u} :=
  stableCovolume_of_inputs

end Langlands.Stabilization.TwistedElliptic
