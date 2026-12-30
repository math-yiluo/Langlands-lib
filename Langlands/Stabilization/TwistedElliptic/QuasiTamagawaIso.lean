import Langlands.Stabilization.TwistedElliptic.CovolumeIso
import Langlands.Stabilization.TwistedElliptic.OrbitMeasureProof
import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaReduction
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Local component orders, quotient measures and Tamagawa measure under isomorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints QuotientIntegration

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

namespace CovolumeIso

/-- The equivalence of quotients by left multiplication by corresponding subgroups. -/
def cosets {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    {P : Subgroup A} {Q : Subgroup B} (h : ∀ x, e x ∈ Q ↔ x ∈ P) :
    LeftQuotient P ≃ LeftQuotient Q :=
  Quotient.congr e.toEquiv fun a b => by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ P ↔ e b * (e a)⁻¹ ∈ Q
    rw [← map_inv, ← map_mul, h]

variable {F : Type u} [Field F] {I J G H : GroupScheme (Spec (CommRingCat.of F))}

section Square

variable {i : I ⟶ G} {j : J ⟶ H} (c : I ≅ J) (e : G ≅ H)
    (h : c.hom ≫ j = i ≫ e.hom)

include h

theorem points (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ I.X) :
    isoPointsEquiv c U x ≫ j.hom.hom = isoPointsEquiv e U (x ≫ i.hom.hom) := by
  rw [isoPointsEquiv_apply, isoPointsEquiv_apply, Category.assoc, Category.assoc,
    ← Grp.comp_hom_hom, h, Grp.comp_hom_hom]

theorem pointRange (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X) :
    isoPointsEquiv e U x ∈ (SubgroupFunctor.range j).carrier U ↔
      x ∈ (SubgroupFunctor.range i).carrier U := by
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := (isoPointsEquiv c U).surjective y
    exact ⟨z, (isoPointsEquiv e U).injective ((points c e h U z).symm.trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, points c e h U y⟩

end Square

section Local

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (e : I ≅ J) (K : Type u) [Field K] [Algebra F K]

open Components

def coeff : Lie.AffinePoints I K ≃* Lie.AffinePoints J K :=
  isoPointsEquiv e ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K)))

/-- Components reached by points over the coefficient field. -/
def imageEquiv : Components.Image I K ≃ Components.Image J K :=
  cosets (coeff e K) (pointRange (IdentityComponent.mapIso e) e
    (IdentityComponent.mapIso_hom_identityComponentι e)
    ((algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))))

theorem imageEquiv_mk (x : Lie.AffinePoints I K) :
    imageEquiv e K (Quotient.mk _ x) = Quotient.mk _ (coeff e K x) := rfl

omit [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom] in
theorem coeff_galois (σ : Gal K) (x : Lie.AffinePoints I (AlgebraicClosure K)) :
    Lie.affineMap J (σ.restrictScalars F).toAlgHom (coeff e (AlgebraicClosure K) x) =
      coeff e (AlgebraicClosure K) (Lie.affineMap I (σ.restrictScalars F).toAlgHom x) :=
  DFunLike.congr_fun (I.affinePointsTarget_naturality e.hom
    (CommAlgCat.ofHom (σ.restrictScalars F).toAlgHom)) x

/-- Geometric cosets correspond equivariantly, even for components without a
point over the given coefficient field. -/
def fixedEquiv : Components.Fixed I K ≃ Components.Fixed J K := by
  refine (imageEquiv e (AlgebraicClosure K)).subtypeEquiv fun q => ⟨?_, ?_⟩
  · intro h y hy σ
    obtain ⟨x, rfl⟩ := (coeff e (AlgebraicClosure K)).surjective y
    rw [← imageEquiv_mk, (imageEquiv e (AlgebraicClosure K)).injective.eq_iff] at hy
    rw [coeff_galois e K σ, ← imageEquiv_mk, h x hy σ]
  · intro h x hx σ
    have hy := h (coeff e (AlgebraicClosure K) x) (by rw [← imageEquiv_mk, hx]) σ
    rw [coeff_galois e K σ, ← imageEquiv_mk] at hy
    exact (imageEquiv e (AlgebraicClosure K)).injective hy

include e in
theorem orders_eq : orders I K = orders J K :=
  Prod.ext (Nat.card_congr (imageEquiv e K)) (Nat.card_congr (fixedEquiv e K))

include e in
theorem mass_eq [NumberField F] : mass I = mass J := by
  unfold mass
  congr 1
  funext v
  have h : localOrders I v = localOrders J v := by
    cases v <;> exact orders_eq e _
  unfold factor
  rw [h]

end Local

variable [NumberField F]

section Orbit

variable {i : I ⟶ G} {j : J ⟶ H} (c : I ≅ J) (e : G ≅ H)

theorem image_iff (h : c.hom ≫ j = i ≫ e.hom) (x : AdelicGroupPoints F G) :
    adelicPointsIso F e x ∈ adelicImage j ↔ x ∈ adelicImage i :=
  pointRange c e h _ x

/-- The quotient homeomorphism induced by the ambient isomorphism. -/
def orbitEquiv (h : c.hom ≫ j = i ≫ e.hom) : Orbit i ≃ₜ Orbit j :=
  Homeomorph.Quotient.congr (adelicPointsIso F e).toHomeomorph fun a b => by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change b * a⁻¹ ∈ adelicImage i ↔
      adelicPointsIso F e b * (adelicPointsIso F e a)⁻¹ ∈ adelicImage j
    rw [← map_inv, ← map_mul, image_iff c e h]

theorem orbitEquiv_mk (h : c.hom ≫ j = i ≫ e.hom) (x : AdelicGroupPoints F G) :
    orbitEquiv c e h (toOrbit i x) = toOrbit j (adelicPointsIso F e x) := rfl

variable [IsAffineHom I.X.hom] [IsAffineHom J.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Naturality of the quotient normalization in a commuting square. -/
theorem orbitMeasure_map (h : c.hom ≫ j = i ≫ e.hom)
    {di : AdelicMeasure I} {dg : AdelicMeasure G} {dq : OrbitMeasure i}
    (hd : IsOrbitMeasure i di dg dq) :
    letI : MeasurableSpace (Orbit i) := borel _
    letI : MeasurableSpace (Orbit j) := borel _
    IsOrbitMeasure j (di.map (adelicPointsIso F c)) (dg.map (adelicPointsIso F e))
      (dq.map (orbitEquiv c e h)) := by
  let : IsAffine I.X.left := isAffine_of_isAffineHom I.X.hom
  let : IsAffine J.X.left := isAffine_of_isAffineHom J.X.hom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : MeasurableSpace (Orbit i) := borel _
  let : MeasurableSpace (Orbit j) := borel _
  let : BorelSpace (Orbit i) := ⟨rfl⟩
  let : BorelSpace (Orbit j) := ⟨rfl⟩
  obtain ⟨hi, hg, hr, hq⟩ := hd
  let D := subgroupContinuousMulEquiv (adelicPointsIso F e) (adelicImage i) (adelicImage j)
    (image_iff c e h)
  have hD : onImage j (di.map (adelicPointsIso F c)) = (onImage i di).map D := by
    have hi' : Measurable (AdelicGroupPoints.map F I G i).toMonoidHom.rangeRestrict :=
      ((AdelicGroupPoints.map F I G i).continuous.subtype_mk _).measurable
    have hj' : Measurable (AdelicGroupPoints.map F J H j).toMonoidHom.rangeRestrict :=
      ((AdelicGroupPoints.map F J H j).continuous.subtype_mk _).measurable
    have hc : Measurable (adelicPointsIso F c) := (adelicPointsIso F c).continuous.measurable
    have hD' : Measurable D := D.continuous.measurable
    unfold onImage
    rw [Measure.map_map hj' hc, Measure.map_map hD' hi']
    congr 1
    funext x
    exact Subtype.ext (points c e h _ x)
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [hD]
  exact ⟨isMulRightInvariant_map D _, isCompatible_map_equiv (adelicPointsIso F e)
    _ _ D (fun _ => rfl) (orbitEquiv c e h) (fun _ => rfl) dg (onImage i di) dq hq⟩

end Orbit

section Comparison

/-- Equality of the ambient class orders across two identity resolutions suffices
for the connected normalization. -/
theorem connected_map (e : G ≅ H) {m : AdelicMeasure G} {n : AdelicMeasure H}
    (hm : IsConnectedTamagawa m) (hn : IsConnectedTamagawa n)
    (horder : ∀ (hG : IsConnectedReductive G) (hH : IsConnectedReductive H),
      letI := hG.smooth
      letI := hG.isAffineHom
      letI := hH.smooth
      letI := hH.isAffineHom
      ∀ (R : TorusResolution (𝟙 G)) (S : TorusResolution (𝟙 H)),
        Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1) :
    m.map (adelicPointsIso F e) = n := by
  obtain ⟨hG, t, ht, hR⟩ := hm
  obtain ⟨hH, u, hu, hS⟩ := hn
  let := hG.smooth
  let := hG.isAffineHom
  let := hH.smooth
  let := hH.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨R, r⟩ := hR
  obtain ⟨S, s⟩ := hS
  have eq : t = u := by rw [r, s, horder hG hH R S, sha_card e]
  rw [eq] at ht
  exact (connected_existsUnique_isCovolume hH hu.2.1).unique (covolume e ht) hu

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]

/-- The mass of the component quotient fixes the scale on the full group. -/
theorem quasi_map (e : I ≅ J) {m : AdelicMeasure I} {n : AdelicMeasure J}
    (hm : IsQuasiTamagawa I m) (hn : IsQuasiTamagawa J n)
    (ho : HasOrbitMeasures (identityComponentι J))
    (hc : ∀ (a : AdelicMeasure (identityComponent I)) (b : AdelicMeasure (identityComponent J)),
      IsConnectedTamagawa a → IsConnectedTamagawa b →
      @Measure.map _ _ (AdelicGroupPoints.measurableSpace F (identityComponent I))
        (AdelicGroupPoints.measurableSpace F (identityComponent J))
        (adelicPointsIso F (IdentityComponent.mapIso e)) a = b) :
    m.map (adelicPointsIso F e) = n := by
  obtain ⟨-, -, a, dq, ha, hd, ht⟩ := hm
  obtain ⟨hl, hp, b, dq', hb, hd', ht'⟩ := hn
  let : MeasurableSpace (Orbit (identityComponentι I)) := borel _
  let : MeasurableSpace (Orbit (identityComponentι J)) := borel _
  let : BorelSpace (Orbit (identityComponentι I)) := ⟨rfl⟩
  let : BorelSpace (Orbit (identityComponentι J)) := ⟨rfl⟩
  let c := IdentityComponent.mapIso e
  let h := IdentityComponent.mapIso_hom_identityComponentι e
  let Q := orbitEquiv c e h
  have hq := orbitMeasure_map c e h hd
  have hab := hc a b ha hb
  rw [hab] at hq
  have hmass : (dq.map Q) Set.univ = ENNReal.ofReal (Components.mass J) := by
    rw [Measure.map_apply Q.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
      ht, mass_eq e]
  apply IsQuasiTamagawa.eq J (fun a₁ a₂ h₁ h₂ => (hc a a₁ ha h₁).symm.trans (hc a a₂ ha h₂)) ho
  · exact ⟨hl, hp, b, dq', hb, hd', ht'⟩
  · exact ⟨hl, hp, b, dq.map Q, hb, hq, hmass⟩

end Comparison

end CovolumeIso

end Langlands.Stabilization.TwistedElliptic
