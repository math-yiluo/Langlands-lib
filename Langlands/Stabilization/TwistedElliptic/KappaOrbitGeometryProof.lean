import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometry
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasure
import Mathlib.Algebra.Module.Injective

/-! # Recovering the positive central coordinate and descending the orbital weights -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Adelic Centralizer

universe u

namespace Kappa

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

private abbrev gm (F : Type u) [Field F] := (Gm (Spec (CommRingCat.of F))).toGrp

/-- The adelic logarithm of the identity character extends additively along
pullback to any cover epimorphic on the underlying schemes. -/
private theorem extend_log {U : Over (Spec (CommRingCat.of F))} (a : U ⟶ adelicSpec F)
    [Epi a.left] : ∃ L : Additive (U ⟶ (gm F).X) →+ ℝ,
    ∀ (y : AdelicGroupPoints F G) (χ : rationalCharacters G),
      L (Additive.ofMul (a ≫ y ≫ χ.toMul.hom.hom)) = characterLog F G y χ := by
  let j : Additive (adelicSpec F ⟶ (gm F).X) →+ Additive (U ⟶ (gm F).X) :=
    AddMonoidHom.mk' (fun z => Additive.ofMul (a ≫ z.toMul))
      fun z w => congrArg Additive.ofMul (MonObj.comp_mul a z.toMul w.toMul)
  have hj : Function.Injective j := by
    intro v w he
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    rw [← cancel_epi a.left]
    exact congrArg (fun z : Additive (U ⟶ (gm F).X) => z.toMul.left) he
  let identChar : rationalCharacters (gm F) := Additive.ofMul (𝟙 (gm F))
  let f : Additive (adelicSpec F ⟶ (gm F).X) →+ ℝ :=
    AddMonoidHom.mk' (fun z => characterLog F (gm F) z.toMul identChar) fun v w =>
      congrArg (fun l : RealCharacterDual F (gm F) => l identChar)
        (characterLog_mul F (gm F) v.toMul w.toMul)
  obtain ⟨L, hL⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom j hj f
  refine ⟨L, fun y χ => ?_⟩
  let z := AdelicGroupPoints.map F G (gm F) χ.toMul y
  change (L.comp j) (Additive.ofMul z) = _
  rw [hL]
  change characterLog F (gm F) (AdelicGroupPoints.map F G (gm F) χ.toMul y) identChar = _
  rw [characterLog_map]
  change characterLog F G y (Additive.ofMul (χ.toMul ≫ 𝟙 (gm F))) = _
  rw [Category.comp_id]
  rfl

/-- Even when the coset has no adelic lift, its twisted endpoint and the
base point have logarithms differing by an element of the moving image. -/
theorem log_endpoint {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
    {p : rationalPoints G} {c : AdelicCoset i} {δ : AdelicGroupPoints F G}
    (he : c.HasEndpoint θ p δ) :
    ∃ l, characterLog F G δ - characterLog F G (adelicPoint p) = splitDifference θ l := by
  obtain ⟨U, a, hfl, hsur, hfp, x, hx⟩ := c.localSection
  obtain ⟨L, hL⟩ := extend_log (G := G) a
  refine ⟨L.comp (GroupScheme.evalHom G (gm F) U x), ?_⟩
  apply AddMonoidHom.ext
  intro χ
  change characterLog F G δ χ - characterLog F G (adelicPoint p) χ =
    L (Additive.ofMul (x ≫ θ.hom.hom.hom ≫ χ.toMul.hom.hom)) -
      L (Additive.ofMul (x ≫ χ.toMul.hom.hom))
  rw [← hL, ← hL (adelicPoint p), ← Category.assoc a δ, he U a x hx,
    MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc]
  rw [ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg]
  abel

omit [NumberField F] in
/-- Subtract the moving component, computed by inverting the induced
operator on the quotient by the fixed space. -/
theorem exists_fixedProjection (hs : SplitRegular θ) :
    ∃ P : Module.End ℝ (RealCharacterDual F G),
      (∀ v ∈ fixedSpace θ, P v = v) ∧ ∀ v, P (splitDifference θ v) = 0 := by
  let q := (fixedSpace θ).mkQ
  let d := (fixedSpace θ).liftQ (splitDifference θ) le_rfl
  let b := (IsUnit.unit hs)⁻¹.val
  refine ⟨LinearMap.id - d.comp (b.comp q), ?_, ?_⟩
  · intro v hv
    have hq : q v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hv
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      hq, map_zero, map_zero, sub_zero]
  · intro v
    have hb : b * quotientDifference θ = 1 := (IsUnit.unit hs).inv_mul
    have he : b (q (splitDifference θ v)) = q v := by
      change (b * quotientDifference θ) (q v) = _
      rw [hb]
      rfl
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, he]
    exact sub_self _

/-- A continuous map from logarithmic coordinates recovering every point
of the positive centre. -/
theorem exists_centreSection (hG : IsConnectedReductive G) :
    ∃ s : RealCharacterDual F G → AdelicGroupPoints F G,
      Continuous s ∧ ∀ z ∈ positiveCentre G, s (characterLog F G z) = z := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := exists_isSplitComponent G
  obtain ⟨hinj, hfin⟩ := characterRestriction F G hG T i hi
  obtain ⟨I, hI, ⟨e⟩⟩ := hi.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let s := PositiveRealTorus.logSection F G T i hinj I e
  refine ⟨fun l => s (Multiplicative.ofAdd l), s.continuous, ?_⟩
  rw [positiveCentre_eq_imageSubgroup hi]
  rintro _ ⟨a, ha, rfl⟩
  exact PositiveRealTorus.logSection_characterLogHom_positivePointMap F G T i hinj I e ⟨a, ha⟩

/-- Properness persists on adjoining the positive fixed centre as a factor
when the logarithmic displacement lies in the moving image. -/
theorem proper_centre_mul (hG : IsConnectedReductive G) (hs : SplitRegular θ)
    {X : Type*} [TopologicalSpace X] {e : X → AdelicGroupPoints F G} (he : IsProperMap e)
    (v : RealCharacterDual F G)
    (hv : ∀ c, ∃ l, characterLog F G (e c) - v = splitDifference θ l) :
    IsProperMap (fun t : positiveTwistedCentre θ × X => t.1.val * e t.2) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have := (finiteDimensional_and_bijective hG).1
  obtain ⟨P, hp, hz⟩ := exists_fixedProjection hs
  obtain ⟨s, hsc, hsl⟩ := exists_centreSection hG
  let Z := fun y => s (P (characterLog F G y - v))
  have hZ : Continuous Z := hsc.comp (P.continuous_of_finiteDimensional.comp
    ((continuous_characterLog F G).sub continuous_const))
  have hrecover (z : positiveTwistedCentre θ) (c : X) : Z (z.val * e c) = z.val := by
    obtain ⟨l, hl⟩ := hv c
    unfold Z
    rw [characterLog_mul, add_sub_assoc, hl, map_add, hz, add_zero,
      hp _ (log_mem_fixedSpace θ z), hsl z.val z.property.1]
  let r := fun y => (Z y, (Z y)⁻¹ * y)
  have hr : Continuous r := hZ.prodMk (hZ.inv.mul continuous_id)
  refine isProperMap_of_comp_of_t2 ((continuous_subtype_val.comp continuous_fst).mul
    (he.continuous.comp continuous_snd)) hr ?_
  have hcomp : r ∘ (fun t : positiveTwistedCentre θ × X => t.1.val * e t.2) =
      Prod.map Subtype.val e := by
    funext t
    change (Z (t.1.val * e t.2), (Z (t.1.val * e t.2))⁻¹ * (t.1.val * e t.2)) = (t.1.val, e t.2)
    rw [hrecover, inv_mul_cancel_left]
  rw [hcomp]
  exact (closed_twistedCentre splitCentreStatement hG θ).isClosedEmbedding_subtypeVal.isProperMap.prodMap he

/-- A function on the coset space is continuous if its pullback along
every orbit map from the connected enlargement is continuous. -/
theorem continuous_of_measures {I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} {R : TorusResolution i}
    {P : AdelicPair R} {dx : CosetMeasure i} (hm : P.Measures dx)
    {Y : Type*} [TopologicalSpace Y] (f : AdelicCoset i → Y)
    (hf : ∀ (x : P.Rep) (φ : AdelicGroupPoints F P.H → AdelicCoset i),
      (∀ g, P.Presents (φ g) (x.val * extend P.H g)) → Continuous (f ∘ φ)) :
    letI := dx.topology
    Continuous f := by
  let := dx.topology
  have := P.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  obtain ⟨-, ⟨S, -, hS⟩, dh, m, -, -, hm⟩ := hm
  rw [continuous_iff_continuousAt]
  intro c
  obtain ⟨x, -, g, hg⟩ := hS c
  obtain ⟨e, _, _, he, hpres, -, -⟩ := hm x
  rw [← (hpres g c).mp hg, ← he.continuousAt_iff]
  have hq : IsQuotientMap (P.project x) := isQuotientMap_quotient_mk'
  have hcont : Continuous (f ∘ e) := hq.continuous_iff.mpr
    (hf x (e ∘ P.project x) fun k => (hpres k _).mpr rfl)
  exact hcont.continuousAt

/-- The chosen endpoint satisfies its defining equation. -/
theorem hasEndpoint (hc : AdelicCosetStatement.{u}) (p : EllipticPoint hG θ) (c : Space p) :
    c.HasEndpoint θ p.val (endpoint p c) :=
  Classical.epsilon_spec ((hc hG θ p.val p.property.1).1 c).exists

/-- The two properness statements share the same geometric input. -/
theorem proper_of_endpoint (hc : AdelicCosetStatement.{u}) (he : AdelicEndpointProperStatement.{u}) :
    KappaEndpointProperStatement.{u} ∧ KappaCentreProperStatement.{u} := by
  have h : KappaEndpointProperStatement.{u} := by
    intro F _ _ G hG θ _ _ p dx hdx
    exact he hG θ p.val p.property.1 dx hdx (endpoint p) (hasEndpoint hc p)
  refine ⟨h, ?_⟩
  intro F _ _ G hG θ hθ hs p dx hdx
  let := dx.topology
  exact proper_centre_mul hG hs (h hG θ hθ hs p dx hdx)
    (characterLog F G (adelicPoint p.val)) fun c => log_endpoint (hasEndpoint hc p c)

/-- The orbital sign is constant on each open orbit. -/
theorem sign_of_orbit (hc : AdelicCosetStatement.{u}) (hs : AdelicOrbitSignStatement.{u}) :
    KappaSignStatement.{u} := by
  intro F _ _ G hG θ _ _ p dx hdx
  let := dx.topology
  obtain ⟨R, P, hm⟩ := hdx
  let : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  apply (IsLocallyConstant.iff_continuous _).mpr
  refine continuous_of_measures hm (sign p) ?_
  intro x φ hφ
  have heq : sign p ∘ φ = fun _ => sign p (φ 1) := by
    funext g
    exact hs hG θ p.val p.property.1 R P hm.1 x g 1 (φ g) (φ 1) _ _ (hφ g) (hφ 1)
      (hasEndpoint hc p _) (hasEndpoint hc p _)
  rw [heq]
  exact continuous_const

set_option maxHeartbeats 600000 in
/-- Use an enlargement belonging to the resolution used to evaluate the character. -/
theorem pairing_of_orbit (hc : AdelicCosetStatement.{u}) (ha : AdelicAbelianizationStatement.{u})
    (hm : HomogeneousMeasureStatement.{u}) (hp : AdelicOrbitPairingStatement.{u}) :
    KappaPairingStatement.{u} := by
  intro F _ _ G hG θ _ _ p dx hdx R κ
  let := dx.topology
  obtain ⟨⟨P⟩, hP⟩ := (hc hG θ p.val p.property.1).2 R
  have hmeas := ((hm hG θ p.val p.property.1).2 dx hdx).2.2 R P
  have hab := ha hG θ p.val p.property.1 R
  refine continuous_of_measures hmeas (pairing p R κ) ?_
  intro x φ hφ
  exact hp hG θ p.val p.property.1 R hab P (hP P) x κ (ab p R ∘ φ) fun g =>
    ⟨φ g, hφ g, Classical.epsilon_spec (hab.2.1 (φ g)).exists⟩

end Kappa

/-- Reduction of the four geometric conditions to quasi-semisimple orbit data. -/
theorem kappaOrbitGeometry_of_orbits : KappaOrbitGeometryReductionStatement.{u} := by
  intro hc ha hm he hs hp
  obtain ⟨h₁, h₂⟩ := Kappa.proper_of_endpoint hc he
  exact ⟨h₁, h₂, Kappa.sign_of_orbit hc hs, Kappa.pairing_of_orbit hc ha hm hp⟩

end Langlands.Stabilization.TwistedElliptic
