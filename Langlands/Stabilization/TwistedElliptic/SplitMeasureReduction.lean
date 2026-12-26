import Langlands.Stabilization.TwistedElliptic.SplitMeasureAmbient
import Langlands.Stabilization.TwistedElliptic.SplitMeasureInputs
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasure

/-! # The common split Haar normalization from the character lattices of stable centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]

omit [NumberField F] in
/-- A real functional on the rational characters is determined by its values on
a finite-index image of a character restriction. -/
theorem realCharacterDualMap_injective_of_finiteIndex {H K : GroupScheme (Spec (CommRingCat.of F))}
    (f : H ⟶ K) (hf : (characterRestrict f).range.FiniteIndex) :
    Function.Injective (realCharacterDualMap F H K f) := by
  have := hf
  intro ℓ ℓ' h
  apply AddMonoidHom.ext
  intro ψ
  let l : rationalCharacters H →+ ℝ := ℓ
  let l' : rationalCharacters H →+ ℝ := ℓ'
  have hψ : l (characterRestrict f (indexPreimage (characterRestrict f) ψ)) =
      l' (characterRestrict f (indexPreimage (characterRestrict f) ψ)) :=
    DFunLike.congr_fun h (indexPreimage (characterRestrict f) ψ)
  simp only [map_indexPreimage, map_nsmul, nsmul_eq_mul] at hψ
  exact mul_left_cancel₀ (realIndex_ne_zero (characterRestrict f)) hψ

/-- If every split component has character restriction with torsion kernel and
finite-index image, the logarithm is a chart of the positive centre. -/
theorem isLogChart_of_isSplitComponent {I : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine I.X.left] [LocallyOfFiniteType I.X.hom]
    (hsplit : ∀ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ I),
      IsSplitComponent a →
        (characterRestrict a).ker ≤ AddCommGroup.torsion (rationalCharacters I) ∧
        (characterRestrict a).range.FiniteIndex) :
    LogBox.IsLogChart (centreLog I) := by
  obtain ⟨A, a, hs⟩ := exists_isSplitComponent I
  obtain ⟨hk, hfi⟩ := hsplit A a hs
  exact isLogChart_of_imageSubgroup a hs.1.1.1 hk hfi (positiveCentre_eq_imageSubgroup hs)

variable {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The second clause: under the stable split component statement, the positive
centre of the stable centralizer of a quasi-semisimple point has a unique split
Haar measure. -/
theorem existsUnique_isSplitHaar_stable (h2 : StableSplitComponentStatement.{u})
    (hG : IsConnectedReductive G) (θ : G ≅ G) {p : rationalPoints G}
    (hp : IsQuasiSemisimple θ p) :
    ∃! ν : SplitMeasure (stable hG θ p), IsSplitHaar ν := by
  obtain ⟨hfin, hsplit⟩ := h2 hG θ p hp
  exact existsUnique_isSplitHaar (isLogChart_of_isSplitComponent hsplit)

section Elliptic

variable (θ : G ≅ G)

/-- The properties of a group `I` over `G`, such as the stable centralizer of an
elliptic point, used to identify its positive centre with the positive twisted
centre: finitely generated characters, a logarithmic chart, finite-index
restriction of characters from `G`, and a split component whose image in `G`
has the positive twisted centre as positive image. -/
structure EllipticCentreData {I : GroupScheme (Spec (CommRingCat.of F))} (j : I ⟶ G) : Prop where
  finite : Module.Finite ℤ (rationalCharacters I)
  chart : LogBox.IsLogChart (centreLog I)
  finiteIndex : (characterRestrict j).range.FiniteIndex
  split : ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (a : A.toGrp ⟶ I),
    IsSplitComponent a ∧ positiveTwistedCentre θ = PositiveRealTorus.imageSubgroup F A G (a ≫ j)

variable {θ}
variable {I : GroupScheme (Spec (CommRingCat.of F))} [IsAffine I.X.left]
  [LocallyOfFiniteType I.X.hom] {j : I ⟶ G}

namespace EllipticCentreData

/-- The adelic map of `j` carries the positive centre into the positive twisted centre. -/
theorem map_mem (hd : EllipticCentreData θ j) (x : positiveCentre I) :
    AdelicGroupPoints.map F I G j x.val ∈ positiveTwistedCentre θ := by
  obtain ⟨A, a, hs, hK⟩ := hd.split
  rw [hK]
  have hx : x.val ∈ PositiveRealTorus.imageSubgroup F A I a :=
    positiveCentre_eq_imageSubgroup hs ▸ x.property
  obtain ⟨b, hb, hbx⟩ := hx
  refine ⟨b, hb, ?_⟩
  rw [← hbx]
  change AdelicGroupPoints.map F _ G (a ≫ j) b =
    AdelicGroupPoints.map F I G j (AdelicGroupPoints.map F _ I a b)
  simp only [Global.AdelicGroupPoints.map_apply, GroupScheme.affinePointsTarget_apply,
    Grp.comp_hom_hom, Category.assoc]

/-- The adelic map of `j` between positive centres. -/
def hom (hd : EllipticCentreData θ j) : positiveCentre I →* positiveTwistedCentre θ where
  toFun x := ⟨AdelicGroupPoints.map F I G j x.val, hd.map_mem x⟩
  map_one' := Subtype.ext (map_one (AdelicGroupPoints.map F I G j))
  map_mul' x y := Subtype.ext (map_mul (AdelicGroupPoints.map F I G j) x.val y.val)

theorem hom_val (hd : EllipticCentreData θ j) (x : positiveCentre I) :
    (hd.hom x).val = AdelicGroupPoints.map F I G j x.val := rfl

theorem characterLog_hom (hd : EllipticCentreData θ j) (x : positiveCentre I)
    (c : rationalCharacters G) :
    characterLog F G (hd.hom x).val c = centreLog I x (characterRestrict j c) := by
  rw [hd.hom_val, characterLog_map]
  rfl

/-- The logarithm on the positive centre of `I` is recovered from the logarithm in
`G` through the finite-index character restriction. -/
theorem centreLog_eq (hd : EllipticCentreData θ j) (x : positiveCentre I)
    (ψ : rationalCharacters I) :
    centreLog I x ψ = ((characterRestrict j).range.index : ℝ)⁻¹ *
      characterLog F G (hd.hom x).val (indexPreimage (characterRestrict j) ψ) := by
  have := hd.finiteIndex
  rw [hd.characterLog_hom, map_indexPreimage]
  let l : rationalCharacters I →+ ℝ := centreLog I x
  change l ψ = _ * l (_ • ψ)
  rw [map_nsmul, nsmul_eq_mul, inv_mul_cancel_left₀ (realIndex_ne_zero _)]

theorem bijective (hd : EllipticCentreData θ j) : Function.Bijective hd.hom := by
  constructor
  · intro x y hxy
    apply hd.chart.bijective.1
    apply realCharacterDualMap_injective_of_finiteIndex j hd.finiteIndex
    have h := congrArg (fun z : positiveTwistedCentre θ => characterLog F G z.val) hxy
    simp only [hom_val, characterLog_map] at h
    exact h
  · intro k
    obtain ⟨A, a, hs, hK⟩ := hd.split
    have hk : k.val ∈ PositiveRealTorus.imageSubgroup F A G (a ≫ j) := hK ▸ k.property
    obtain ⟨b, hb, hbk⟩ := hk
    have hmem : AdelicGroupPoints.map F _ I a b ∈ positiveCentre I := by
      rw [positiveCentre_eq_imageSubgroup hs]
      exact ⟨b, hb, rfl⟩
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    rw [hom_val, ← hbk]
    change AdelicGroupPoints.map F I G j (AdelicGroupPoints.map F _ I a b) =
      AdelicGroupPoints.map F _ G (a ≫ j) b
    simp only [Global.AdelicGroupPoints.map_apply, GroupScheme.affinePointsTarget_apply,
      Grp.comp_hom_hom, Category.assoc]

/-- The adelic map of `j` as a group isomorphism of positive centres. -/
def mulEquiv (hd : EllipticCentreData θ j) : positiveCentre I ≃* positiveTwistedCentre θ :=
  MulEquiv.ofBijective hd.hom hd.bijective

theorem continuous_mulEquiv_symm (hd : EllipticCentreData θ j) :
    Continuous hd.mulEquiv.symm := by
  rw [hd.chart.isInducing.continuous_iff]
  refine continuous_pi fun ψ => ?_
  have hc : Continuous fun k : positiveTwistedCentre θ =>
      ((characterRestrict j).range.index : ℝ)⁻¹ *
        characterLog F G k.val (indexPreimage (characterRestrict j) ψ) :=
    continuous_const.mul ((continuous_dualEval F G _).comp
      ((continuous_characterLog F G).comp continuous_subtype_val))
  refine hc.congr fun k => ?_
  have hk : hd.hom (hd.mulEquiv.symm k) = k := hd.mulEquiv.apply_symm_apply k
  change _ = centreLog I (hd.mulEquiv.symm k) ψ
  rw [hd.centreLog_eq, hk]

/-- The adelic map of `j` as an isomorphism of topological groups between the
positive centre of `I` and the positive twisted centre. -/
def equiv (hd : EllipticCentreData θ j) : positiveCentre I ≃ₜ* positiveTwistedCentre θ where
  toMulEquiv := hd.mulEquiv
  continuous_toFun :=
    ((AdelicGroupPoints.map F I G j).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := hd.continuous_mulEquiv_symm

theorem equiv_val (hd : EllipticCentreData θ j) (x : positiveCentre I) :
    (hd.equiv x).val = AdelicGroupPoints.map F I G j x.val := rfl

variable {I' : GroupScheme (Spec (CommRingCat.of F))} [IsAffine I'.X.left]
  [LocallyOfFiniteType I'.X.hom] {j' : I' ⟶ G}

/-- If the character groups of `I` and `I'` are isomorphic compatibly with
restriction from `G`, the identification of their positive centres through the
positive twisted centre is dual to this isomorphism. -/
theorem centreLog_equiv_symm (hd : EllipticCentreData θ j) (hd' : EllipticCentreData θ j')
    (φ : rationalCharacters I ≃+ rationalCharacters I')
    (hφ : ∀ χ, φ (characterRestrict j χ) = characterRestrict j' χ)
    (x : positiveCentre I') (ψ : rationalCharacters I) :
    centreLog I (hd.equiv.symm (hd'.equiv x)) ψ = centreLog I' x (φ ψ) := by
  have := hd.finiteIndex
  have hy : hd.hom (hd.equiv.symm (hd'.equiv x)) = hd'.hom x := hd.equiv.apply_symm_apply _
  have key : centreLog I (hd.equiv.symm (hd'.equiv x))
        (characterRestrict j (indexPreimage (characterRestrict j) ψ)) =
      centreLog I' x (φ (characterRestrict j (indexPreimage (characterRestrict j) ψ))) := by
    rw [← hd.characterLog_hom, hy, hd'.characterLog_hom, hφ]
  rw [map_indexPreimage] at key
  let l : rationalCharacters I →+ ℝ := centreLog I (hd.equiv.symm (hd'.equiv x))
  let l' : rationalCharacters I' →+ ℝ := centreLog I' x
  change l (_ • ψ) = l' (φ (_ • ψ)) at key
  simp only [map_nsmul, nsmul_eq_mul] at key
  exact mul_left_cancel₀ (realIndex_ne_zero _) key

/-- Transport of a split Haar measure from `I'` to `I` through the positive
twisted centre is a split Haar measure. -/
theorem isSplitHaar_map (hd : EllipticCentreData θ j) (hd' : EllipticCentreData θ j')
    (φ : rationalCharacters I ≃+ rationalCharacters I')
    (hφ : ∀ χ, φ (characterRestrict j χ) = characterRestrict j' χ)
    {ν : SplitMeasure I'} (hν : IsSplitHaar ν) :
    IsSplitHaar (ν.map (hd'.equiv.trans hd.equiv.symm)) := by
  have := hd.finite
  have := hν.1
  have hcard : Nat.card (characterTorsion I') = Nat.card (characterTorsion I) :=
    (Nat.card_congr (LogBox.torsionEquiv φ)).symm
  have hm : Measurable (hd'.equiv.trans hd.equiv.symm : positiveCentre I' → positiveCentre I) :=
    (hd'.equiv.trans hd.equiv.symm).continuous.measurable
  refine ⟨inferInstance, LogBox.finite_torsion, LogBox.exists_isBasis, fun n χ hχ => ?_⟩
  rw [Measure.map_apply hm
    (by rw [logBox_eq_box]; exact LogBox.measurableSet_box hd.chart χ)]
  have hpre : (hd'.equiv.trans hd.equiv.symm : positiveCentre I' → positiveCentre I) ⁻¹'
      logBox χ = logBox (fun j => φ (χ j)) :=
    LogBox.preimage_box_of_log (L := centreLog I) (L' := centreLog I') _ φ.toAddMonoidHom
      (fun x ψ => hd.centreLog_equiv_symm hd' φ hφ x ψ) χ
  rw [hpre, hν.2.2.2 n _ (LogBox.IsBasis.map hχ φ), hcard]

/-- The measure transported from a split Haar measure on `I` is compatible with
every split Haar measure on `I'`. -/
theorem compatibleSplitHaar (hd : EllipticCentreData θ j) (hd' : EllipticCentreData θ j')
    (φ : rationalCharacters I ≃+ rationalCharacters I')
    (hφ : ∀ χ, φ (characterRestrict j χ) = characterRestrict j' χ)
    {ν : SplitMeasure I} (hν : IsSplitHaar ν) {ν' : SplitMeasure I'} (hν' : IsSplitHaar ν') :
    CompatibleSplitHaar θ j' (ν.map hd.equiv) ν' := by
  have := hd.finite
  have huniq : ν'.map (hd'.equiv.trans hd.equiv.symm) = ν :=
    (existsUnique_isSplitHaar hd.chart).unique (hd.isSplitHaar_map hd' φ hφ hν') hν
  have hval : Measurable fun a : positiveTwistedCentre θ => a.val := measurable_subtype_coe
  have hm : Measurable (hd'.equiv.trans hd.equiv.symm : positiveCentre I' → positiveCentre I) :=
    (hd'.equiv.trans hd.equiv.symm).continuous.measurable
  have hm1 : Measurable (hd.equiv : positiveCentre I → positiveTwistedCentre θ) :=
    hd.equiv.continuous.measurable
  unfold CompatibleSplitHaar
  rw [← huniq, Measure.map_map hm1 hm, Measure.map_map hval (hm1.comp hm)]
  congr 1
  funext x
  change AdelicGroupPoints.map F I' G j' x.val = (hd.equiv (hd.equiv.symm (hd'.equiv x))).val
  rw [hd.equiv.apply_symm_apply]
  rfl

end EllipticCentreData

/-- A split Haar measure on one elliptic stable centralizer, transported to the
positive twisted centre, is a common normalization in the sense of
Labesse V.1.2, provided every elliptic stable centralizer carries the same
data with compatible characters. -/
theorem isTwistedHaar_map [IsAffine G.X.left] (hG : IsConnectedReductive G)
    (hd : EllipticCentreData θ j) {ν : SplitMeasure I} (hν : IsSplitHaar ν)
    (hall : ∀ q : rationalPoints G, IsElliptic hG θ q →
      EllipticCentreData θ (stableι hG θ q) ∧
        ∃ φ : rationalCharacters I ≃+ rationalCharacters (stable hG θ q),
          ∀ χ, φ (characterRestrict j χ) = characterRestrict (stableι hG θ q) χ) :
    IsTwistedHaar hG θ (ν.map hd.equiv) := by
  have := hν.1
  refine ⟨inferInstance, fun q hq ν' hν' => ?_⟩
  obtain ⟨hdq, φ, hφ⟩ := hall q hq
  exact hd.compatibleSplitHaar hdq φ hφ hν hν'

end Elliptic

/-- The stable centralizer of an elliptic point carries the data used in the
transport of split Haar measures. -/
theorem ellipticCentreData_stable (hsc : SplitCentreStatement.{u})
    (h2 : StableSplitComponentStatement.{u}) (h3 : EllipticCharacterStatement.{u})
    (hG : IsConnectedReductive G) (θ : G ≅ G) {p : rationalPoints G} (hp : IsElliptic hG θ p) :
    EllipticCentreData θ (stableι hG θ p) := by
  obtain ⟨hfin, hsplit⟩ := h2 hG θ p hp.1
  have hfi := (h3 hG θ).1 p hp
  obtain ⟨-, A, a, hs, htw⟩ := hp
  exact ⟨hfin, isLogChart_of_isSplitComponent hsplit, hfi, A, a, hs,
    ((hsc hG θ).2.2.2.2 A (a ≫ stableι hG θ p)).2 htw⟩

/-- The split Haar normalization of Labesse V.1.2 follows from the description
of the positive split centres, the character lattices of stable centralizers
and the compatible character comparisons at elliptic points. -/
theorem splitMeasureStatement_of_inputs (hsc : SplitCentreStatement.{u})
    (h2 : StableSplitComponentStatement.{u}) (h3 : EllipticCharacterStatement.{u}) :
    SplitMeasureStatement.{u} := by
  intro F _ _ G hG θ
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  have hcl := closed_twistedCentre hsc hG θ
  have hemb : MeasurableEmbedding (fun a : positiveTwistedCentre θ => a.val) :=
    MeasurableEmbedding.subtype_coe hcl.measurableSet
  have hex : ∃ m, IsTwistedHaar hG θ m := by
    by_cases he : ∃ p, IsElliptic hG θ p
    · obtain ⟨p, hp⟩ := he
      obtain ⟨ν, hν, -⟩ := existsUnique_isSplitHaar_stable h2 hG θ hp.1
      exact ⟨_, isTwistedHaar_map hG (ellipticCentreData_stable hsc h2 h3 hG θ hp) hν
        fun q hq => ⟨ellipticCentreData_stable hsc h2 h3 hG θ hq, (h3 hG θ).2 p q hp hq⟩⟩
    · have : LocallyCompactSpace (positiveTwistedCentre θ) := hcl.locallyCompactSpace
      exact ⟨Measure.haar, inferInstance, fun p hp => absurd ⟨p, hp⟩ he⟩
  refine ⟨existsUnique_isSplitHaar_ambient hG,
    fun p hp => existsUnique_isSplitHaar_stable h2 hG θ hp, hex, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨ν, hν, -⟩ := existsUnique_isSplitHaar_stable h2 hG θ hp.1
  obtain ⟨m, hμ⟩ := hex
  refine ⟨m, hμ, fun m' hμ' => hemb.map_injective ?_⟩
  have e1 := hμ'.2 p hp ν hν
  have e2 := hμ.2 p hp ν hν
  unfold CompatibleSplitHaar at e1 e2
  rw [← e1, e2]

end Langlands.Stabilization.TwistedElliptic
