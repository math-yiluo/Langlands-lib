import Langlands.Global.AdelicPositiveDecompositionReduction
import Langlands.Global.AdelicTorusCompactCover
import Langlands.Global.AdelicGroupHaarMeasure
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.SimplyConnectedBorelTorusCocycles
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.Shimura.PEL.HarrisKottwitzAdelicTransporterPoints
import Langlands.GroupScheme.Rational.NumberFieldTorsorHasseReduction
import Langlands.GroupScheme.Rational.NumberFieldHasseKernel
import Langlands.GroupScheme.Rational.NumberFieldHasseInflation
import Langlands.GroupScheme.Rational.QuotientPointCocycleComparison
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Torus.InducedTorusResolution
import Langlands.GroupScheme.Reductive.AlmostAllPlacesTorsorPoints
import Langlands.GroupScheme.GaloisPointRational

/-! # Finiteness of the Hasse kernel of a torus via adelic compactness -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.HasseFinite

open GroupScheme Global Global.AdelicGroupPoints GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type u} [Field F] [NumberField F]
  {T P Q : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem log_surj (hT : IsTorus T.toGrp) :
    Function.Surjective (characterLog F T.toGrp) := by
  have h := hT.isConnectedReductive_of_fieldSplitting
  let := h.isAffineHom
  let := h.smooth
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  obtain ⟨A, i, hi⟩ := (splitComponentStatement F T.toGrp h).1
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter h hi
  let := characterRestrictionFiniteIndexStatement F T.toGrp h A i hi
  obtain ⟨I, _, ⟨e⟩⟩ := hi.1.1.1
  let := Fintype.ofFinite I
  exact PositiveRealTorus.characterLog_surjective F T.toGrp A i hinj I e

private theorem log_pow (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : AdelicGroupPoints F G) (n : ℕ) :
    characterLog F G (x ^ n) = (n : ℝ) • characterLog F G x := by
  rw [Nat.cast_smul_eq_nsmul]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, characterLog_mul, ih, succ_nsmul]

local notation "amap" => AdelicGroupPoints.map F _ _

/-- A principal point with an adelic lift has a norm-one adelic lift. -/
theorem normOne_lift (hT : IsTorus T.toGrp) (hP : IsTorus P.toGrp) (hQ : IsTorus Q.toGrp)
    (i : T.toGrp ⟶ P.toGrp) (q : P.toGrp ⟶ Q.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (y : RationalGroupPoints F Q.toGrp) (x : AdelicGroupPoints F P.toGrp)
    (hx : amap q x = rational F Q.toGrp y) :
    ∃ w : normOneSubgroup F P.toGrp, amap q w.val = rational F Q.toGrp y := by
  obtain ⟨n, hn, s, hs⟩ := torusSurjectionIsogenySection F P Q hP hQ q hq.2.1
  let b := rational F P.toGrp (affinePointsTarget Q.toGrp s (CommAlgCat.of F F) y)
  have hb : amap q b = (rational F Q.toGrp y) ^ n := by
    have e : b = amap s (rational F Q.toGrp y) :=
      DFunLike.congr_fun (rational_naturality F Q.toGrp s) y
    rw [e]
    change ((rational F Q.toGrp y ≫ s.hom.hom) ≫ q.hom.hom) = _
    rw [Category.assoc, ← Grp.comp_hom_hom, hs, points_multiplication, zpow_natCast]
  have hmem : x ^ n * b⁻¹ ∈ (SubgroupFunctor.range i).carrier (ringTest F 𝔸[F]) := by
    rw [← hq.2.2.2, mem_range_kernelι_iff]
    change amap q (x ^ n * b⁻¹) = 1
    rw [map_mul, map_pow, map_inv, hb, hx, mul_inv_cancel]
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hmem
  have ha' : amap i a * b = x ^ n := by rw [show amap i a = _ from ha, inv_mul_cancel_right]
  have hl := congrArg (characterLog F P.toGrp) ha'
  rw [characterLog_mul, characterLog_map, show characterLog F P.toGrp b = 0 from
    characterLog_rational _ _ _, add_zero, log_pow] at hl
  obtain ⟨t, ht⟩ := log_surj hT ((n : ℝ)⁻¹ • characterLog F T.toGrp a)
  have ht' : characterLog F P.toGrp (amap i t) = characterLog F P.toGrp x := by
    rw [characterLog_map, ht, map_smul, hl, inv_smul_smul₀ (by positivity : (n : ℝ) ≠ 0)]
  have hw : x * (amap i t)⁻¹ ∈ normOneSubgroup F P.toGrp := by
    rw [← characterLog_eq_zero_iff, characterLog_mul, ← ht', ← characterLog_mul,
      mul_inv_cancel, characterLog_one]
  refine ⟨⟨_, hw⟩, ?_⟩
  have hk : amap q (amap i t) = 1 :=
    QuotientPointCocycle.kernelPoint_comp i q hq.2.2.2.symm t
  change amap q (x * (amap i t)⁻¹) = _
  rw [map_mul, map_inv, hk, inv_one, mul_one, hx]

section Descent

variable {S : Scheme.{u}} {N G H : GroupScheme S} {U X V : Over S}

/-- On a test scheme with a point of the torsor, the quotient point lifts.
The difference from the chosen local trivialization corrects the ambient lift. -/
private theorem lift_of_torsor_point [ModObj N.X X] [Flat U.hom] [Surjective U.hom]
    [QuasiCompact U.hom] (hX : IsIso (ModObj.leftSMul N.X X)) (u : U ⟶ X)
    (ξ : Cocycle N U) (hu : ∀ {Z : Over S} (a b : Z ⟶ U), ξ.toFun a b • (b ≫ u) = a ≫ u)
    (i : N ⟶ G) (q : G ⟶ H)
    (hker : SubgroupFunctor.range i = SubgroupFunctor.range (kernelι q))
    (y : 𝟙_ (Over S) ⟶ H.X) (g : U ⟶ G.X) (hg : g ≫ q.hom.hom = toUnit U ≫ y)
    (hc : ∀ {Z : Over S} (a b : Z ⟶ U), ξ.toFun a b ≫ i.hom.hom = (a ≫ g) * (b ≫ g)⁻¹)
    (x : V ⟶ X) : ∃ w : V ⟶ G.X, w ≫ q.hom.hom = toUnit V ≫ y := by
  let p := pullback.snd U.hom V.hom
  let W : Over S := Over.mk (p ≫ V.hom)
  let r : W ⟶ U := Over.homMk (pullback.fst U.hom V.hom) pullback.condition
  let t : W ⟶ V := Over.homMk p rfl
  let d := torsorDiff hX (t ≫ x) (r ≫ u)
  have hd {Z : Over S} (a : Z ⟶ W) : (a ≫ d) • ((a ≫ t) ≫ x) = (a ≫ r) ≫ u := by
    rw [Category.assoc, Category.assoc, ← ModObj.comp_smul, torsorDiff_smul]
  let c : W ⟶ G.X := (d ≫ i.hom.hom)⁻¹ * (r ≫ g)
  have heq {Z : Over S} (a b : Z ⟶ W) (e : a ≫ t = b ≫ t) : a ≫ c = b ≫ c := by
    have hd' : ξ.toFun (a ≫ r) (b ≫ r) * (b ≫ d) = a ≫ d := by
      apply (ModObj.isIso_leftSMul_iff.mp hX Z ((a ≫ t) ≫ x) ((a ≫ r) ≫ u)).unique _ (hd a)
      rw [mul_smul, e, hd, hu]
    have hi := congrArg (· ≫ i.hom.hom) hd'
    rw [MonObj.mul_comp, hc, Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hi
    simp only [c, MonObj.comp_mul, GrpObj.comp_inv, ← hi]
    group
  have he {Z : Scheme.{u}} (a b : Z ⟶ W.left) (e : a ≫ p = b ≫ p) :
      a ≫ c.left = b ≫ c.left := by
    let A : Over S := Over.mk (a ≫ W.hom)
    let a' : A ⟶ W := Over.homMk a rfl
    let b' : A ⟶ W := Over.homMk b (by
      change b ≫ p ≫ V.hom = a ≫ p ≫ V.hom
      rw [← Category.assoc, ← e, Category.assoc])
    exact congrArg (fun f => f.left) (heq a' b' (Over.OverMorphism.ext e))
  let w := EffectiveEpi.desc p c.left he
  have hw : p ≫ w = c.left := EffectiveEpi.fac _ _ _
  have hw' : w ≫ G.X.hom = V.hom := by
    rw [← cancel_epi p, ← Category.assoc, hw, Over.w]
    rfl
  let w' : V ⟶ G.X := Over.homMk w hw'
  refine ⟨w', ?_⟩
  have e : t ≫ w' ≫ q.hom.hom = t ≫ toUnit V ≫ y := by
    rw [← Category.assoc, show t ≫ w' = c from Over.OverMorphism.ext hw]
    dsimp only [c]
    rw [MonObj.mul_comp, GrpObj.inv_comp, QuotientPointCocycle.kernelPoint_comp i q hker,
      inv_one, one_mul, Category.assoc, hg, comp_toUnit_assoc, comp_toUnit_assoc]
  exact Over.OverMorphism.ext ((cancel_epi p).mp (congrArg (fun f => f.left) e))

end Descent

local notation "U" => Over.mk (algebraBaseMap F (AlgebraicClosure F))
local notation "S" => Spec (CommRingCat.of F)

private def principal (G : GroupScheme S) : rationalPoints G →* AdelicGroupPoints F G :=
  (rational F G).comp (rationalCoeffEquiv F G).toMonoidHom

private theorem principal_eq (G : GroupScheme S) (y : rationalPoints G) :
    principal G y = toUnit (ringTest F 𝔸[F]) ≫ y := by
  apply Over.OverMorphism.ext
  change (ringTest F 𝔸[F]).hom ≫ (rationalCoeffEquiv F G y).left = _
  rw [rationalCoeffEquiv_left]
  rfl

private theorem principal_map (q : P.toGrp ⟶ Q.toGrp) (x : rationalPoints P.toGrp) :
    principal Q.toGrp (x ≫ q.hom.hom) = amap q (principal P.toGrp x) := by
  rw [principal_eq, principal_eq]
  exact (Category.assoc _ _ _).symm

private theorem adelic_lift (hT : IsTorus T.toGrp)
    (i : T.toGrp ⟶ P.toGrp) (q : P.toGrp ⟶ Q.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (ξ : Cocycle T.toGrp U) (hξ : ξ.LocallyTrivial)
    (y : rationalPoints Q.toGrp) (g : U ⟶ P.toGrp.X) (hg : g ≫ q.hom.hom = toUnit U ≫ y)
    (hc : ∀ {Z : Over S} (a b : Z ⟶ U), ξ.toFun a b ≫ i.hom.hom = (a ≫ g) * (b ≫ g)⁻¹) :
    ∃ w : AdelicGroupPoints F P.toGrp, amap q w = principal Q.toGrp y := by
  have h := hT.isConnectedReductive_of_fieldSplitting
  let := h.isAffineHom
  let := h.smooth
  let := h.connectedSpace
  obtain ⟨hs, hf, hqc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  let : Surjective (U).hom := hs
  let : Flat (U).hom := hf
  let : QuasiCompact (U).hom := hqc
  let : IsAffine (U).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure F))))
  let X := CocycleTorsor.torsor ξ
  let : ModObj T.toGrp.X X := CocycleTorsor.modObj ξ
  have hX := CocycleTorsor.isIso_leftSMul ξ
  let u := CocycleTorsor.point ξ
  have hu {Z : Over S} (a b : Z ⟶ U) : ξ.toFun a b • (b ≫ u) = a ≫ u :=
    CocycleTorsor.toFun_smul_point ξ a b
  let : IsAffine X.left := inferInstanceAs (IsAffine (CocycleTorsor.torsor ξ).left)
  let : Smooth X.hom := CocycleTorsor.smooth_hom ξ
  let : GeometricallyConnected T.toGrp.X.hom := GroupScheme.geometricallyConnected_of_connected T.toGrp
  let : GeometricallyConnected X.hom :=
    AlmostAllPlacesTorsorPoints.geometricallyConnected_of_isIso_leftSMul T.toGrp X
      (CocycleTorsor.surjective_hom ξ) hX
  have hx : Nonempty (NumberFieldAdelePoints F X) := by
    apply Global.nonempty_numberFieldAdelePoints_of_local
    intro v
    let b := algebraBaseMap F (placeCompletion F v)
    let V := (Over.pullback b).obj U
    let : Surjective V.hom := inferInstanceAs (Surjective (pullback.snd (U).hom b))
    let : Flat V.hom := inferInstanceAs (Flat (pullback.snd (U).hom b))
    let : QuasiCompact V.hom := inferInstanceAs (QuasiCompact (pullback.snd (U).hom b))
    obtain ⟨x, hx⟩ := ξ.exists_point_of_baseChange_isTrivial u (fun a c => hu a c) b V
      ((Over.mapPullbackAdj b).counit.app U) (hξ v)
    exact ⟨Over.homMk x hx⟩
  rw [principal_eq]
  exact lift_of_torsor_point hX u ξ (fun a b => hu a b) i q hq.2.2.2.symm y g hg hc hx.some

private theorem finite_principal (G : GroupScheme S) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {C : Set (AdelicGroupPoints F G)} (hC : IsCompact C) :
    (principal G ⁻¹' C).Finite := by
  let Γ := rationalSubgroup F G
  have h := (Subgroup.tendsto_coe_cofinite_of_isDiscrete Γ (isDiscrete_rationalSubgroup F G))
    hC.compl_mem_cocompact
  rw [Filter.mem_map, Filter.mem_cofinite] at h
  have h' : (((↑) : Γ → AdelicGroupPoints F G) ⁻¹' C).Finite := by simpa using h
  let f : rationalPoints G → Γ := fun x => ⟨principal G x, rationalCoeffEquiv F G x, rfl⟩
  have hf : Function.Injective f := fun _ _ e =>
    (rationalCoeffEquiv F G).injective (rational_injective F G (congrArg Subtype.val e))
  change (f ⁻¹' (((↑) : Γ → AdelicGroupPoints F G) ⁻¹' C)).Finite
  exact h'.preimage hf.injOn

private theorem finite_representatives (hT : IsTorus T.toGrp)
    (hP : IsTorus P.toGrp) (hQ : IsTorus Q.toGrp)
    (i : T.toGrp ⟶ P.toGrp) (q : P.toGrp ⟶ Q.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q) :
    ∃ C : Set (rationalPoints Q.toGrp), C.Finite ∧
      ∀ y : rationalPoints Q.toGrp, (∃ w : AdelicGroupPoints F P.toGrp,
        amap q w = principal Q.toGrp y) →
        ∃ x : rationalPoints P.toGrp, y * (x ≫ q.hom.hom) ∈ C := by
  have hP' := hP.isConnectedReductive_of_fieldSplitting
  have hQ' := hQ.isConnectedReductive_of_fieldSplitting
  let := hP'.isAffineHom
  let := hQ'.isAffineHom
  let := hP'.smooth
  let := hQ'.smooth
  let : IsAffine P.toGrp.X.left := isAffine_of_isAffineHom P.toGrp.X.hom
  let : IsAffine Q.toGrp.X.left := isAffine_of_isAffineHom Q.toGrp.X.hom
  have hK := (isCompact_torusCompactSet F P.toGrp hP).image
    ((amap q).continuous.comp continuous_subtype_val)
  refine ⟨_, finite_principal Q.toGrp hK, ?_⟩
  rintro y ⟨v, hv⟩
  obtain ⟨w, hw⟩ := normOne_lift hT hP hQ i q hq (rationalCoeffEquiv F Q.toGrp y) v hv
  obtain ⟨a, ha⟩ := exists_rational_mul_mem_torusCompactSet F P.toGrp hP w
  let x := (rationalCoeffEquiv F P.toGrp).symm a
  refine ⟨x, rationalNormOne F P.toGrp a * w, ha, ?_⟩
  change amap q (rational F P.toGrp a * w.val) = principal Q.toGrp (y * (x ≫ q.hom.hom))
  have ex : principal P.toGrp x = rational F P.toGrp a := by
    simp only [principal, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, x,
      MulEquiv.apply_symm_apply]
  change amap q w.val = principal Q.toGrp y at hw
  rw [mul_comm y, map_mul, hw, map_mul, principal_map, ex]

open QuotientPointCocycle

/-- For a torus over a number field, the classes that vanish over every completion
form a finite set. -/
theorem finite_torus_hasseKernel (hT : IsTorus T.toGrp) :
    Finite (NumberFieldHasseKernel F T.toGrp) := by
  classical
  obtain ⟨P, Q, i, q, hP, hQ, hi, hq⟩ := inducedTorusResolution F T hT
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  obtain ⟨hs, hf, hqc⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  let : Surjective (U).hom := hs
  let : Flat (U).hom := hf
  let : QuasiCompact (U).hom := hqc
  let : IsAffine (U).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of (AlgebraicClosure F))))
  let : IsAffineHom (U).hom := inferInstanceAs
    (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))))
  obtain ⟨C, hC, hrep⟩ := finite_representatives hT hP.isTorus hQ i q hq
  let := hC.to_subtype
  have hk := hq.2.2.2.symm
  have h : ∀ a : NumberFieldHasseKernel F T.toGrp,
      ∃ y : C, ∃ (ξ : Cocycle T.toGrp U) (hξ : ξ.LocallyTrivial)
        (g : U ⟶ P.toGrp.X) (hg : g ≫ q.hom.hom = toUnit U ≫ y.val),
        NumberFieldHasseKernel.mk ξ hξ = a ∧
          ξ.Cohomologous (obstruction i q hk y.val g hg) := by
    intro a
    refine Quotient.inductionOn a ?_
    rintro ⟨ξ, hξ⟩
    obtain ⟨y, g, hg, he⟩ := exists_quotientPoint_of_isTrivial_map i q hk ξ
      ((ξ.map i).isTrivial_of_isInducedTorus hP)
    have hl := adelic_lift hT i q hq ξ hξ y g hg (by
      intro Z a b
      rw [he, obstruction_toFun_comp])
    obtain ⟨x, hx⟩ := hrep y hl
    let x₀ : 𝟙_ (Over S) ⟶ P.toGrp.X := x
    let y' := y * (x₀ ≫ q.hom.hom)
    let g' := g * (toUnit U ≫ x₀)
    have hg' : g' ≫ q.hom.hom = toUnit U ≫ y' := by
      simp only [g', y', MonObj.mul_comp, hg, MonObj.comp_mul, Category.assoc]
    refine ⟨⟨y', hx⟩, ξ, hξ, g', hg', rfl, ?_⟩
    exact (Cocycle.cohomologous_of_toFun_eq (fun a b => he a b)).trans
      (cohomologous_obstruction_of_mul i q hk y y' x g g' hg hg' rfl)
  choose f hf using h
  apply Finite.of_injective f
  intro a b hab
  have hfa := hf a
  rw [hab] at hfa
  obtain ⟨ξ, hξ, g, hg, rfl, h₁⟩ := hfa
  obtain ⟨ζ, hζ, g', hg', hb, h₂⟩ := hf b
  have hc := cohomologous_obstruction_of_mul i q hk (f b).val (f b).val 1 g g' hg hg'
    (by rw [MonObj.one_comp, mul_one])
  exact (show NumberFieldHasseKernel.mk ξ hξ = NumberFieldHasseKernel.mk ζ hζ from
    Quotient.sound (h₁.trans (hc.trans h₂.symm))).trans hb

end Langlands.Stabilization.TwistedElliptic.HasseFinite
