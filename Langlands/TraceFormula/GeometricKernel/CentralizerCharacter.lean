import Langlands.TraceFormula.GeometricKernel.CentralizerSection
import Langlands.TraceFormula.GeometricKernel.CorootCharacter
import Langlands.TraceFormula.GeometricKernel.HeightOrbital
import Langlands.Global.AdelicSplitComponentIndependence
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof

/-! # Centralizer characters and the positive logarithm section -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Global.PositiveRealTorus

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {R : Type*} [CommGroup R] (hG : IsConnectedReductive G) (ω : AdelicGroupPoints F G →* R)

include hG in
set_option maxHeartbeats 1000000 in
/-- Any character kills the positive part of a maximal split torus inside the
ambient norm-one subgroup. -/
theorem character_maximal_normOne (hi : IsMaximalSplitTorus i) {x : AdelicGroupPoints F G}
    (hx : x ∈ imageSubgroup F T G i) (hx₁ : x ∈ normOneSubgroup F G) : ω x = 1 := by
  let := hi.isSplitSubtorus.mono
  obtain ⟨D,_⟩ := relativeRootReflectionExistence F G hG T i hi
  obtain ⟨t,ht,he⟩ := hx
  change AdelicGroupPoints.map F T.toGrp G i t = x at he
  subst x
  let hT := hi.isSplitSubtorus.1
  obtain ⟨v,hv⟩ := (cocharacterFunctionalEquiv hT).surjective (characterLog F T.toGrp t)
  have hmem := (map_mem_normOne_iff_log_mem_annihilator i t v hv.symm).mp hx₁
  obtain ⟨B,hB⟩ := ArthurRelative.exists_isWeylInvariantInnerProduct hG hi
  rw [← D.realCorootSpan_eq_annihilator hT (ArthurRelative.isCompl_relativeRootSpanReal hG hi)
    B hB] at hmem
  have ht' : t = cocharacterPoint hT v :=
    eq_of_characterLog_eq hT ht (cocharacterPoint_mem hT v)
      (hv.symm.trans (characterLog_cocharacterPoint hT v).symm)
  rw [ht']
  exact character_cocharacterPoint hT D ω hmem

variable [LocallyOfFiniteType G.X.hom]

include hG in
/-- A split torus may map into the group with a kernel. Its positive image
still contributes trivially to every character on norm-one points. -/
theorem character_image_normOne (hT : IsSplitTorus T.toGrp) {x : AdelicGroupPoints F G}
    (hx : x ∈ imageSubgroup F T G i) (hx₁ : x ∈ normOneSubgroup F G) : ω x = 1 := by
  obtain ⟨U,π,k,hk,hπ,_⟩ := hT.exists_factor_isSplitSubtorus' i
  obtain ⟨M,j,hj,f,hf⟩ := exists_maximalSplitTorus_extension G k hk
  refine character_maximal_normOne hG ω hj ?_ hx₁
  refine imageSubgroup_le_of_factor F G (T := T) (T' := M) (i := i) (i' := j)
    (Additive.ofMul (π ≫ f)) ?_ hx
  change (π ≫ f) ≫ j = i
  rw [Category.assoc,hf,hπ]

end Langlands.Global.PositiveRealTorus

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel
  GeometricKernel.Adelic RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration
  BaseChange PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology

local notation "A" => AdelicGroupPoints F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "T" => identityComponent m.Z
local notation "j" => centralizerTorusHom s m
local notation "σ" => centralizerSection s m S

variable {R : Type*} [CommGroup R] (ω : AdelicGroupPoints F G →* R)

/-- Restriction of an ambient character to the norm-one twisted centralizer. -/
def regularCentralizerCharacter : (C) →* R where
  toFun a := ω a.val.val
  map_one' := map_one ω
  map_mul' a c := map_mul ω a.val.val c.val.val

omit [IsAffine G.X.left] in
set_option maxHeartbeats 1100000 in
/-- The positive section of the logarithm takes values in the character kernel. -/
theorem character_centralizerSection (hG : IsConnectedReductive G) (v : centralizerParameter s m) :
    ω ((σ) v).val.val = 1 := by
  obtain ⟨B,i,hi,he⟩ := S.positive
  have hz : S.point v.val ∈ imageSubgroup F B (T) i := by
    rw [← he]
    exact ⟨Multiplicative.ofAdd v.val,rfl⟩
  obtain ⟨t,ht,ht'⟩ := hz
  change AdelicGroupPoints.map F B.toGrp (T) i t = S.point v.val at ht'
  refine character_image_normOne (i := i ≫ (j)) hG ω hi.1.1.1 ?_ ((σ) v).val.property
  refine ⟨t,ht,?_⟩
  change AdelicGroupPoints.map F B.toGrp G (i ≫ (j)) t =
    AdelicGroupPoints.map F (T) G (j) (S.point v.val)
  rw [map_comp_apply_of_hom,ht']

/-- Testing the height kernel detects triviality on the whole norm-one centralizer. -/
theorem character_flagHeightKernel_iff :
    (∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1) ↔
      ∀ a : C, ω a.val.val = 1 := by
  refine ⟨?_,fun h a _ => h a⟩
  intro h a
  obtain ⟨m⟩ := s.property
  obtain ⟨S⟩ := (torusSection_exists (identityComponent m.Z) m.torus).2
  let y := centralizerSection s m S (centralizerLog s m a)
  have hmem : a * y⁻¹ ∈ D.flagHeightKernel b hθ hb s :=
    (D.centralizerLog_eq_iff b hθ hb s m y a).mp (centralizerLog_section s m S _)
  have h₁ : regularCentralizerCharacter s ω (a * y⁻¹) = 1 := h _ hmem
  have h₂ : regularCentralizerCharacter s ω y = 1 :=
    character_centralizerSection s m S ω D.reductive _
  rw [map_mul,map_inv,h₂,inv_one,mul_one] at h₁
  exact h₁

include hθ hb in
/-- Nontriviality on the norm-one twisted centralizer kills the entire
regular integrated polynomial. -/
theorem integrated_regular_eq_zero_of_centralizer {χ : A →* Circle}
    (hΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, χ a = 1)
    (hχ : Continuous χ) (hZ : ∀ x ∈ canonicalSubgroup F G, χ x = 1)
    (hne : ¬ ∀ a : C, χ a.val.val = 1) (f : tests F G) :
    D.integrated b χ (regularClass s).val f.val = 0 := by
  rw [← D.character_flagHeightKernel_iff b hθ hb s χ] at hne
  push Not at hne
  obtain ⟨a,ha,hχa⟩ := hne
  exact D.integrated_regular_eq_zero b hθ hb s hΓ ha hχa hχ hZ f

open scoped Classical

variable {D b hθ hb s} {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)

/-- In the nonvanishing branch the character can be removed from the inner
height integral, independently of the truncation parameter. -/
theorem FlagMeasures.heightWeight_character (χ : A →* Circle) (p : V D.torus)
    (x : normOneSubgroup F G) :
    L.heightWeight χ p x =
      if ∀ a : C, χ a.val.val = 1 then L.heightWeight 1 p x else 0 := by
  have hiff := D.character_flagHeightKernel_iff b hθ hb s χ
  by_cases hc : ∀ a : C, χ a.val.val = 1
  · have h₁ : ∀ a ∈ D.flagHeightKernel b hθ hb s, (1 : A →* Circle) a.val.val = 1 :=
      fun _ _ => rfl
    have he : L.heightDensity χ p x = L.heightDensity 1 p x := by
      funext q
      simp only [FlagMeasures.heightDensity, hc, MonoidHom.one_apply]
    simp only [FlagMeasures.heightWeight, ite_eq_left (hiff.mpr hc), ite_eq_left hc, ite_eq_left h₁, he]
  · simp only [FlagMeasures.heightWeight, ite_eq_right (mt hiff.mp hc), ite_eq_right hc]

end Langlands.TraceFormula.Ordinary.Truncation.Data
