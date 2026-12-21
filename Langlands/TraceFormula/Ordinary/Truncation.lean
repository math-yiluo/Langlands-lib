import Langlands.TraceFormula.GeometricKernel.NormOne
import Langlands.TraceFormula.TruncationPolynomial
import Langlands.Global.AdelicNormalizerConjugation
import Langlands.Global.AdelicIwasawaStatement
import Langlands.GroupScheme.Rational.RootSupportFiniteness

/-! # The ordinary geometric distribution on norm-one restrictions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula.Ordinary.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic GeometricKernel.Adelic
  RestrictionSplitCentre

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Z" => canonicalSubgroup F G

/-- The minimal pair, compact, height identification and a representative
of Arthur's evaluation point, specified on all rational normalizer elements. -/
structure Data where
  reductive : IsConnectedReductive G
  torus : CommGroupScheme (Spec (CommRingCat.of F))
  i : torus.toGrp ⟶ G
  [mono : Mono i.hom.hom.left]
  maximal : IsMaximalSplitTorus i
  ν : cocharacterLattice torus
  generic : IsGenericCocharacter i ν
  reflections : RelativeRootReflectionData i
  K : Subgroup A
  maximalCompact : IsMaximalCompactSubgroup F G K
  iwasawa : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K
  restriction : Function.Bijective (restrictToTorus F i ν ∅)
  origin : V torus
  origin_eq : ∀ (n : normalizerPoints i) (χ : characterLattice torus),
    eval torus χ (height maximal iwasawa restriction
      (rational F G (basePointEquiv (n : Over.mk _ ⟶ G.X)))⁻¹) =
    eval torus χ origin - eval torus (weylAction i n χ) origin

namespace Data

variable {F G} (D : Data F G)

attribute [local instance] Data.mono

/-- The chamber cut out by the simple relative roots of the minimal pair. -/
def chamber : TraceFormula.Truncation.Chamber (V D.torus) (simpleRelativeRoots D.i D.ν) where
  root a := eval D.torus a.val
  finite := (D.maximal.isSplitSubtorus.1.finite_simpleRelativeRoots D.i D.ν).to_subtype
  direction := (1 : ℝ) ⊗ₜ[ℤ] D.ν
  positive a := by
    rw [eval_tmul, one_mul, Int.cast_pos]
    exact (simpleRelativeRoots_subset_positive D.i D.ν a.property).2

/-- The identity automorphism of the based torus. -/
def identityAction : BasedAction D.i D.ν (Iso.refl G) where
  torus := Iso.refl D.torus
  square := by
    change D.i ≫ 𝟙 G = 𝟙 D.torus.toGrp ≫ D.i
    rw [Category.comp_id, Category.id_comp]
  simple a := by simp [characterLattice.congr_apply]

/-- Integrate the signed diagonal on the quotient by the rational points
and the positive split centre, using the averaged ambient test. -/
def integrated {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : A →* Circle)
    (s : Set A) (g : A → ℂ) (p : V D.torus) : ℂ :=
  ∫ q, quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction
    p ω g s q ∂canonicalMeasure F G

theorem integrated_congr {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : A →* Circle)
    (s : Set A) {f g : A → ℂ} (he : average D.reductive f = average D.reductive g) :
    D.integrated b ω s f = D.integrated b ω s g := by
  funext p
  simp only [integrated, quotientDiagonal, GeometricKernel.Adelic.diagonal,
    GeometricKernel.Adelic.kernel, he]

/-- Transport to the norm-one quotient when the diagonal is independent
of the chosen representative. -/
theorem integrated_eq_normOne {θ : G ≅ G} (b : BasedAction D.i D.ν θ) (ω : A →* Circle)
    (s : Set A) (g : A → ℂ) (p : V D.torus)
    (h : ∀ x : A, quotientDiagonal D.reductive D.maximal D.reflections b D.iwasawa
      D.restriction p ω g s (LeftCosetSpace.mk (canonicalRationalSubgroup F G) x) =
      diagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction p ω g s x) :
    D.integrated b ω s g p =
      ∫ q : NormOneRationalQuotient F G,
        diagonal D.reductive D.maximal D.reflections b D.iwasawa D.restriction p ω g s
          (q.out : H).val ∂normOneRationalQuotientHaarMeasure F G := by
  let : BorelSpace (CanonicalQuotient F G) :=
    canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  rw [integrated, ← (measurePreserving_canonicalNormOneQuotientHomeomorph F G
    D.reductive).integral_comp (canonicalNormOneQuotientHomeomorph F G
      D.reductive).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with q
  have he : canonicalNormOneQuotientHomeomorph F G D.reductive q =
      LeftCosetSpace.mk (canonicalRationalSubgroup F G) (q.out : H).val := by
    have hm : LeftCosetSpace.mk (rationalNormOneSubgroup F G) (q.out : H) = q :=
      _root_.Quotient.out_eq q
    have he := congrArg (canonicalNormOneQuotientHomeomorph F G D.reductive) hm
    rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk] at he
    rw [coe_canonicalNormOneQuotientHomeomorph]
    exact he.symm
  rw [he, h]

/-- One continuous compactly supported density with integral one. -/
def weight : Z → ℂ := (exists_fibreWeight D.reductive).choose

theorem continuous_weight : Continuous D.weight :=
  (exists_fibreWeight D.reductive).choose_spec.1

theorem hasCompactSupport_weight : HasCompactSupport D.weight :=
  (exists_fibreWeight D.reductive).choose_spec.2.1

theorem integral_weight : (∫ z, D.weight z ∂positiveCentreHaarMeasure F G D.reductive) = 1 :=
  (exists_fibreWeight D.reductive).choose_spec.2.2

/-- The ordinary norm-one integral for a rational selection `s`. -/
def truncated (s : Set A) (f : A → ℂ) : V D.torus → ℂ :=
  D.integrated D.identityAction 1 s (fibreLift D.reductive D.weight f)

theorem truncated_eq_integrated (s : Set A) {f g : A → ℂ}
    (h : Set.EqOn (average D.reductive g) f (H : Set A)) :
    D.truncated s f = D.integrated D.identityAction 1 s g := by
  apply integrated_congr
  rw [average_fibreLift D.reductive D.integral_weight, average_eq_pullback D.reductive g]
  exact normOnePullback_congr D.reductive h.symm

theorem truncated_eq_fibreLift (s : Set A) (f : A → ℂ) {w : Z → ℂ}
    (hw : (∫ z, w z ∂positiveCentreHaarMeasure F G D.reductive) = 1) :
    D.truncated s f = D.integrated D.identityAction 1 s (fibreLift D.reductive w f) := by
  apply integrated_congr
  rw [average_fibreLift D.reductive D.integral_weight, average_fibreLift D.reductive hw]

theorem truncated_congr (s : Set A) {f g : A → ℂ} (h : Set.EqOn f g (H : Set A)) :
    D.truncated s f = D.truncated s g := by
  apply integrated_congr
  rw [average_fibreLift D.reductive D.integral_weight, average_fibreLift D.reductive D.integral_weight]
  exact normOnePullback_congr D.reductive h

/-- The ordinary relative rank. -/
def degree : ℕ := Nat.card (simpleRelativeRoots D.i D.ν)

/-- Polynomial continuation of the modified diagonal integral, when it exists. -/
def polynomial (s : Set A) (f : A → ℂ) : V D.torus → ℂ :=
  D.chamber.polynomial D.degree (D.truncated s f)

/-- Evaluation at the point specified by the Weyl equations. -/
def valueOn (s : Set A) (f : A → ℂ) : ℂ := D.polynomial s f D.origin

/-- The full ordinary geometric value on the norm-one restriction of `f`. -/
def value (f : A → ℂ) : ℂ := D.valueOn Set.univ f

theorem valueOn_congr (s : Set A) {f g : A → ℂ} (h : Set.EqOn f g (H : Set A)) :
    D.valueOn s f = D.valueOn s g := by
  rw [valueOn, valueOn, polynomial, polynomial, D.truncated_congr s h]

theorem value_congr {f g : A → ℂ} (h : Set.EqOn f g (H : Set A)) :
    D.value f = D.value g := D.valueOn_congr Set.univ h

theorem valueOn_eq (s : Set A) (f : A → ℂ) {p : V D.torus → ℂ}
    (hp : D.chamber.Continues D.degree (D.truncated s f) p) :
    D.valueOn s f = p D.origin := congrFun hp.polynomial_eq D.origin

end Data
end Langlands.TraceFormula.Ordinary.Truncation
