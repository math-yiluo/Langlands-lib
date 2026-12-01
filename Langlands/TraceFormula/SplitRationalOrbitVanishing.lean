import Langlands.TraceFormula.ProductOrbitVanishing
import Langlands.TraceFormula.RationalDivisionParameters
import Langlands.TraceFormula.GeneralLinearBaseChangeCentralizerEquiv
import Langlands.TraceFormula.RationalLocalGeneralLinear
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.BaseChange.TwistedLocalDescent.LocalHelpers
import Langlands.JacquetLanglands.DivisionUnits

/-! # Vanishing for rational matrix orbits absent from the division algebra -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2600
set_option maxHeartbeats 4000000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Polynomial
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.CentralSimple Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.BaseChange

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
set_option hygiene false in
local notation "Place" => Langlands.Global.FinitePlace F
set_option hygiene false in
local notation "H" => normOneSubgroup F GLₙ

local instance splitRationalOrbitAffine : IsAffine (GLₙ).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
local instance splitRationalOrbitSmooth : Smooth (GLₙ).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

private abbrev completionMatrixChart (p : Place) :
    PlaceGroupPoints F GLₙ (.inr p) ≃ₜ* GeneralLinear n (FiniteCompletion F p) :=
  localGLHomeomorph F n (.inr p)

private theorem placeOne_eq_id (p : Place) :
    placeOne F GLₙ p = MonoidHom.id (PlaceGroupPoints F GLₙ (.inr p)) := by
  apply MonoidHom.ext
  intro x
  change (GLₙ).affinePointsTarget (𝟙 GLₙ) (placeCompletion F (.inr p)) x = x
  rw [GroupScheme.affinePointsTarget_apply]
  exact Category.comp_id _

section Local

variable (p : Place)

local notation "M" => GeneralLinear n (FiniteCompletion F p)
local notation "Gₚ" => PlaceGroupPoints F GLₙ (Sum.inr p)
local notation "e" => completionMatrixChart (n := n) p

local instance splitRationalOrbitMatrixMeasure : MeasurableSpace M := borel _
local instance splitRationalOrbitMatrixBorel : BorelSpace M := ⟨rfl⟩

/-- The local orbital vanishing condition transports to the actual group-scheme
points in the matrix completion chart. -/
theorem exists_chartedLocalOrbitalVanishing
    (m : Measure M) [m.IsHaarMeasure] (f : M → ℂ) (hf : OrbitalIntegralsVanishOffElliptic m f)
    (x : Gₚ) (hr : IsRegularSemisimple (e x)) (he : ¬ IsRegularElliptic (e x)) :
    ∃ (m₀ : Measure Gₚ) (_ : m₀.IsHaarMeasure)
      (mC : Measure (twistedCentralizer (placeOne F GLₙ p) x))
      (_ : mC.IsHaarMeasure) (_ : mC.IsMulRightInvariant)
      (ν : Measure (LeftQuotient (twistedCentralizer (placeOne F GLₙ p) x))),
      IsCompatible _ m₀ mC ν ∧ twistedOrbitalIntegral (placeOne F GLₙ p) x ν (f ∘ e) = 0 := by
  rw [placeOne_eq_id]
  let K := FiniteCompletion F p
  let : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
  let : T2Space M := generalLinear_t2Space K n
  let : LocallyCompactSpace M := generalLinear_locallyCompactSpace K n
  let : SecondCountableTopology K := finiteCompletion_secondCountableTopology F p
  let : SecondCountableTopology M := LocalFieldTopology.generalLinear_secondCountableTopology K n
  let : m.IsMulRightInvariant := TwistedLocalDescent.isMulRightInvariant_generalLinear m
  let : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let g := e x
  let C := glCentralizer g
  let C₀ := twistedCentralizer (MonoidHom.id Gₚ) x
  have hC : IsClosed (C : Set M) := isClosed_twistedCentralizer (MonoidHom.id M) continuous_id g
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology _
  let mC : Measure C := Measure.haar
  let : mC.IsMulRightInvariant := ⟨fun y => by
    have hy : (fun z : C => z * y) = fun z : C => y * z :=
      funext fun z => glCentralizer_mul_comm hr z y
    rw [hy, map_mul_left_eq_self]⟩
  let : mC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν, hν⟩ := compatibleMeasureExists C hC m mC
  have hz := hf g hr he mC ν hν
  have hmem (z : M) : (e).symm z ∈ C₀ ↔ z ∈ C := by
    rw [mem_twistedCentralizer, mem_twistedCentralizer]
    change ((e).symm z)⁻¹ * x * (e).symm z = x ↔ z⁻¹ * g * z = g
    rw [← (e).injective.eq_iff]
    simp only [map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply, g]
  let eC := subgroupContinuousMulEquiv (e).symm C C₀ hmem
  let eQ : LeftQuotient C ≃ₜ LeftQuotient C₀ :=
    Homeomorph.Quotient.congr (e).symm.toHomeomorph (by
      intro a b
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change b * a⁻¹ ∈ C ↔ (e).symm b * ((e).symm a)⁻¹ ∈ C₀
      rw [← map_inv, ← map_mul, hmem])
  let m₀ := Measure.map (e).symm m
  let mC₀ := Measure.map eC mC
  let ν₀ := Measure.map eQ ν
  let : mC₀.IsMulRightInvariant := isMulRightInvariant_map eC mC
  have hν₀ : IsCompatible C₀ m₀ mC₀ ν₀ :=
    isCompatible_map_equiv (e).symm C C₀ eC (fun _ => rfl) eQ (fun _ => rfl) m mC ν hν
  have heval (q : LeftQuotient C) :
      twistedOrbitFunction (MonoidHom.id Gₚ) x (f ∘ e) (eQ q) =
        twistedOrbitFunction (MonoidHom.id M) g f q := by
    induction q using Quotient.inductionOn with
    | h z =>
      change twistedOrbitFunction (MonoidHom.id Gₚ) x (f ∘ e) (Quotient.mk _ ((e).symm z)) =
        twistedOrbitFunction (MonoidHom.id M) g f (Quotient.mk _ z)
      simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, Function.comp_apply,
        map_inv, map_mul, ContinuousMulEquiv.apply_symm_apply, g]
  refine ⟨m₀, (e).symm.isHaarMeasure_map _, mC₀, eC.isHaarMeasure_map _,
    inferInstance, ν₀, hν₀, ?_⟩
  change (∫ q, twistedOrbitFunction (MonoidHom.id Gₚ) x (f ∘ e) q
    ∂Measure.map eQ.toMeasurableEquiv ν) = 0
  rw [integral_map_equiv eQ.toMeasurableEquiv]
  change (∫ q, twistedOrbitFunction (MonoidHom.id Gₚ) x (f ∘ e) (eQ q) ∂ν) = 0
  change (∫ q : LeftQuotient C, twistedOrbitFunction (MonoidHom.id M) g f q ∂ν) = 0 at hz
  simp only [heval]
  exact hz

end Local

section Global

variable (hG : IsConnectedReductive GLₙ) (S : Finset Place)
  (fInf : InfiniteAdelicGroupPoints F GLₙ → ℂ)
  (φ : ∀ p : Place, GeneralLinear n (FiniteCompletion F p) → ℂ)
  (f : AdelicGroupPoints F GLₙ → ℂ)
  (hf : IsAdelicInfiniteFactorization F GLₙ S fInf
    (fun p => φ p ∘ completionMatrixChart (n := n) p) (glIntegralSubgroup F n) f)
  (r : RationalGroupPoints F GLₙ)

set_option hygiene false in
local notation "g₀" => GeneralLinearGroupPoints.rationalEquiv F n r
set_option hygiene false in
local notation "d" => rationalNormOne F GLₙ r
set_option hygiene false in
local notation "P" => (g₀ : Matrix (Fin n) (Fin n) F).charpoly
set_option hygiene false in
local notation "gₚ" => fun p : Place =>
  completionMatrixChart (n := n) p (normOneFinitePlaceProjection F GLₙ p d)

local instance splitRationalOrbitFiniteMeasure (p : Place) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) := borel _
local instance splitRationalOrbitFiniteBorel (p : Place) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) := ⟨rfl⟩

private theorem charpoly_rational_finiteProjection (p : Place) :
    (gₚ p : Matrix (Fin n) (Fin n) (FiniteCompletion F p)).charpoly =
      (P).map (algebraMap F (FiniteCompletion F p)) := by
  have hp : gₚ p = Matrix.GeneralLinearGroup.map (algebraMap F (FiniteCompletion F p)) g₀ :=
    localGLEquiv_atPlace_rational F n (.inr p) r
  rw [hp]
  exact Matrix.charpoly_map _ _

include hf in
/-- A nonelliptic finite projection with zero local orbital integral gives
zero on the canonical norm-one orbit. -/
private theorem canonicalOrbitalIntegral_eq_zero_of_local_nonelliptic
    (p : Place) (hp : p ∈ S) (m : Measure (GeneralLinear n (FiniteCompletion F p)))
    [m.IsHaarMeasure] (hvanish : OrbitalIntegralsVanishOffElliptic m (φ p))
    (hr : IsRegularSemisimple g₀) (he : ¬ IsRegularElliptic (gₚ p)) :
    ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) d))]
      [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) d))]
      (mC : Measure (twistedCentralizer (MonoidHom.id H) d)) [mC.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts mC] [mC.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) d))),
      IsCompatible _ (Measure.haar : Measure H) mC ν →
      orbitalIntegral d ν (canonicalNormOneAverage F GLₙ hG f) = 0 := by
  have hreg : IsRegularSemisimple (gₚ p) := by
    change (gₚ p : Matrix (Fin n) (Fin n) (FiniteCompletion F p)).charpoly.Separable
    rw [charpoly_rational_finiteProjection r p]
    exact hr.map
  have hcomm : ∀ x y : twistedCentralizer (MonoidHom.id H) d, x * y = y * x :=
    centralizer_commutative_of_isRegularSemisimple d
      (GeneralLinearGroupPoints.adelicHomeomorph_rational F n r) hr
  obtain ⟨m₀, h₀, mC, hC, hR, ν₀, hc, hz⟩ := exists_chartedLocalOrbitalVanishing p
    m (φ p) hvanish (normOneFinitePlaceProjection F GLₙ p d) hreg he
  let := h₀
  let := hC
  let := hR
  obtain ⟨w, hw, hfw⟩ := exists_finiteFactor_of_infiniteFactorization F GLₙ S p hp fInf
    (fun q => φ q ∘ completionMatrixChart (n := n) q) (glIntegralSubgroup F n) f hf
  rw [hfw]
  intro _ _ mH _ _ _ ν hν
  exact canonicalOrbitalIntegral_eq_zero_of_finiteFactor F GLₙ hG p d hcomm
    m₀ mC ν₀ hc _ w hw hz mH ν hν

variable {A : Type} [DivisionRing A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A]
  {v w : Place} {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion F v) Δ₁] [Algebra (FiniteCompletion F w) Δ₂]
  [FiniteDimensional (FiniteCompletion F v) Δ₁] [FiniteDimensional (FiniteCompletion F w) Δ₂]
  [Algebra.IsCentral (FiniteCompletion F v) Δ₁] [Algebra.IsCentral (FiniteCompletion F w) Δ₂]

include hf in
/-- A regular elliptic rational orbit absent from the division algebra has zero
orbital integral for the matching product test. -/
theorem canonicalOrbitalIntegral_eq_zero_of_no_division_parameter
    (hdim : Module.finrank F A = n ^ 2) (hr : IsRegularElliptic g₀)
    (hno : ∀ a : A, reducedCharpoly F A a ≠ P)
    (hv : v ∈ S) (hw : w ∈ S)
    (t₁ : FiniteCompletion F v ⊗[F] A ≃ₐ[FiniteCompletion F v] Δ₁)
    (t₂ : FiniteCompletion F w ⊗[F] A ≃ₐ[FiniteCompletion F w] Δ₂)
    (s : ∀ p : Place, p ≠ v → p ≠ w →
      FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Matrix (Fin n) (Fin n) (FiniteCompletion F p))
    (sInf : InfiniteAdeleRing F ⊗[F] A ≃ₐ[InfiniteAdeleRing F]
      Matrix (Fin n) (Fin n) (InfiniteAdeleRing F))
    (m₁ : Measure (GeneralLinear n (FiniteCompletion F v))) [m₁.IsHaarMeasure]
    (m₂ : Measure (GeneralLinear n (FiniteCompletion F w))) [m₂.IsHaarMeasure]
    (h₁ : OrbitalIntegralsVanishOffElliptic m₁ (φ v))
    (h₂ : OrbitalIntegralsVanishOffElliptic m₂ (φ w)) :
    ∀ [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) d))]
      [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) d))]
      (mC : Measure (twistedCentralizer (MonoidHom.id H) d)) [mC.IsMulRightInvariant]
      [IsFiniteMeasureOnCompacts mC] [mC.IsOpenPosMeasure]
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) d))),
      IsCompatible _ (Measure.haar : Measure H) mC ν →
      orbitalIntegral d ν (canonicalNormOneAverage F GLₙ hG f) = 0 := by
  intro _ _ mC _ _ _ ν hν
  by_cases hV : IsRegularElliptic (gₚ v)
  · by_cases hW : IsRegularElliptic (gₚ w)
    · have hd : (P).natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have h0 : (P).coeff 0 ≠ 0 := by
        intro hzero
        have hdg := Matrix.det_eq_sign_charpoly_coeff (g₀ : Matrix (Fin n) (Fin n) F)
        rw [hzero, mul_zero] at hdg
        exact Matrix.GeneralLinearGroup.det_ne_zero g₀ hdg
      have hi₁ := (charpoly_rational_finiteProjection r v) ▸ hV.2
      have hi₂ := (charpoly_rational_finiteProjection r w) ▸ hW.2
      obtain ⟨a, ha⟩ := exists_rational_reducedCharpoly_of_irreducible_at_division_places
        hdim (Matrix.charpoly_monic _) hr.2 hr.1 hd h0 t₁ t₂ hi₁ hi₂ s sInf
      exact False.elim (hno a ha)
    · exact canonicalOrbitalIntegral_eq_zero_of_local_nonelliptic hG S fInf φ f hf r
        w hw m₂ h₂ hr.1 hW mC ν hν
  · exact canonicalOrbitalIntegral_eq_zero_of_local_nonelliptic hG S fInf φ f hf r
      v hv m₁ h₁ hr.1 hV mC ν hν

end Global

end Langlands.TraceFormula
