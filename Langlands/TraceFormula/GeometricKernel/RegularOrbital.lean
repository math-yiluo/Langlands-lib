import Langlands.TraceFormula.GeometricKernel.RegularClass
import Langlands.TraceFormula.GeometricKernel.EllipticOrbital

/-! # The strongly regular elliptic contribution -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ENNReal

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints RestrictionSplitCentre
  ArthurTruncation TwistedParabolic GeometricKernel GeometricKernel.Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {θ : G ≅ G}

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Q" => CanonicalQuotient F G
local notation "dm" => canonicalMeasure F G
local notation "ΓZ" => canonicalRationalSubgroup F G

namespace GeometricKernel

variable (s : Endoscopy.SimultaneousTransfer.Regular θ)

/-- Principal point in a strongly regular coarse class. -/
def regularPoint : Γ := ⟨principal F G s.val,mem_rationalSubgroup_iff_principal.mpr ⟨_,rfl⟩⟩

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem regularPoint_mem : (regularPoint s).val ∈ (regularClass s).val := by
  refine ⟨s.val,1,rfl,?_⟩
  rw [inv_one,one_mul,map_one,mul_one]
  exact IsSemisimplePart.self s.property.some.semisimple

/-- A single representative once the compact set has been enlarged to contain it. -/
def regularRepresentative (hG : IsConnectedReductive G) (Ω : Set A) :
    OrbitRepresentatives θ (regularClass s).val (insert (regularPoint s).val Ω) where
  size := 1
  rep _ := regularPoint s
  selected _ := regularPoint_mem s
  active _ := ⟨1,one_mem _,1,one_mem _,by simp⟩
  unique j k _ := Subsingleton.elim j k
  cover _ _ hd _ _ _ _ _ := ⟨0,by rw [regularClass_eq_twistedClass hG] at hd; exact hd⟩

end GeometricKernel

namespace Ordinary.Truncation.Data

variable [IsAffineHom G.X.hom] (D : Data F G) (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)
  {ω : AdelicGroupPoints F G →* Circle} (hω : Continuous ω)
  (hωΓ : ∀ a ∈ AdelicGroupPoints.rationalSubgroup F G, ω a = 1)
  (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)

attribute [local instance] Data.mono

include hθ hb hω hωΓ hωZ in
set_option maxHeartbeats 1000000 in
/-- Equivariance of every elliptic coarse piece, for arbitrary adelic translation. -/
theorem integralFunctional_conjugation_elliptic {S : Set A}
    (hs : S = Set.univ ∨ ∃ O : Classes θ, S = O.val) (he : D.IsEllipticSelection b S)
    (t : V D.torus) (z : A) (f : tests F G) :
    D.integralFunctional b hθ hb hω hωΓ hωZ hs t (conjugation D.reductive θ z f) =
      (ω z : ℂ) * D.integralFunctional b hθ hb hω hωΓ hωZ hs t f := by
  let : BorelSpace Q := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.reductive
  let r := (LeftCosetSpace.rightTranslateHomeomorph (ΓZ) z).toMeasurableEquiv
  have hr : MeasurePreserving r dm dm :=
    canonicalMeasure_rightInvariant F G centralSplitTorusCharacter D.reductive z
  let g := conjugation D.reductive θ z f
  have h (q : Q) : quotientClassSum D.reductive θ ω S g.val (r q) =
      (ω z : ℂ) * quotientClassSum D.reductive θ ω S f.val q := by
    obtain ⟨x,rfl⟩ := LeftCosetSpace.mk_surjective (ΓZ) q
    change quotientClassSum D.reductive θ ω S g.val (LeftCosetSpace.mk (ΓZ) (x * z)) = _
    rw [D.quotientClassSum_mk b hθ hb hω hωΓ hωZ hs he g,
      D.quotientClassSum_mk b hθ hb hω hωΓ hωZ hs he f]
    change classSum D.reductive θ ω S (conjugateTest (adelicPointsIso F θ).toMulEquiv z f.val)
      (x * z) = _
    unfold classSum GeometricKernel.Adelic.average
    rw [centralAverage_conjugate (canonicalSubgroup_le_center F G),rationalSum_conjugate]
  rw [integralFunctional_apply,integralFunctional_apply,
    (D.integrated_elliptic b hθ hb hω hωΓ hωZ hs he g t).2,
    (D.integrated_elliptic b hθ hb hω hωΓ hωZ hs he f t).2,
    ← hr.integral_comp' (quotientClassSum D.reductive θ ω S g.val),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ h)

variable (s : Endoscopy.SimultaneousTransfer.Regular θ)
  (he : D.IsEllipticSelection b (regularClass s).val)

local notation "hs₀" => Or.inr (Exists.intro (regularClass s) rfl)

include hθ hb he in
theorem regular_measures : Nonempty (OrbitalMeasures θ (regularPoint s)) :=
  measures_of_proper θ (regularPoint s) D.reductive
    (D.proper_elliptic_orbit b hθ hb hs₀ he (regularPoint s) (regularPoint_mem s))

include hθ hb hω hωΓ hωZ he in
set_option maxHeartbeats 1200000 in
/-- Every test has the same single-orbit formula, even when its support misses the orbit. -/
theorem regular_elliptic_term (M : OrbitalMeasures θ (regularPoint s)) (f : tests F G) :
    M.rational Set.univ ≠ ⊤ ∧
    Integrable (ellipticOrbitalFunction D.reductive θ (regularPoint s) ω f.val) M.orbital ∧
    ∀ t, D.integralFunctional b hθ hb hω hωΓ hωZ hs₀ t f =
      ellipticOrbitalTerm D.reductive θ (regularPoint s) ω f.val M := by
  have hp := D.proper_elliptic_orbit b hθ hb hs₀ he (regularPoint s) (regularPoint_mem s)
  have hΩ : IsCompact (tsupport f.val) := f.property.2.1
  obtain ⟨E⟩ := D.ellipticReduction b hθ hb he (D.coarse_stability b hθ hb hs₀).2 hΩ
  have hi := E.integrable_orbitSummand D.reductive (regularPoint s).property (regularPoint_mem s)
    hω hωΓ f.property.1.1 hΩ (subset_tsupport f.val)
  obtain ⟨hi',he'⟩ := rationalOrbitIntegral_eq_orbital D.reductive θ (regularPoint s) ω f.val hp M
    hω hωΓ hΩ f.property.1.1 (subset_tsupport f.val) hi
  refine ⟨finite_covolume_of_proper θ (regularPoint s) hp M,hi',fun t => ?_⟩
  rw [integralFunctional_apply,D.integrated_eq_orbitSum b hθ hb hω hωΓ hωZ hs₀ he
    (regularRepresentative s D.reductive (tsupport f.val)) (hΩ.insert _) f
    ((subset_tsupport f.val).trans (Set.subset_insert _ _)) t,← he']
  change (∑ _ : Fin 1, rationalOrbitIntegral D.reductive θ ω f.val (regularPoint s).val) = _
  simp

include hθ hb hω hωΓ hωZ he in
theorem regular_elliptic_conjugation (M : OrbitalMeasures θ (regularPoint s))
    (f : tests F G) (z : A) :
    ellipticOrbitalTerm D.reductive θ (regularPoint s) ω (conjugation D.reductive θ z f).val M =
      (ω z : ℂ) * ellipticOrbitalTerm D.reductive θ (regularPoint s) ω f.val M := by
  rw [← (D.regular_elliptic_term b hθ hb hω hωΓ hωZ s he M _).2.2 0,
    ← (D.regular_elliptic_term b hθ hb hω hωΓ hωZ s he M f).2.2 0]
  exact D.integralFunctional_conjugation_elliptic b hθ hb hω hωΓ hωZ hs₀ he 0 z f

end Ordinary.Truncation.Data
end Langlands.TraceFormula
