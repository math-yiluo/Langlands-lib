import Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement
import Langlands.TraceFormula.SigmaEllipticTwistedTraceGlobalizationStatement
import Langlands.BaseChange.TwistedCharacter.CentralFolding
import Langlands.BaseChange.TwistedCharacter.SigmaIntertwinerTwist
import Langlands.Group.GL.DeterminantNormDegree
import Langlands.Global.UniquePlaceCompletionNorm
import Langlands.Global.HeckeNormPowerGaloisInvariance
import Langlands.Automorphic.HeckeTwist.ArithmeticTransportTwist
import Langlands.Automorphic.HeckeTwist.CuspidalSpectralTwist
import Langlands.Automorphic.HeckeTwist.FiniteLocalTransport
import Langlands.Automorphic.HeckeDeterminantTwistSupercuspidalProof
import Langlands.Automorphic.AssociatedGammaAutomorphicTwist
import Langlands.Automorphic.LocalComponentCentralCharacter
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Representation.Twist.AdmissibilityProof
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Hecke.CommonInvarianceProof
import Langlands.Representation.Parabolic.ContragredientReversal
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fixing the central character in the twisted trace globalization

`SigmaEllipticTwistedTraceGlobalizationStatement` follows from
`SigmaTwistedTraceGlobalizationStatement`, the same statement without a central character and
without a condition on orbital integrals (`sigmaEllipticTwistedTraceCentralCharacterReduction`).

The test function is replaced by a central fold against the prescribed character `χ`: a finite
weighted average of its determinant-degree slices. The cusp given by the premise then has a
component at `w` whose central character agrees with `χ` on the units, and a unitary unramified
determinant twist `‖·‖^{s}` with `Re s = 0`, chosen by a discrete Fourier inversion over `ℤ / n`,
fixes the value at a uniformizer while keeping the twisted trace at the original test function
nonzero. This derivation is internal to the Library; the paired Markdown gives the proof and the
related literature.
-/

noncomputable section

universe uF uE uR uW

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance sigmaCentralReductionRationalAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance sigmaCentralReductionContinuousAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance sigmaCentralReductionSmoothAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) :
    AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance sigmaCentralReductionFormsAddCommGroup (F : Type*) [Field F]
    [NumberField F] (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance sigmaCentralReductionLocalSpaceAddCommGroup {F : Type*} [Field F]
    [NumberField F] {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- Elements of the centre commute. -/
theorem center_mul_comm {G : Type*} [Group G] (a b : Subgroup.center G) : a * b = b * a :=
  Subtype.ext (Subgroup.mem_center_iff.mp b.2 a)

/-- Every subgroup of a subgroup of the centre is normal in it. -/
theorem center_subgroupOf_normal {G : Type*} [Group G] (Z₀ U : Subgroup (Subgroup.center G)) :
    (U.subgroupOf Z₀).Normal := by
  refine ⟨fun a ha b => ?_⟩
  have h : b * a * b⁻¹ = a := by
    apply Subtype.ext
    change (b : Subgroup.center G) * a * (b : Subgroup.center G)⁻¹ = a
    rw [center_mul_comm (b : Subgroup.center G) a, mul_inv_cancel_right]
  rw [h]
  exact ha


section Helpers

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v)
  (hw : ∀ w' : FinitePlacesAbove E v, w' = w) (r : ℕ)

/-- The `w`-component of `finiteTensorMap v`, as a ring isomorphism `F_v ⊗_F E ≅ E_w`. -/
abbrev tensorAtW : v.adicCompletion F ⊗[F] E ≃+* w.1.adicCompletion E :=
  (tensorUniqueCompletion v w hw).toRingEquiv

theorem tensorAtW_apply (x : v.adicCompletion F ⊗[F] E) :
    tensorAtW v w hw x =
      ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
        (finiteTensorMap v).toRingHom) x := rfl

/-- The degree of the determinant at `w`. -/
abbrev degreeAtW : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) → ℤ :=
  GeneralLinear.detDegree (CompletionPadic.topologicalData w.1).ord (tensorAtW v w hw)

/-- **The unramified twists at `w`.** The `w`-component of `‖·‖^s ∘ det`, read on
`GL_{r+1}(F_v ⊗_F E)`, is `g ↦ (e^{-s log N(w)})^{d(g)}`. -/
theorem normPower_finiteLocalDeterminant_map (s : ℂ)
    (g : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) :
    ((HeckeCharacter.normPower E s).finiteLocalDeterminant (r + 1) w.1
        (Matrix.GeneralLinearGroup.map
          ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
            (finiteTensorMap v).toRingHom) g) : ℂ) =
      Complex.exp (-s * Real.log (Ideal.absNorm w.1.asIdeal : ℝ)) ^ degreeAtW v w hw r g := by
  rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
    HeckeCharacter.normPower_finiteComponent, Matrix.GeneralLinearGroup.map_det]
  have hq := one_lt_absNorm_real w.1
  have hn := GeneralLinear.norm_det_eq_zpow (CompletionPadic.topologicalData w.1).ord
    (finiteCompletion_norm_eq_zpow w.1) (tensorAtW v w hw) g
  change Complex.exp (s * ((Real.log ‖tensorAtW v w hw
    (Matrix.GeneralLinearGroup.det g : v.adicCompletion F ⊗[F] E)‖ : ℝ) : ℂ)) = _
  rw [hn, Real.log_zpow, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

/-- The degree is invariant under `id ⊗ σ`. -/
theorem degreeAtW_entrywiseAut (σ : E ≃ₐ[F] E)
    (g : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) :
    degreeAtW v w hw r (entrywiseAut (Algebra.TensorProduct.congr
      (AlgEquiv.refl : v.adicCompletion F ≃ₐ[v.adicCompletion F] _) σ) (r + 1) g) =
      degreeAtW v w hw r g := by
  let σv : v.adicCompletion F ⊗[F] E ≃ₐ[v.adicCompletion F] v.adicCompletion F ⊗[F] E :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ
  have hθ : ∀ a, ‖tensorAtW v w hw ((σv : v.adicCompletion F ⊗[F] E →+*
      v.adicCompletion F ⊗[F] E) a)‖ = ‖tensorAtW v w hw a‖ :=
    fun a => norm_tensorUniqueCompletion_congr v w hw σ a
  exact GeneralLinear.detDegree_map (one_lt_absNorm_real w.1) _ (finiteCompletion_norm_eq_zpow w.1)
    (tensorAtW v w hw) (σv : v.adicCompletion F ⊗[F] E →+* v.adicCompletion F ⊗[F] E) hθ g

/-- The `w`-component of `finiteTensorMap v`. -/
abbrev wMap : v.adicCompletion F ⊗[F] E →+* w.1.adicCompletion E :=
  (Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
    (finiteTensorMap v).toRingHom

/-- The component at `w` of a presentation, read on `GL_{r+1}(F_v ⊗_F E)`. -/
abbrev localRepAtW [CompactSpace (AdeleQuotient E)] {T : CuspidalOperatorRealization E r}
    (P : CuspidalSpectralPresentation.{uE, uW} T) :
    Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
      (P.localComponent w.1).Space :=
  (P.localComponent w.1).representation.comp (Matrix.GeneralLinearGroup.map (wMap v w))

/-- The determinant character at `w` of a Hecke character, read on `GL_{r+1}(F_v ⊗_F E)`. -/
abbrev localTwistAtW (η : HeckeCharacter E) :
    GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) →* ℂˣ :=
  (η.finiteLocalDeterminant (r + 1) w.1).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.map (wMap v w))

set_option maxHeartbeats 2000000 in
/-- A presented component at `w` has a unitary central character on `GL_{r+1}(F_v ⊗_F E)`,
coming from the unitary central character of the cusp. -/
theorem exists_unitary_centralCharacter_localRepAtW [CompactSpace (AdeleQuotient E)]
    {T : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{uE, uW} T)
    (hT : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T) :
    ∃ ω : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) →* ℂˣ,
      (∀ z, ‖(ω z : ℂ)‖ = 1) ∧ HasCentralCharacterRep (localRepAtW v w r P) ω := by
  obtain ⟨ωg, hωg1, hωg⟩ := hT
  have hloc := P.localComponent_hasCentralCharacter w.1 ωg hωg
  have hn : 0 < r + 1 := Nat.succ_pos r
  let a : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) →*
      (FiniteCompletion E w.1)ˣ :=
    (Units.map (wMap v w).toMonoidHom).comp (GeneralLinear.centralScalar hn)
  let ωw : (FiniteCompletion E w.1)ˣ →* ℂˣ :=
    (HeckeCharacter.finiteComponent (ωg : HeckeCharacter E) w.1).toMonoidHom
  refine ⟨ωw.comp a, fun z => hωg1 (finiteClassInclusion E w.1 (a z)), fun z f => ?_⟩
  have h1 := GeneralLinear.scalar_centralScalar hn z
  have hz : Matrix.GeneralLinearGroup.map (wMap v w) (z : GeneralLinear (r + 1) _) =
      Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) (a z) := by
    calc Matrix.GeneralLinearGroup.map (wMap v w) (z : GeneralLinear (r + 1) _)
        = Matrix.GeneralLinearGroup.map (wMap v w)
            (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) (GeneralLinear.centralScalar hn z)) := by
          rw [h1]
      _ = Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) (a z) :=
          Matrix.GeneralLinearGroup.map_scalar _ _
  have h := (P.localComponent w.1).representation_scalar_of_hasCentralCharacter ωg hloc (a z) f
  have e1 : ((localRepAtW v w r P) (z : GeneralLinear (r + 1) _)) f =
      (P.localComponent w.1).representation
        (Matrix.GeneralLinearGroup.map (wMap v w) (z : GeneralLinear (r + 1) _)) f := rfl
  have e2 : (((ωw.comp a) z : ℂˣ) : ℂ) =
      ((HeckeCharacter.finiteComponent (ωg : HeckeCharacter E) w.1 (a z) : ℂˣ) : ℂ) := rfl
  rw [e1, e2, hz]
  exact h

/-- Complex powers `‖·‖^s` with `Re s = 0` are unitary. -/
theorem norm_normPower_of_re_eq_zero {s : ℂ} (hs : s.re = 0) (x : IdeleClasses E) :
    ‖(HeckeCharacter.normPower E s x : ℂ)‖ = 1 := by
  rw [HeckeCharacter.normPower_apply, Complex.norm_exp]
  simp [Complex.mul_re, hs]

/-- A twist of a cusp with unitary central character by a unitary Hecke character has unitary
central character. -/
theorem hasUnitaryCentralCharacter_heckeDeterminantTwist [CompactSpace (AdeleQuotient E)]
    {T : CuspidalOperatorRealization E r}
    (hT : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T)
    (η : HeckeCharacter E) (hη : ∀ x, ‖(η x : ℂ)‖ = 1) :
    ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter
      (T.heckeDeterminantTwist η) := by
  obtain ⟨ωg, hωg1, hωg⟩ := hT
  refine ⟨η ^ (r + 1) * ωg, fun x => ?_, ?_⟩
  · simp only [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val, norm_mul, norm_pow, hη, hωg1, one_pow, one_mul]
  · change (T.realization.heckeDeterminantTwist η).toFiniteRealization.HasCentralCharacter _
    rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
    exact T.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter η ωg hωg

/-- `id ⊗ σ` on `F_v ⊗_F E`. -/
abbrev sigmaV (σ : E ≃ₐ[F] E) :
    v.adicCompletion F ⊗[F] E ≃ₐ[v.adicCompletion F] v.adicCompletion F ⊗[F] E :=
  Algebra.TensorProduct.congr AlgEquiv.refl σ

set_option maxHeartbeats 4000000 in
/-- **Transport to the twisted cusp.** If the twist of the component at `w` by the determinant
character of `η` has central character `χ` and nonzero twisted trace at `φ`, the twisted cusp
`T ⊗ (η ∘ det)` with its twisted presentation satisfies the conclusion of
`SigmaEllipticTwistedTraceGlobalizationStatement`. -/
theorem twistedCusp_conclusion [CompactSpace (AdeleQuotient E)] (σ : E ≃ₐ[F] E)
    (v₁ v₂ : Langlands.Global.FinitePlace F)
    [TopologicalSpace (v.adicCompletion F ⊗[F] E)] [IsTopologicalRing (v.adicCompletion F ⊗[F] E)]
    [T2Space (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [LocallyCompactSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [TotallyDisconnectedSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) [μ.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
    (χ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) →* ℂˣ)
    {T : CuspidalOperatorRealization E r} (P : CuspidalSpectralPresentation.{uE, uW} T)
    (η : HeckeCharacter E)
    (hU : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter
      (T.heckeDeterminantTwist η))
    (hstab : (T.heckeDeterminantTwist η).isoClass.IsGaloisStable σ)
    (hsc1 : ∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal)
    (hsc2 : ∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal)
    (hI : (P.localComponent w.1).IsIrreducible) (hA : (P.localComponent w.1).IsAdmissible)
    (hP : IsAdmissible (localRepAtW v w r P))
    (A : SigmaIntertwiner (sigmaV v σ) (r + 1) (localRepAtW v w r P))
    (hσinv : ∀ g, localTwistAtW v w r η (entrywiseAut (sigmaV v σ) (r + 1) g) =
      localTwistAtW v w r η g)
    (hker : IsOpen ((localTwistAtW v w r η).ker : Set (GeneralLinear (r + 1)
      (v.adicCompletion F ⊗[F] E))))
    (hcent : HasCentralCharacterRep
      (Langlands.twist (localTwistAtW v w r η) (localRepAtW v w r P)) χ)
    (htw : ∀ htw' : IsAdmissible
        (Langlands.twist (localTwistAtW v w r η) (localRepAtW v w r P)),
      twistedDistribution μ _ htw' (A.twist _ hσinv).toLinearMap φ ≠ 0) :
    ∃ (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
      T.isoClass.IsGaloisStable σ ∧
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) ∧
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) ∧
      (P.localComponent w.1).IsIrreducible ∧ (P.localComponent w.1).IsAdmissible ∧
      let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp
          (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom))
      HasCentralCharacterRep PiV χ ∧
      ∃ (hP : IsAdmissible PiV) (A' : SigmaIntertwiner (sigmaV v σ) (r + 1) PiV),
        twistedDistribution μ PiV hP A'.toLinearMap φ ≠ 0 := by
  refine ⟨T.heckeDeterminantTwist η, P.heckeDeterminantTwist η, hU, hstab,
    fun w₁ => heckeDeterminantTwistSupercuspidal E T P η w₁.1 (hsc1 w₁),
    fun w₂ => heckeDeterminantTwistSupercuspidal E T P η w₂.1 (hsc2 w₂),
    (P.heckeDeterminantTwist_localComponent_isIrreducible_iff η w.1).mpr hI,
    (P.heckeDeterminantTwist_localComponent_isAdmissible_iff η w.1).mpr hA, ?_⟩
  let eW := (P.heckeDeterminantTwistLocalComponentEquiv η w.1).trans
    ((P.localComponent w.1).heckeDeterminantTwistRepresentationEquiv η).symm
  let eV := (eW.compHom (Matrix.GeneralLinearGroup.map (wMap v w))).trans
    (twistCompEquiv _ _ (Matrix.GeneralLinearGroup.map (wMap v w)))
  have htwA : IsAdmissible (Langlands.twist (localTwistAtW v w r η) (localRepAtW v w r P)) :=
    (isAdmissible_twist_iff _ _ hker).mpr hP
  refine ⟨HasCentralCharacterRep.of_equiv eV.symm hcent, isAdmissible_of_equiv eV.symm htwA,
    (A.twist _ hσinv).transport eV.symm, ?_⟩
  rw [SigmaIntertwiner.transport_toLinearMap, twistedDistribution_eq_of_equivalent μ htwA _ eV.symm]
  exact htw htwA

set_option maxHeartbeats 8000000 in
/-- **After the trace formula.** From a cusp whose component at `w` has nonzero twisted trace at
a central fold of `φ`, an unramified twist `‖·‖^{s}` with `Re s = 0` gives a cusp whose component
at `w` has central character `χ` and nonzero twisted trace at `φ`. -/
theorem conclusion_of_centralFold [CompactSpace (AdeleQuotient E)] (σ : E ≃ₐ[F] E)
    (v₁ v₂ : Langlands.Global.FinitePlace F)
    [TopologicalSpace (v.adicCompletion F ⊗[F] E)] [IsTopologicalRing (v.adicCompletion F ⊗[F] E)]
    [T2Space (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [LocallyCompactSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [TotallyDisconnectedSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    [BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))]
    (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) [μ.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
    (χ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) →* ℂˣ)
    (hχ1 : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (hd : IsLocallyConstant (degreeAtW v w hw r))
    (hdmul : ∀ (z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
      (x : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)),
      degreeAtW v w hw r (z * x) = degreeAtW v w hw r z + degreeAtW v w hw r x)
    (hdiv : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)),
      ((r + 1 : ℕ) : ℤ) ∣ degreeAtW v w hw r z)
    (ϖ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
    (hϖ : degreeAtW v w hw r ϖ = ((r + 1 : ℕ) : ℤ))
    (Z₀ U : Subgroup (Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))))
    [Finite (Z₀ ⧸ U.subgroupOf Z₀)] [(U.subgroupOf Z₀).Normal]
    (hZ₀ : ∀ z, z ∈ Z₀ ↔ degreeAtW v w hw r z = 0) (hUZ : U ≤ Z₀)
    (hχU : ∀ u ∈ U, χ u = 1)
    (hφU : ∀ u ∈ U, ∀ x, φ ((u : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))⁻¹ * x) = φ x)
    (s : Finset ℤ) (hs : φ = ∑ k ∈ s, sliceTest (degreeAtW v w hw r) hd k φ) (j : ℤ)
    (hG : ∃ (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
      T.isoClass.IsGaloisStable σ ∧
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) ∧
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) ∧
      (P.localComponent w.1).IsIrreducible ∧ (P.localComponent w.1).IsAdmissible ∧
      ∃ (hP : IsAdmissible (localRepAtW v w r P))
        (A' : SigmaIntertwiner (sigmaV v σ) (r + 1) (localRepAtW v w r P)),
        twistedDistribution μ (localRepAtW v w r P) hP A'.toLinearMap
          (centralFold (degreeAtW v w hw r) hd (r + 1) (quotientRepresentatives Z₀ U) ϖ χ s j
            φ) ≠ 0) :
    ∃ (T : CuspidalOperatorRealization E r) (P : CuspidalSpectralPresentation.{uE, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
      T.isoClass.IsGaloisStable σ ∧
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) ∧
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) ∧
      (P.localComponent w.1).IsIrreducible ∧ (P.localComponent w.1).IsAdmissible ∧
      let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp
          (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom))
      HasCentralCharacterRep PiV χ ∧
      ∃ (hP : IsAdmissible PiV) (A' : SigmaIntertwiner (sigmaV v σ) (r + 1) PiV),
        twistedDistribution μ PiV hP A'.toLinearMap φ ≠ 0 := by
  obtain ⟨T', P', hU', hstab', hsc1', hsc2', hI', hA', hP', A'', htr'⟩ := hG
  have hn : 0 < r + 1 := Nat.succ_pos r
  obtain ⟨ω', hω'1, hω'⟩ := exists_unitary_centralCharacter_localRepAtW v w r P' hU'
  obtain ⟨hωZ, hpart⟩ := centralFold_consequences μ (degreeAtW v w hw r) hd hdmul ϖ hϖ Z₀ U
    (fun z hz => (hZ₀ z).mp hz) χ φ s (localRepAtW v w r P') hP' A''.toLinearMap hω' hUZ hχU
    hφU j htr'
  -- an `n`-th root of `χ(ϖ) ω'(ϖ)⁻¹`
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (χ ϖ : ℂ) * (ω' ϖ⁻¹ : ℂ) := ⟨_, rfl⟩
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_mul, hχ1, hω'1, one_mul]
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy1
    exact zero_ne_one hy1
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = Complex.exp (Complex.log y / ((r + 1 : ℕ) : ℂ)) := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by rw [hx]; exact Complex.exp_ne_zero _
  have hnC : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hxn : x ^ (r + 1) = y := by
    rw [hx, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hnC, Complex.exp_log hy0]
  -- discrete Fourier inversion
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((r + 1 : ℕ) : ℂ))) (r + 1) :=
    Complex.isPrimitiveRoot_exp (r + 1) hn.ne'
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * Real.pi * Complex.I / ((r + 1 : ℕ) : ℂ)) :=
    ⟨_, rfl⟩
  rw [← hζdef] at hζ
  obtain ⟨m, _hm, hsum⟩ := exists_rootOfUnity_twist_sum_ne_zero hn hζ x s
    (fun k => twistedDistribution μ (localRepAtW v w r P') hP' A''.toLinearMap
      (sliceTest (degreeAtW v w hw r) hd k φ)) j (hpart x hx0 (hxn.trans hy))
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = x * (ζ ^ m)⁻¹ := ⟨_, rfl⟩
  rw [← ht] at hsum
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have ht0 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hx0 (inv_ne_zero (pow_ne_zero _ hζ0))
  have htn : t ^ (r + 1) = (χ ϖ : ℂ) * (ω' ϖ⁻¹ : ℂ) := by
    rw [ht, mul_pow, inv_pow, ← pow_mul, mul_comm m, pow_mul, hζ.pow_eq_one, one_pow, inv_one,
      mul_one, hxn, hy]
  have ht1 : ‖t‖ = 1 := by
    have h := congrArg (fun z : ℂ => ‖z‖) htn
    simp only [norm_pow, norm_mul] at h
    rw [hχ1, hω'1, one_mul] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) hn.ne').mp h
  -- the exponent of the unramified twist
  have hq := one_lt_absNorm_real w.1
  have hlogq : Real.log (Ideal.absNorm w.1.asIdeal : ℝ) ≠ 0 :=
    (Real.log_pos hq).ne'
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℂ,
      s₀ = -Complex.log t / ((Real.log (Ideal.absNorm w.1.asIdeal : ℝ) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs₀t : Complex.exp (-s₀ * Real.log (Ideal.absNorm w.1.asIdeal : ℝ)) = t := by
    rw [hs₀, neg_div, neg_neg, div_mul_cancel₀ _ (by exact_mod_cast hlogq), Complex.exp_log ht0]
  have hs₀re : s₀.re = 0 := by
    rw [hs₀, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re, ht1, Real.log_one, neg_zero,
      zero_div]
  let η := HeckeCharacter.normPower E s₀
  have hηG : ∀ g, ((localTwistAtW v w r η g : ℂˣ) : ℂ) = t ^ degreeAtW v w hw r g := by
    intro g
    rw [← hs₀t]
    exact normPower_finiteLocalDeterminant_map v w hw r s₀ g
  have hσinv : ∀ g, localTwistAtW v w r η (entrywiseAut (sigmaV v σ) (r + 1) g) =
      localTwistAtW v w r η g := by
    intro g
    apply Units.ext
    rw [hηG, hηG, degreeAtW_entrywiseAut v w hw r σ g]
  exact twistedCusp_conclusion v w r σ v₁ v₂ μ φ χ P' η
    (hasUnitaryCentralCharacter_heckeDeterminantTwist r hU' η
      (norm_normPower_of_re_eq_zero hs₀re))
    (CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist σ hstab' η
      (HeckeCharacter.comap_normPower_algEquiv σ s₀))
    hsc1' hsc2' hI' hA' hP' A'' hσinv
    (isOpen_ker_of_degree _ hd _ t hηG)
    (hasCentralCharacterRep_twist_of_degree _ hdmul ϖ hϖ Z₀ (fun z hz => (hZ₀ z).mpr hz) hdiv
      _ hω' hωZ _ t hηG htn)
    (fun htw' => twistedDistribution_twist_ne_zero_of_degree μ _ hP' A''.toLinearMap _ hd _ t
      hηG φ hs hsum htw')

end Helpers

/-- **The central-character reduction.** The global trace-formula step with a fixed central
character at `w` follows from the same step without central character and without a condition
on orbital integrals. -/
def SigmaEllipticTwistedTraceCentralCharacterReductionStatement : Prop :=
  SigmaTwistedTraceGlobalizationStatement.{uF, uE, uR, uW} →
    SigmaEllipticTwistedTraceGlobalizationStatement.{uF, uE, uR, uW}

set_option maxHeartbeats 8000000 in
/-- `SigmaTwistedTraceGlobalizationStatement` implies
`SigmaEllipticTwistedTraceGlobalizationStatement`. -/
theorem sigmaEllipticTwistedTraceCentralCharacterReduction :
    SigmaEllipticTwistedTraceCentralCharacterReductionStatement.{uF, uE, uR, uW} := by
  intro hG F E _ _ _ _ _ _ _ σ l hcyc hinf v w hw v₁ v₂ v₃ h12 h13 h23 h1v h2v h3v
    hs1 hs2 hs3 r
  let : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  have : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  have := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
  intro σv χ hχ1 μ _ φ _ W _ _ τ hτ hirr hχ A htr
  -- the degree `d` of the determinant at `w`
  let e := tensorUniqueCompletion v w hw
  obtain ⟨he, he'⟩ := tensorUniqueCompletion_bicontinuous v w hw
  let eR : v.adicCompletion F ⊗[F] E ≃+* w.1.adicCompletion E := e.toRingEquiv
  have hq : 1 < (Ideal.absNorm w.1.asIdeal : ℝ) := one_lt_absNorm_real w.1
  let ord := (CompletionPadic.topologicalData w.1).ord
  have hord : ∀ x : w.1.adicCompletion E, x ≠ 0 →
      ‖x‖ = (Ideal.absNorm w.1.asIdeal : ℝ) ^ (-ord x) :=
    finiteCompletion_norm_eq_zpow w.1
  let d : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E) → ℤ := degreeAtW v w hw r
  have hd : IsLocallyConstant d := GeneralLinear.isLocallyConstant_detDegree hq ord hord eR he
  have hdmul : ∀ (z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)))
      (x : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)), d (z * x) = d z + d x :=
    fun z x => GeneralLinear.detDegree_mul hq ord hord eR _ _
  have hn : 0 < r + 1 := Nat.succ_pos r
  -- the uniformizer and its central scalar matrix
  let ϖK : (w.1.adicCompletion E)ˣ :=
    LocalFactor.PadicAbelian.uniformizerUnit (CompletionPadic.topologicalData w.1)
  have hϖK : ord (ϖK : w.1.adicCompletion E) = 1 := by
    have h1 := HeckeEulerProduct.norm_uniformizerUnit w.1
    rw [hord _ ϖK.ne_zero, ← zpow_neg_one] at h1
    have := zpow_right_injective₀ (lt_trans zero_lt_one hq) hq.ne' h1
    omega
  let ϖ : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) :=
    GeneralLinear.centralOfUnit eR ϖK
  have hϖ : d ϖ = ((r + 1 : ℕ) : ℤ) := by
    change GeneralLinear.detDegree ord eR (Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) _) = _
    rw [GeneralLinear.detDegree_scalar hq ord hord eR]
    change ((r + 1 : ℕ) : ℤ) * ord (eR (eR.symm (ϖK : w.1.adicCompletion E))) = _
    rw [RingEquiv.apply_symm_apply, hϖK, mul_one]
  -- the central elements of degree zero
  let Z₀ : Subgroup (Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) :=
    { carrier := {z | d z = 0}
      one_mem' := GeneralLinear.detDegree_one hq ord hord eR
      mul_mem' := fun {a b} ha hb => by
        change d ((a * b : Subgroup.center _) : GeneralLinear _ _) = 0
        rw [Subgroup.coe_mul, hdmul a b, show d a = 0 from ha, show d b = 0 from hb, add_zero]
      inv_mem' := fun {a} ha => by
        change d ((a⁻¹ : Subgroup.center _) : GeneralLinear _ _) = 0
        have h1 : d 1 = 0 := GeneralLinear.detDegree_one hq ord hord eR
        have h := hdmul a⁻¹ a
        rw [← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one, h1,
          show d a = 0 from ha, add_zero] at h
        exact h.symm }
  have hZ₀ : ∀ z ∈ Z₀, d z = 0 := fun z hz => hz
  have hZ₀c : IsCompact (Z₀ : Set (Subgroup.center (GeneralLinear (r + 1)
      (v.adicCompletion F ⊗[F] E)))) :=
    GeneralLinear.isCompact_detDegree_eq_zero hq ord hord eR hn he'
      (isCompact_norm_eq_one_units w.1)
  have : CompactSpace Z₀ := isCompact_iff_compactSpace.mp hZ₀c
  -- an open subgroup of the degree-zero centre on which `χ` is trivial and `φ` is invariant
  have : Nontrivial W := Langlands.Parabolic.nontrivial_of_isIrreducible hirr
  obtain ⟨U, hUZ, hfin, hχU, hφU⟩ := exists_averagingSubgroup d hd Z₀ (fun z => Iff.rfl) τ hτ.1
    hχ φ
  have : Finite (Z₀ ⧸ U.subgroupOf Z₀) := hfin
  have : (U.subgroupOf Z₀).Normal := center_subgroupOf_normal Z₀ U
  -- slices and the choice of a residue
  have hs0 := exists_finset_sliceTest d hd φ
  let s := hs0.choose
  have hs : φ = ∑ k ∈ s, sliceTest d hd k φ := hs0.choose_spec.2
  have hj0 := exists_twistedDistribution_centralFold_ne_zero μ d hd hdmul hn ϖ hϖ Z₀ U
    hZ₀ χ φ s hs τ hτ A.toLinearMap hχ htr
  let j := hj0.choose
  have hj := hj0.choose_spec.2
  -- the trace formula without central character
  have hGj := hG F E σ l hcyc hinf v w hw v₁ v₂ v₃ h12 h13 h23 h1v h2v h3v hs1 hs2 hs3 r μ
      (centralFold d hd (r + 1) (quotientRepresentatives Z₀ U) ϖ χ s j φ) W τ hτ hirr A hj
  have hdiv : ∀ z : Subgroup.center (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)),
      ((r + 1 : ℕ) : ℤ) ∣ d z := fun z =>
    ⟨_, GeneralLinear.detDegree_central hq ord hord eR hn z⟩
  exact conclusion_of_centralFold v w hw r σ v₁ v₂ μ φ χ hχ1 hd hdmul hdiv ϖ hϖ Z₀ U
    (fun z => Iff.rfl) hUZ hχU hφU s hs (j : ℤ) hGj


end Langlands.TraceFormula
