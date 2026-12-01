import Langlands.Automorphic.LocalSphericalSpectrumTransport
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceStatement
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre
import Langlands.Automorphic.DeterminantMultipleSpectrum
import Langlands.Automorphic.HeckeTwist.LocalSphericalSpectrum
import Langlands.Automorphic.Unramified.WeakBaseChangeCentralCharacter
import Langlands.Representation.Unramified.EigenvalueScaling
import Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison

/-!
# The σ-stable weak lift at one place: reduction to the split centre

`CuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre` is `CuspidalCyclicStableWeakLiftAtPlaceStatement`
with the additional hypothesis that the cusp `S` over `K` is trivial on its split centre, and
with the spherical clause stated for every spherical spectrum of the component of `D` at the
place. `cuspidalCyclicStableWeakLiftAtPlace_of_onSplitCentre` proves that it implies
`CuspidalCyclicStableWeakLiftAtPlaceStatement`: twist `S` and `D` by a unitary power of the
idelic norm so that the twist is trivial on the split centre, apply the split-centre version,
and twist the resulting `T` and `P` back by the norm pullback of the inverse character. See the
paired Markdown.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.Unramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

/-- **The σ-stable weak lift at one place, for cusps trivial on the split centre.** The
statement `CuspidalCyclicStableWeakLiftAtPlaceStatement` with the additional hypothesis
`CuspidalPairPoles.IsTrivialOnSplitCentre S`, and with clause 3 in the following form: if every
place `w` of `L` above `v` has ramification index one, then for every spherical spectrum `s` of
the component of `D` at `v` and every `w` above `v`, the component of `P` at `w` has the spherical
spectrum `s` raised to the residue degree of `w`. -/
def CuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l → l ≠ 1 →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ (r : ℕ), r ≠ 0 → ∀ (S : CuspidalOperatorRealization K r)
      (D : CuspidalSpectralPresentation.{u, uV} S),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      CuspidalPairPoles.IsTrivialOnSplitCentre S →
      (∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible) →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l →
      IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l →
      (D.localComponent v₁).IsSupercuspidal → (D.localComponent v₂).IsSupercuspidal →
    ∀ v : Langlands.Global.FinitePlace K,
    ∃ (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T ∧
      P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem ∧
      ((∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
        ∀ s : Eigenvalues (r + 1), (D.localComponent v).HasSphericalHeckeSpectrum s →
        ∀ w : FinitePlacesAbove L v,
          (P.localComponent w.1).HasSphericalHeckeSpectrum
            (s.power (w.1.asIdeal.inertiaDeg (𝓞 K)))) ∧
      (IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
        ∀ w : FinitePlacesAbove L v,
          Nonempty ((completionPlaceAboveRepresentation v w
            (P.localComponent w.1).representation).Equiv (D.localComponent v).representation)) ∧
      (∀ w : Langlands.Global.FinitePlace L,
        (P.localComponent w).IsIrreducible ∧ (P.localComponent w).IsAdmissible) ∧
      T.isoClass.IsGaloisStable σ ∧
      (∀ w₁ : FinitePlacesAbove L v₁, (P.localComponent w₁.1).IsSupercuspidal) ∧
      (∀ w₂ : FinitePlacesAbove L v₂, (P.localComponent w₂.1).IsSupercuspidal)

namespace LiftSplitCentre

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
  {S : CuspidalOperatorRealization F r}

/-- If `χ` is unramified at `v` and the component of `D` at `v` is irreducible and admissible
with spherical spectrum `s`, the component of the twist of `D` by `χ ∘ det` has the spectrum
`s` scaled by the value of `χ` at a uniformizer. -/
theorem hasSpectrum_heckeDeterminantTwist (D : CuspidalSpectralPresentation.{u, uV} S)
    (χ : HeckeCharacter F) (v : Langlands.Global.FinitePlace F) (hχ : χ.IsUnramifiedAt v)
    (hI : (D.localComponent v).IsIrreducible) (hA : (D.localComponent v).IsAdmissible)
    (s : Eigenvalues (r + 1)) (hs : (D.localComponent v).HasSphericalHeckeSpectrum s) :
    ((D.heckeDeterminantTwist χ).localComponent v).HasSphericalHeckeSpectrum
      (Eigenvalues.scale (χ.finiteUniformizerValue v) s) := by
  let A := D.localComponent v
  exact StableWeakLiftGluing.hasSpectrum_of_local_equiv (D.heckeDeterminantTwistLocalComponentEquiv χ v).symm
    ((A.heckeDeterminantTwist_isIrreducible_iff χ).mpr hI)
    ((A.heckeDeterminantTwist_isAdmissible_iff χ).mpr hA)
    _ (A.hasSphericalHeckeSpectrum_heckeDeterminantTwist χ
      (fun g hg => χ.finiteLocalDeterminant_eq_one_of_isUnramifiedAt (r + 1) v hχ g hg) s hs)

/-- The component of the twisted presentation is the algebraic twist of the original component
by `χ_v ∘ det`. -/
def localTwistEquiv (D : CuspidalSpectralPresentation.{u, uV} S) (χ : HeckeCharacter F)
    (v : Langlands.Global.FinitePlace F) :
    ((D.heckeDeterminantTwist χ).localComponent v).representation.Equiv
      (Langlands.twist (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom
        (D.localComponent v).representation) :=
  (D.heckeDeterminantTwistLocalComponentEquiv χ v).trans
    ((D.localComponent v).heckeDeterminantTwistRepresentationEquiv χ).symm

section Completion

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- An equivalence of representations of `GL_n(L_w)` is an equivalence of their pullbacks to
`GL_n(K_v)` along the completed embedding `K_v → L_w`. -/
def completionPlaceAboveEquivOfEquiv {n : ℕ} (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v) {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) V}
    {τ : Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) W} (φ : ρ.Equiv τ) :
    (completionPlaceAboveRepresentation v w ρ).Equiv
      (completionPlaceAboveRepresentation v w τ) :=
  haveI := w.2
  Representation.Equiv.mk φ.toLinearEquiv fun g =>
    φ.toIntertwiningMap.isIntertwining'
      (Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w.1) g)

/-- At a place `w` above `v` with bijective completed embedding `K_v → L_w`, the local norm of
the image of `x ∈ K_v` is `x`. -/
theorem localNorm_completionMap_of_bijective (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v)
    (hw : Function.Bijective (FiniteExtension.completionMap v w.1)) (x : v.adicCompletion K) :
    haveI := w.2
    FiniteExtension.localNorm v w.1 (FiniteExtension.completionMap v w.1 x) = x := by
  have := w.2
  have h1 : Module.finrank (v.adicCompletion K) (w.1.adicCompletion L) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr hw
  rw [FiniteExtension.localNorm_algebraMap, h1, pow_one]

/-- At a place `w` above `v` with bijective completed embedding, the pullback to `GL_n(K_v)` of
the twist of a representation of `GL_n(L_w)` by the component of `(χ ∘ N) ∘ det` at `w` is the
twist of the pullback by the component of `χ ∘ det` at `v`. -/
theorem completionPlaceAbove_twist_normComp {r : ℕ} (χ : HeckeCharacter K)
    (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v)
    (hw : Function.Bijective (FiniteExtension.completionMap v w.1)) {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (r + 1) (w.1.adicCompletion L)) V) :
    completionPlaceAboveRepresentation v w
        (Langlands.twist ((χ.normComp (L := L)).finiteLocalDeterminant (r + 1) w.1).toMonoidHom
          ρ) =
      Langlands.twist (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom
        (completionPlaceAboveRepresentation v w ρ) := by
  have := w.2
  unfold completionPlaceAboveRepresentation
  rw [Langlands.twist_comp]
  congr 1
  apply MonoidHom.ext
  intro g
  change (χ.normComp (L := L)).finiteLocalDeterminant (r + 1) w.1
      (Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w.1) g) =
    χ.finiteLocalDeterminant (r + 1) v g
  rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
    HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
    HeckeCharacter.normComp_finiteComponent χ v w]
  congr 1
  apply Units.ext
  rw [FiniteExtension.localUnitNorm_val]
  change FiniteExtension.localNorm v w.1
      ((FiniteExtension.completionMap v w.1).mapMatrix
        (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (v.adicCompletion K))).det = _
  rw [← RingHom.map_det, localNorm_completionMap_of_bijective v w hw]
  rfl

end Completion

/-- The norm power with exponent `-s` is the inverse of the norm power with exponent `s`. -/
theorem normPower_neg (F : Type*) [Field F] [NumberField F] (s : ℂ) :
    HeckeCharacter.normPower F (-s) = (HeckeCharacter.normPower F s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← HeckeCharacter.normPower_add, neg_add_cancel, HeckeCharacter.normPower_zero]

section Untwist

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] {r : ℕ}
  {S : CuspidalOperatorRealization K r} (D : CuspidalSpectralPresentation.{u, uV} S)
  {T : CuspidalOperatorRealization L r} (P : CuspidalSpectralPresentation.{u, uW} T)
  (χ : HeckeCharacter K)

omit [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] in
/-- At a place `w` of ramification index one above a place `p` at which `χ` is unramified,
scaling by `χ` at `p`, raising to the residue degree of `w` and scaling by `(χ⁻¹ ∘ N)` at `w`
returns the power of the original spectrum. -/
theorem scale_normComp_inv_power (hχ : χ.IsUnramifiedAt p) (w : FinitePlacesAbove L p)
    (he : w.1.asIdeal.ramificationIdx (𝓞 K) = 1) (s : Eigenvalues (r + 1)) :
    Eigenvalues.scale (((χ⁻¹).normComp (L := L)).finiteUniformizerValue w.1)
        ((Eigenvalues.scale (χ.finiteUniformizerValue p) s).power
          (w.1.asIdeal.inertiaDeg (𝓞 K))) =
      s.power (w.1.asIdeal.inertiaDeg (𝓞 K)) := by
  have hχinv : (χ⁻¹).IsUnramifiedAt p := fun a ha => by
    change (χ.finiteComponent p a)⁻¹ = 1
    rw [hχ a ha, inv_one]
  rw [Eigenvalues.power_scale, Eigenvalues.scale_scale,
    HeckeCharacter.normComp_finiteUniformizerValue (χ⁻¹) p w he hχinv]
  have h1 : (χ⁻¹).finiteUniformizerValue p ^ w.1.asIdeal.inertiaDeg (𝓞 K) *
      χ.finiteUniformizerValue p ^ w.1.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    rw [← mul_pow]
    change ((χ.finiteUniformizerValue p)⁻¹ * χ.finiteUniformizerValue p) ^ _ = 1
    rw [inv_mul_cancel, one_pow]
  rw [h1, Eigenvalues.scale_one]

/-- Untwisting arithmetic weak base change: if `P` is an arithmetic weak base change of the
twist of `D` by an everywhere unramified `χ`, then the twist of `P` by `χ⁻¹ ∘ N` is an
arithmetic weak base change of `D`. -/
theorem isArithmeticWeakBaseChangeOf_untwist (hχ : ∀ p, χ.IsUnramifiedAt p)
    (h : P.spectralSystem.IsArithmeticWeakBaseChangeOf (D.heckeDeterminantTwist χ).spectralSystem) :
    (P.heckeDeterminantTwist ((χ⁻¹).normComp (L := L))).spectralSystem.IsArithmeticWeakBaseChangeOf
      D.spectralSystem := by
  filter_upwards [h, D.exceptional.eventually_cofinite_notMem,
    SpectralSystem.eventually_avoidsAbove (F := K)
      (P.heckeDeterminantTwist ((χ⁻¹).normComp (L := L))).exceptional]
    with p hp hDp hPp
  obtain ⟨hD'p, hP'p, he, hpower⟩ := hp
  refine ⟨hDp, hPp, he, fun w => ?_⟩
  change Eigenvalues.scale (((χ⁻¹).normComp (L := L)).finiteUniformizerValue w.1)
      (P.spectralSystem.eigenvalues w.1 (hP'p w)) = _
  rw [hpower w]
  exact scale_normComp_inv_power χ (hχ p) w (he w) _

/-- Untwisting the spherical clause at an unramified place `v`. -/
theorem hasSpectrum_untwist (hχ : ∀ p, χ.IsUnramifiedAt p) (v : Langlands.Global.FinitePlace K)
    (hDv : (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible)
    (hPv : ∀ w : FinitePlacesAbove L v,
      (P.localComponent w.1).IsIrreducible ∧ (P.localComponent w.1).IsAdmissible)
    (hram : ∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    (h : ∀ s : Eigenvalues (r + 1),
      ((D.heckeDeterminantTwist χ).localComponent v).HasSphericalHeckeSpectrum s →
      ∀ w : FinitePlacesAbove L v,
        (P.localComponent w.1).HasSphericalHeckeSpectrum (s.power (w.1.asIdeal.inertiaDeg (𝓞 K))))
    (s : Eigenvalues (r + 1)) (hs : (D.localComponent v).HasSphericalHeckeSpectrum s)
    (w : FinitePlacesAbove L v) :
    ((P.heckeDeterminantTwist ((χ⁻¹).normComp (L := L))).localComponent w.1).HasSphericalHeckeSpectrum
      (s.power (w.1.asIdeal.inertiaDeg (𝓞 K))) := by
  have hν : ((χ⁻¹).normComp (L := L)).IsUnramifiedAt w.1 := fun a ha => by
    rw [HeckeCharacter.normComp_finiteComponent (χ⁻¹) v w]
    change (χ.finiteComponent v (FiniteExtension.localUnitNorm v w.1 a))⁻¹ = 1
    rw [hχ v _ (FiniteExtension.localUnitNorm_integral v w.1 ha), inv_one]
  have hsD' := hasSpectrum_heckeDeterminantTwist D χ v (hχ v) hDv.1 hDv.2 s hs
  have hPw := hasSpectrum_heckeDeterminantTwist P ((χ⁻¹).normComp (L := L)) w.1 hν
    (hPv w).1 (hPv w).2 _ (h _ hsD' w)
  rwa [scale_normComp_inv_power χ (hχ v) w (hram w)] at hPw

/-- Untwisting the isomorphism of components at a place `v` above which the completed
embeddings are bijective. -/
theorem completionPlaceAbove_untwist (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v) (hw : Function.Bijective (FiniteExtension.completionMap v w.1))
    (h : Nonempty ((completionPlaceAboveRepresentation v w (P.localComponent w.1).representation).Equiv
      ((D.heckeDeterminantTwist χ).localComponent v).representation)) :
    Nonempty ((completionPlaceAboveRepresentation v w
      ((P.heckeDeterminantTwist ((χ⁻¹).normComp (L := L))).localComponent w.1).representation).Equiv
        (D.localComponent v).representation) := by
  obtain ⟨e'⟩ := h
  have e1 := completionPlaceAboveEquivOfEquiv v w (localTwistEquiv P ((χ⁻¹).normComp (L := L)) w.1)
  rw [completionPlaceAbove_twist_normComp (χ⁻¹) v w hw] at e1
  have e2 := Langlands.twistEquiv ((χ⁻¹).finiteLocalDeterminant (r + 1) v).toMonoidHom e'
  have e3 := Langlands.twistEquiv ((χ⁻¹).finiteLocalDeterminant (r + 1) v).toMonoidHom
    (localTwistEquiv D χ v)
  have hinv : ((χ⁻¹).finiteLocalDeterminant (r + 1) v).toMonoidHom =
      (χ.finiteLocalDeterminant (r + 1) v).toMonoidHom⁻¹ := by
    apply MonoidHom.ext
    intro g
    change (χ⁻¹).finiteLocalDeterminant (r + 1) v g = (χ.finiteLocalDeterminant (r + 1) v g)⁻¹
    rw [HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
      HeckeCharacter.finiteLocalDeterminant_eq_finiteComponent_det,
      HeckeCharacter.finiteComponent_inv]
    rfl
  rw [hinv, Langlands.twist_inv_twist] at e3
  exact ⟨e1.trans (e2.trans e3)⟩

omit [CompactSpace (AdeleQuotient K)] in
/-- Twisting by the inverse of a unitary character preserves unitary central characters. -/
theorem hasUnitaryCentralCharacter_twist_inv (χ : HeckeCharacter L)
    (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1)
    (hT : ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T) :
    ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter
      (T.heckeDeterminantTwist χ⁻¹) := by
  obtain ⟨ω, hωu, hω⟩ := hT
  refine ⟨χ⁻¹ ^ (r + 1) * ω, norm_inv_pow_mul_apply χ ω hχ hωu (r + 1), ?_⟩
  change (T.realization.heckeDeterminantTwist _).toFiniteRealization.HasCentralCharacter _
  rw [OperatorRealization.toFiniteRealization_heckeDeterminantTwist]
  exact T.realization.toFiniteRealization.heckeDeterminantTwist_hasCentralCharacter _ ω hω

end Untwist

end LiftSplitCentre

/-- The split-centre version implies the σ-stable weak lift at one place. -/
def CuspidalCyclicStableWeakLiftAtPlaceSplitCentreReductionStatement : Prop :=
  CuspidalCyclicStableWeakLiftAtPlaceOnSplitCentre.{u, uV, uW} →
    CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}

open LiftSplitCentre in
/-- Proof of `CuspidalCyclicStableWeakLiftAtPlaceSplitCentreReductionStatement`: twist `S` and
`D` by a unitary norm power `χ` to the split centre, apply the split-centre version, and twist
the lift by the norm pullback of `χ⁻¹`. -/
theorem cuspidalCyclicStableWeakLiftAtPlace_of_onSplitCentre :
    CuspidalCyclicStableWeakLiftAtPlaceSplitCentreReductionStatement.{u, uV, uW} := by
  intro H K L _ _ _ _ _ _ _ σ l hσ hl hinf r hr S D hS hDIA v₁ v₂ h12 hs₁ hs₂ hsc₁ hsc₂ v
  obtain ⟨t, -, hsplit⟩ := cuspidalUnitaryNormPowerTwist K r S hS
  have hχL : (HeckeCharacter.normPower K ((t : ℂ) * Complex.I)).normComp (L := L) =
      HeckeCharacter.normPower L ((t : ℂ) * Complex.I) :=
    normComp_normPower _
  have hχur : ∀ p, (HeckeCharacter.normPower K ((t : ℂ) * Complex.I)).IsUnramifiedAt p :=
    fun p => HeckeCharacter.normPower_isUnramifiedAt K _ p
  generalize HeckeCharacter.normPower K ((t : ℂ) * Complex.I) = χ at hsplit hχL hχur
  have hS' := cuspidalSplitCentreUnitaryCentralCharacter K r _ hsplit
  have hD'IA : ∀ p, ((D.heckeDeterminantTwist χ).localComponent p).IsIrreducible ∧
      ((D.heckeDeterminantTwist χ).localComponent p).IsAdmissible :=
    fun p => ⟨(D.heckeDeterminantTwist_localComponent_isIrreducible_iff χ p).mpr (hDIA p).1,
      (D.heckeDeterminantTwist_localComponent_isAdmissible_iff χ p).mpr (hDIA p).2⟩
  have hsc₁' := heckeDeterminantTwistSupercuspidal K S D χ v₁ hsc₁
  have hsc₂' := heckeDeterminantTwistSupercuspidal K S D χ v₂ hsc₂
  obtain ⟨T', P', hT', hW', h3', h4', h5', h6', h7₁', h7₂'⟩ :=
    H K L σ l hσ hl hinf r hr _ (D.heckeDeterminantTwist χ) hS' hsplit hD'IA v₁ v₂ h12 hs₁ hs₂
      hsc₁' hsc₂' v
  have hν : (χ⁻¹).normComp (L := L) = HeckeCharacter.normPower L (-((t : ℂ) * Complex.I)) := by
    change (χ.normComp (L := L))⁻¹ = _
    rw [hχL, normPower_neg]
  refine ⟨T'.heckeDeterminantTwist ((χ⁻¹).normComp (L := L)),
    P'.heckeDeterminantTwist ((χ⁻¹).normComp (L := L)), ?_,
    isArithmeticWeakBaseChangeOf_untwist D P' χ hχur hW',
    fun hv hram w => hasSpectrum_untwist D P' χ hχur v (hDIA v) (fun w => h5' w.1) hram
      (h3' hram) _ (D.hasSpectrum v hv) w,
    fun hsplitv w => completionPlaceAbove_untwist D P' χ v w
      (completionMap_bijective_of_cyclicShiftSplit v σ l hsplitv w) (h4' hsplitv w),
    fun w => ⟨(P'.heckeDeterminantTwist_localComponent_isIrreducible_iff _ w).mpr (h5' w).1,
      (P'.heckeDeterminantTwist_localComponent_isAdmissible_iff _ w).mpr (h5' w).2⟩,
    ?_,
    fun w₁ => heckeDeterminantTwistSupercuspidal L T' P' _ w₁.1 (h7₁' w₁),
    fun w₂ => heckeDeterminantTwistSupercuspidal L T' P' _ w₂.1 (h7₂' w₂)⟩
  · have hχLu : ∀ x, ‖((χ.normComp (L := L)) x : ℂ)‖ = 1 := by
      rw [hχL]
      exact NormPowerTwist.norm_normPower_ofReal_mul_I t
    rw [normComp_inv]
    exact hasUnitaryCentralCharacter_twist_inv _ hχLu hT'
  · rw [hν]
    exact CuspidalOperatorRealization.isGaloisStable_heckeDeterminantTwist_normPower h6' _

end Langlands.TraceFormula
