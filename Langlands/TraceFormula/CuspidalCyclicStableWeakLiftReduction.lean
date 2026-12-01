import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReductionStatement
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement
import Langlands.Global.FiniteAdelicGL.TensorEquiv
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Global.AdelicFunctoriality.Inclusion

/-!
# Gluing the place-by-place σ-stable weak lifts

This module proves `CuspidalCyclicStableWeakLiftReductionStatement`. The statement
`CuspidalCyclicStableWeakLiftAtPlaceStatement` gives, for each finite place `v`, a σ-stable weak
lift with the local properties at `v`. Euler constituent recovery identifies all of these lifts
with one cuspidal class, and a change of the reference vectors of one presentation at finitely
many places removes the good places from its exceptional set. See the paired Markdown.
-/

noncomputable section

open scoped Classical

universe u uV uW

open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.FiniteAdelicGL Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.Unramified
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

namespace StableWeakLiftGluing

variable {F : Type u} [Field F] [NumberField F]

/-- The full set of normalized spherical Hecke equations transfers along an equivalence of
irreducible admissible local realizations. -/
theorem hasSpectrum_of_local_equiv {r : ℕ} {v : Langlands.Global.FinitePlace F}
    {A B : LocalRealization F (r + 1) v} (e : A.representation.Equiv B.representation)
    (hI : A.IsIrreducible) (hA : A.IsAdmissible) (s : Eigenvalues (r + 1))
    (h : A.HasSphericalHeckeSpectrum s) : B.HasSphericalHeckeSpectrum s := by
  let A' := A.padicObject hI hA
  let B' := B.padicObject ((isIrreducible_iff_of_equiv e).mp hI)
    ((isAdmissible_iff_of_equiv e).mp hA)
  exact (hasSphericalHeckeSpectrum_iff_of_equiv (CompletionPadic.padicField v)
    (A := A') (B := B') e s).mp h

variable [CompactSpace (AdeleQuotient F)]
variable {r : ℕ} {S : CuspidalOperatorRealization F r}

/-- At a place where the local component of a presentation has a spherical spectrum, the
local factor has a nonzero vector fixed by the integral subgroup. -/
theorem exists_integralFixed_factor (P : CuspidalSpectralPresentation.{u, uW} S)
    (v : Langlands.Global.FinitePlace F) {s : Eigenvalues (r + 1)}
    (h : (P.localComponent v).HasSphericalHeckeSpectrum s) :
    ∃ x : P.localFactor v, x ≠ 0 ∧
      ∀ g ∈ localIntegral F (r + 1) v, (P.localFactor v).representation g x = x := by
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp h.1
  change y ∈ fixedVectors (P.localComponent v).representation
    (Correspondence.sphericalSubgroup (CompletionPadic.padicField v) r) at hy
  rw [← localIntegral_eq_sphericalSubgroup F v r] at hy
  let q : (P.localFactor v).representation.Equiv (P.localComponent v).representation :=
    P.presentation.localComponentEquiv P.finiteSlice.nonzero v
  refine ⟨q.symm y, ?_, ?_⟩
  · intro h0
    apply hy0
    have h1 := congrArg q h0
    rwa [Representation.Equiv.apply_symm_apply, map_zero] at h1
  · intro g hg
    have hfix : (P.localComponent v).representation g y = y := hy ⟨g, hg⟩
    have hq : q.symm ((P.localComponent v).representation g y) =
        (P.localFactor v).representation g (q.symm y) :=
      LinearMap.congr_fun (q.symm.isIntertwining' g) y
    exact hq.symm.trans (congrArg (fun z => q.symm z) hfix)

/-- The chosen integral-fixed vector of the factor at a place with a spherical spectrum. -/
def integralFixedFactor (P : CuspidalSpectralPresentation.{u, uW} S) (v : Langlands.Global.FinitePlace F)
    {s : Eigenvalues (r + 1)} (h : (P.localComponent v).HasSphericalHeckeSpectrum s) :
    P.localFactor v :=
  Classical.choose (exists_integralFixed_factor P v h)

section Reduce

variable (P : CuspidalSpectralPresentation.{u, uW} S) (U : Finset (Langlands.Global.FinitePlace F))
  (s : ∀ v ∉ U, Eigenvalues (r + 1))
  (hs : ∀ v (hv : v ∉ U), (P.localComponent v).HasSphericalHeckeSpectrum (s v hv))

/-- New reference vectors: an integral-fixed vector at the tensor-exceptional places outside
`U`, the old reference vector elsewhere. -/
def reducedReference (v : Langlands.Global.FinitePlace F) : P.localFactor v :=
  if hv : v ∈ P.tensorExceptional ∧ v ∉ U then integralFixedFactor P v (hs v hv.2)
  else P.reference v

theorem reducedReference_fixed :
    ∀ v ∉ P.tensorExceptional ∩ U, ∀ g ∈ localIntegral F (r + 1) v,
      (P.localFactor v).representation g (reducedReference P U s hs v) =
        reducedReference P U s hs v := by
  intro v hv g hg
  unfold reducedReference
  split_ifs with h
  · exact (Classical.choose_spec (exists_integralFixed_factor P v (hs v h.2))).2 g hg
  · have hvE : v ∉ P.tensorExceptional := by
      intro hE
      exact h ⟨hE, fun hU => hv (Finset.mem_inter.mpr ⟨hE, hU⟩)⟩
    exact P.reference_fixed v hvE g hg

theorem reducedReference_ne_zero :
    ∀ v ∉ P.tensorExceptional ∩ U, reducedReference P U s hs v ≠ 0 := by
  intro v hv
  unfold reducedReference
  split_ifs with h
  · exact (Classical.choose_spec (exists_integralFixed_factor P v (hs v h.2))).1
  · have hvE : v ∉ P.tensorExceptional := by
      intro hE
      exact h ⟨hE, fun hU => hv (Finset.mem_inter.mpr ⟨hE, hU⟩)⟩
    exact P.presentation.reference_nonzero v hvE

theorem reducedReference_eventually :
    ∀ᶠ v in Filter.cofinite, reducedReference P U s hs v = P.reference v := by
  refine Filter.eventually_cofinite.mpr
    ((P.tensorExceptional : Set (Langlands.Global.FinitePlace F)).toFinite.subset ?_)
  intro v hv
  by_contra hE
  apply hv
  unfold reducedReference
  rw [dite_eq_right (fun h => hE h.1)]

/-- The same finite slice, with the new references and the tensor-exceptional set cut down
to `U`. -/
def reducedTensorPresentation :
    FiniteTensorPresentation F (r + 1) (fun v => (P.localFactor v).representation)
      (P.tensorExceptional ∩ U) (reducedReference P U s hs) (reducedReference_fixed P U s hs)
      P.finiteSlice.subspace :=
  ⟨reducedReference_ne_zero P U s hs,
    (tensorEquivOver F (r + 1) (fun v => (P.localFactor v).representation)
      (fun v => (P.localFactor v).representation) (P.tensorExceptional ∩ U) P.tensorExceptional
      (reducedReference P U s hs) P.reference (reducedReference_fixed P U s hs)
      P.reference_fixed (fun _ => Representation.Equiv.refl _)
      (reducedReference_eventually P U s hs)).trans P.presentation.equiv⟩

/-- The local components of the old and the new tensor presentation are equivalent. -/
def reducedLocalComponentEquiv (v : Langlands.Global.FinitePlace F) :
    (P.localComponent v).representation.Equiv
      ((reducedTensorPresentation P U s hs).localComponent P.finiteSlice.nonzero v).representation :=
  (P.presentation.localComponentEquiv P.finiteSlice.nonzero v).symm.trans
    ((reducedTensorPresentation P U s hs).localComponentEquiv P.finiteSlice.nonzero v)

variable (hIA : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)

/-- A presentation of the same realization with exceptional set `U` and spectra `s`. -/
def reduced : CuspidalSpectralPresentation.{u, uW} S where
  finiteSlice := P.finiteSlice
  localFactor := P.localFactor
  tensorExceptional := P.tensorExceptional ∩ U
  reference := reducedReference P U s hs
  reference_fixed := reducedReference_fixed P U s hs
  presentation := reducedTensorPresentation P U s hs
  exceptional := U
  unramified :=
    { exceptional_subset := Finset.inter_subset_right
      irreducible := fun v _ => (P.presentation.localComponent_isIrreducible_iff
        P.finiteSlice.nonzero v).mp (hIA v).1
      admissible := fun v _ => (P.presentation.localComponent_isAdmissible_iff
        P.finiteSlice.nonzero v).mp (hIA v).2
      eigenvalues := s
      hasSpectrum := fun v hv => hasSpectrum_of_local_equiv
        (reducedLocalComponentEquiv P U s hs v) (hIA v).1 (hIA v).2 _ (hs v hv) }

theorem reduced_exceptional : (reduced P U s hs hIA).spectralSystem.exceptional = U := rfl

theorem reduced_eigenvalues (v : Langlands.Global.FinitePlace F) (hv : v ∉ U) :
    (reduced P U s hs hIA).spectralSystem.eigenvalues v hv = s v hv := rfl

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
theorem nonempty_reduced_localComponent_equiv (v : Langlands.Global.FinitePlace F) :
    Nonempty ((P.localComponent v).representation.Equiv
      ((reduced P U s hs hIA).localComponent v).representation) := by
  dsimp only [CuspidalSpectralPresentation.localComponent, reduced]
  exact ⟨reducedLocalComponentEquiv P U s hs v⟩

/-- **Change of exceptional set.** A presentation whose finite local components are irreducible
and admissible, and whose local components outside a finite set `U` have the spherical spectra
`s`, can be replaced by a presentation of the same realization with exceptional set `U`,
spectra `s` and equivalent local components. -/
theorem exists_presentation_exceptional_eq (hs : ∀ v (hv : v ∉ U),
      (P.localComponent v).HasSphericalHeckeSpectrum (s v hv))
    (hIA : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible) :
    ∃ Q : CuspidalSpectralPresentation.{u, uW} S,
      Q.spectralSystem.exceptional = U ∧
      (∀ v (hv : v ∉ Q.spectralSystem.exceptional) (hv' : v ∉ U),
        Q.spectralSystem.eigenvalues v hv = s v hv') ∧
      ∀ v, Nonempty ((P.localComponent v).representation.Equiv
        (Q.localComponent v).representation) :=
  ⟨reduced P U s hs hIA, rfl, fun _ _ _ => rfl, nonempty_reduced_localComponent_equiv P U s hs hIA⟩

end Reduce

section Comparison

/-- Two presentations of equivalent cuspidal realizations have equivalent local components at
every place where both are irreducible. -/
theorem nonempty_localComponent_equiv_of_isoClass_eq {T T' : CuspidalOperatorRealization F r}
    (h : T.isoClass = T'.isoClass) (P : CuspidalSpectralPresentation.{u, uW} T)
    (Q : CuspidalSpectralPresentation.{u, uW} T') (w : Langlands.Global.FinitePlace F)
    (hP : (P.localComponent w).IsIrreducible) (hQ : (Q.localComponent w).IsIrreducible) :
    Nonempty ((P.localComponent w).representation.Equiv (Q.localComponent w).representation) := by
  obtain ⟨e⟩ := (CuspidalOperatorRealization.isoClass_eq_iff (S := T) (T := T')).mp h
  obtain ⟨e₁⟩ := (((P.transport e).localComponent w).isoClass_eq_iff (P.localComponent w)).mp
    (P.transport_localComponent_isoClass e w)
  have hP' : ((P.transport e).localComponent w).IsIrreducible :=
    (isIrreducible_iff_of_equiv e₁.symm).mp hP
  obtain ⟨e₂⟩ := (P.transport e).nonempty_localComponent_equiv Q w hP' hQ
  exact ⟨e₁.symm.trans e₂⟩

end Comparison

/-- Under Euler constituent recovery over `L`, two presentations whose spectral systems are
both arithmetic weak base changes of the same presentation over `K` present the same cuspidal
class. -/
theorem isoClass_eq_of_common_weakBaseChange
    {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)] {r : ℕ}
    (hrec : Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, uW})
    {S : CuspidalOperatorRealization K r} {T T' : CuspidalOperatorRealization L r}
    (D : CuspidalSpectralPresentation.{u, uV} S)
    (P : CuspidalSpectralPresentation.{u, uW} T) (Q : CuspidalSpectralPresentation.{u, uW} T')
    (hP : P.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem)
    (hQ : Q.spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem) :
    T.isoClass = T'.isoClass := by
  apply PositiveRankCuspidalClass.ofFixedRank_injective r
  refine HeckeIsolation.eq_of_sameEulerPolynomials (hrec L)
    (s₀ := P.spectralSystem) (s₁ := Q.spectralSystem) ⟨T, P, rfl, rfl⟩ ⟨T', Q, rfl, rfl⟩ ?_
  filter_upwards [Langlands.Global.AdelicFunctoriality.tendsto_under_cofinite.eventually hP,
    Langlands.Global.AdelicFunctoriality.tendsto_under_cofinite.eventually hQ] with w hw hw'
  intro _ _
  let q : FinitePlacesAbove L (w.under (𝓞 K)) := ⟨w, liesOver_under w⟩
  obtain ⟨_, _, _, hP'⟩ := hw
  obtain ⟨_, _, _, hQ'⟩ := hw'
  exact congrArg Langlands.Unramified.Eigenvalues.eulerPolynomial ((hP' q).trans (hQ' q).symm)

/-- An equivalence of representations of `GL_n(L_w)` is an equivalence of their pullbacks to
`GL_n(K_v)` along the completed embedding `K_v → L_w`. -/
def completionPlaceAboveEquiv {K L : Type u} [Field K] [Field L] [NumberField K]
    [NumberField L] [Algebra K L] {n : ℕ} (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v) {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) V}
    {τ : Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) W} (φ : ρ.Equiv τ) :
    (completionPlaceAboveRepresentation v w ρ).Equiv
      (completionPlaceAboveRepresentation v w τ) :=
  haveI := w.2
  Representation.Equiv.mk φ.toLinearEquiv fun g =>
    φ.toIntertwiningMap.isIntertwining'
      (Matrix.GeneralLinearGroup.map (FiniteExtension.completionMap v w.1) g)

end StableWeakLiftGluing

set_option maxHeartbeats 4000000 in
open StableWeakLiftGluing in
/-- **Gluing the place-by-place lifts.** Euler constituent recovery for cuspidal
representations of general linear groups over number fields, together with the σ-stable weak
lift at each single finite place, gives the σ-stable weak lift with two split supercuspidal
places. -/
theorem cuspidalCyclicStableWeakLiftReduction :
    CuspidalCyclicStableWeakLiftReductionStatement.{u, uV, uW} := by
  intro hrec hat K L _ _ _ _ _ _ _ σ l hσ hl hinf r hr S D hS hDIA v₁ v₂ hv₁₂ hsplit₁ hsplit₂
    hsc₁ hsc₂
  choose T P hTu hPw hPsph hPsplit hPIA hTσ hP₁ hP₂ using
    hat K L σ l hσ hl hinf r hr S D hS hDIA v₁ v₂ hv₁₂ hsplit₁ hsplit₂ hsc₁ hsc₂
  -- All the lifts present one cuspidal class, so their local components agree.
  have hcls : ∀ v, (T v).isoClass = (T v₁).isoClass := fun v =>
    isoClass_eq_of_common_weakBaseChange hrec D (P v) (P v₁) (hPw v) (hPw v₁)
  have hloc : ∀ v (w : Langlands.Global.FinitePlace L),
      Nonempty (((P v).localComponent w).representation.Equiv
        ((P v₁).localComponent w).representation) := fun v w =>
    nonempty_localComponent_equiv_of_isoClass_eq (hcls v) (P v) (P v₁) w
      (hPIA v w).1 (hPIA v₁ w).1
  -- The places of `K` at which clause 3 makes a claim.
  obtain ⟨G, hG⟩ : ∃ G : Langlands.Global.FinitePlace K → Prop, ∀ v, G v ↔
      ∃ _ : v ∉ D.spectralSystem.exceptional,
        ∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1 := ⟨_, fun _ => Iff.rfl⟩
  -- The new exceptional set: exceptional places of `P v₁` lying over no such place.
  obtain ⟨U, hU⟩ : ∃ U : Finset (Langlands.Global.FinitePlace L), ∀ w,
      w ∈ U ↔ w ∈ (P v₁).exceptional ∧ ¬ G (w.under (𝓞 K)) :=
    ⟨(P v₁).exceptional.filter fun w => ¬ G (w.under (𝓞 K)), fun _ => Finset.mem_filter⟩
  have hnotU : ∀ v, G v → ∀ w : FinitePlacesAbove L v, w.1 ∉ U := by
    intro v hg w hw
    have h := finitePlacesAbove_under v w
    exact ((hU w.1).mp hw).2 ((congrArg G h).mpr hg)
  have hex : ∀ w, w ∉ U → ¬ G (w.under (𝓞 K)) → w ∉ (P v₁).spectralSystem.exceptional :=
    fun w hw hg hE => hw ((hU w).mpr ⟨hE, hg⟩)
  -- The new spectra.
  obtain ⟨s, hs₁, hs₂⟩ : ∃ s : ∀ w ∉ U, Eigenvalues (r + 1),
      (∀ w (hw : w ∉ U) (hg : G (w.under (𝓞 K))),
        s w hw = (D.spectralSystem.eigenvalues _ ((hG _).mp hg).1).power
          (w.asIdeal.inertiaDeg (𝓞 K))) ∧
      (∀ w (hw : w ∉ U) (hg : ¬ G (w.under (𝓞 K))),
        s w hw = (P v₁).spectralSystem.eigenvalues w (hex w hw hg)) :=
    ⟨fun w hw => if hg : G (w.under (𝓞 K)) then
        (D.spectralSystem.eigenvalues _ ((hG _).mp hg).1).power (w.asIdeal.inertiaDeg (𝓞 K))
      else (P v₁).spectralSystem.eigenvalues w (hex w hw hg),
      fun _ _ hg => dite_eq_left hg, fun _ _ hg => dite_eq_right hg⟩
  have hs : ∀ w (hw : w ∉ U),
      ((P v₁).localComponent w).HasSphericalHeckeSpectrum (s w hw) := by
    intro w hw
    by_cases hg : G (w.under (𝓞 K))
    · rw [hs₁ w hw hg]
      obtain ⟨e⟩ := hloc (w.under (𝓞 K)) w
      exact hasSpectrum_of_local_equiv e (hPIA _ w).1 (hPIA _ w).2 _
        (hPsph (w.under (𝓞 K)) ((hG _).mp hg).1 ((hG _).mp hg).2 ⟨w, liesOver_under w⟩)
    · rw [hs₂ w hw hg]
      exact (P v₁).hasSpectrum w (hex w hw hg)
  -- The glued presentation.
  obtain ⟨Q, hQexc, hQeig, hQ⟩ :=
    exists_presentation_exceptional_eq (P v₁) U s hs (hPIA v₁)
  have h3 : ∀ (v : Langlands.Global.FinitePlace K) (hv : v ∉ D.spectralSystem.exceptional),
      (∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
      ∃ hw : ∀ w : FinitePlacesAbove L v, w.1 ∉ Q.spectralSystem.exceptional,
        ∀ w : FinitePlacesAbove L v, Q.spectralSystem.eigenvalues w.1 (hw w) =
          (D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K)) := by
    intro v hv hram
    have hg : G v := (hG v).mpr ⟨hv, hram⟩
    refine ⟨fun w => hQexc ▸ hnotU v hg w, fun w => ?_⟩
    rw [hQeig w.1 _ (hnotU v hg w)]
    have h : w.1.under (𝓞 K) = v := finitePlacesAbove_under v w
    have key : ∀ (v' : Langlands.Global.FinitePlace K) (_ : v' = v)
        (hv' : v' ∉ D.spectralSystem.exceptional),
        D.spectralSystem.eigenvalues v' hv' = D.spectralSystem.eigenvalues v hv := by
      rintro _ rfl _
      rfl
    rw [hs₁ w.1 _ ((congrArg G h).mpr hg)]
    exact congrArg (fun e => e.power (w.1.asIdeal.inertiaDeg (𝓞 K))) (key _ h _)
  refine ⟨T v₁, Q, hTu v₁, ?_, h3, ?_, ?_, hTσ v₁, ?_, ?_⟩
  · refine (hPw v₁).mono fun v hv' => ?_
    obtain ⟨hv, _, hram, _⟩ := hv'
    obtain ⟨hw, heq⟩ := h3 v hv hram
    exact ⟨hv, hw, hram, heq⟩
  · intro v hsplit w
    obtain ⟨e₁⟩ := hPsplit v hsplit w
    obtain ⟨e₂⟩ := hloc v w.1
    obtain ⟨e₃⟩ := hQ w.1
    exact ⟨(completionPlaceAboveEquiv v w (e₂.trans e₃).symm).trans e₁⟩
  · intro w
    obtain ⟨e⟩ := hQ w
    exact ⟨(isIrreducible_iff_of_equiv e).mp (hPIA v₁ w).1,
      (isAdmissible_iff_of_equiv e).mp (hPIA v₁ w).2⟩
  · intro w
    obtain ⟨e⟩ := hQ w.1
    exact (hP₁ v₁ w).of_isoClass_eq (((P v₁).localComponent w.1).isoClass_eq_iff _ |>.mpr ⟨e⟩)
  · intro w
    obtain ⟨e⟩ := hQ w.1
    exact (hP₂ v₁ w).of_isoClass_eq (((P v₁).localComponent w.1).isoClass_eq_iff _ |>.mpr ⟨e⟩)

end Langlands.TraceFormula
