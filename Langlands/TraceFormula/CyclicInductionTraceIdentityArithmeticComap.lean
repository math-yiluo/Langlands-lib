import Langlands.Automorphic.Unramified.WeakInductionUpperArithmeticComap
import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.ClassFieldTheory.Local.NormExistenceOrder
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.TraceFormula.CyclicRegularInductionTraceIdentitySplitCentre

/-! # Arithmetic pullback of the cyclic induction trace identity -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe uF uE uL uV uW

open MeasureTheory
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions K n) := Submodule.addCommGroup _
private local instance (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    AddCommGroup (AutomorphicForms K n) := Submodule.addCommGroup _
private local instance {K : Type*} [Field K] [NumberField K] {n : ℕ}
    {p : FinitePlace K} (Q : LocalRealization K n p) : AddCommGroup Q.Space :=
  Submodule.addCommGroup _

variable {F : Type uF} {E : Type uE} {L : Type uL}
  [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
  [Algebra F E] [Algebra F L]

private local instance {K M : Type*} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {p : FinitePlace K} (z : FinitePlacesAbove M p) :
    z.1.asIdeal.LiesOver p.asIdeal := z.2

/-- The arithmetic isomorphism on upper completions is linear over the fixed lower completion. -/
private def upperCompletionEquiv (e : E ≃ₐ[F] L) (v : FinitePlace F)
    (q : FinitePlacesAbove L v) :
    FiniteCompletion E ((finitePlacesAboveCongr e v).symm q).1 ≃ₐ[FiniteCompletion F v]
      FiniteCompletion L q.1 := by
  letI : (finitePlaceEquiv e.toRingEquiv q.1).asIdeal.LiesOver v.asIdeal :=
    HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e v q.1
  exact { finiteCompletionEquiv e.toRingEquiv q.1 with
    commutes' := HeckeCharacter.finiteCompletionEquiv_algEquiv_completionMap e v q.1 }

private theorem upperCompletionEquiv_conjugacy
    [IsGalois F E] [IsGalois F L] (e : E ≃ₐ[F] L) (v : FinitePlace F)
    (q : FinitePlacesAbove L v) (hq : ∀ z, z = q)
    (hw : ∀ z, z = (finitePlacesAboveCongr e v).symm q) (σ : E ≃ₐ[F] E) :
    let w := (finitePlacesAboveCongr e v).symm q
    let ε := upperCompletionEquiv e v q
    ∀ x, ε (uniquePlaceCompletionAutEquiv w hw σ x) =
      uniquePlaceCompletionAutEquiv q hq (e.autCongr σ) (ε x) := by
  intro w ε x
  have := isModuleTopology_adicCompletion w
  have := isModuleTopology_adicCompletion q
  have hσ : Continuous (uniquePlaceCompletionAutEquiv w hw σ) :=
    IsModuleTopology.continuous_of_linearMap
      (uniquePlaceCompletionAutEquiv w hw σ).toLinearEquiv.toLinearMap
  have hσ' : Continuous (uniquePlaceCompletionAutEquiv q hq (e.autCongr σ)) :=
    IsModuleTopology.continuous_of_linearMap
      (uniquePlaceCompletionAutEquiv q hq (e.autCongr σ)).toLinearEquiv.toLinearMap
  have hε : Continuous ε := continuous_finiteCompletionEquiv e.toRingEquiv q.1
  refine congrFun ((w.1.denseRange_algebraMap E).equalizer (hε.comp hσ) (hσ'.comp hε) ?_) x
  funext a
  simp only [Function.comp_apply, uniquePlaceCompletionAutEquiv_algebraMap]
  change finiteCompletionEquiv e.toRingEquiv q.1 (algebraMap E _ (σ a)) =
    uniquePlaceCompletionAutEquiv q hq (e.autCongr σ)
      (finiteCompletionEquiv e.toRingEquiv q.1 (algebraMap E _ a))
  simp only [finiteCompletionEquiv_coe, uniquePlaceCompletionAutEquiv_algebraMap]
  congr 1
  change e (σ a) = e (σ (e.symm (e a)))
  rw [e.symm_apply_apply]

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

private local instance {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) : T2Space (GeneralLinear n K) :=
  LocalFieldTopology.generalLinear_t2Space K n
private local instance {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) : LocallyCompactSpace (GeneralLinear n K) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K n
private local instance {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℕ) : TotallyDisconnectedSpace (GeneralLinear n K) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace K n

private theorem characterDistribution_comp_transport
    {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure]
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ H W}
    (B : ρ.Equiv (ρ'.comp c.toMonoidHom))
    (α : G →* G) (α' : H →* H) (hα : ∀ g, c (α g) = α' (c g))
    (hρ : IsAdmissible (ρ.comp α)) (f : SchwartzBruhat G) :
    letI := c.isHaarMeasure_map μ
    ∃ hρ' : IsAdmissible (ρ'.comp α'),
      Character.distribution μ (ρ.comp α) hρ f =
        Character.distribution (μ.map c) (ρ'.comp α') hρ'
          (Hecke.TestFunction.pullback c.symm.toHomeomorph f) := by
  let B' : Representation.Equiv (ρ.comp α) ((ρ'.comp α').comp c.toMonoidHom) :=
    Representation.Equiv.mk B.toLinearEquiv fun g => by
      have hg := B.toIntertwiningMap.isIntertwining' (α g)
      change B.toLinearEquiv.toLinearMap ∘ₗ ρ (α g) =
        ρ' (c (α g)) ∘ₗ B.toLinearEquiv.toLinearMap at hg
      rw [hα] at hg
      exact hg
  let := c.isHaarMeasure_map μ
  have hcomp := isAdmissible_of_equiv B' hρ
  have hρ' := (isAdmissible_comp_continuousMulEquiv_iff (ρ'.comp α') c).mp hcomp
  refine ⟨hρ', ?_⟩
  rw [Character.distribution_eq_of_equiv μ hρ hcomp B']
  exact distribution_comp_equiv c μ (ρ'.comp α') hρ' hcomp f

section LocalComponentCharacters

variable [CompactSpace (AdeleQuotient E)] [CompactSpace (AdeleQuotient L)]
  {m : ℕ} {T : CuspidalOperatorRealization E m}
  (P : CuspidalSpectralPresentation.{uE, uW} T) (e : E ≃+* L) (q : FinitePlace L)

local notation "H₀" => FiniteLocalGL E (m + 1) (finitePlaceEquiv e q)
local notation "H₁" => FiniteLocalGL L (m + 1) q

set_option backward.isDefEq.respectTransparency true in
private theorem arithmeticLocalCharacter_transport
    [MeasurableSpace H₀] [BorelSpace H₀] [MeasurableSpace H₁] [BorelSpace H₁]
    (μ : Measure H₀) [μ.IsHaarMeasure] (α : H₀ →* H₀) (α' : H₁ →* H₁) :
    let c := localEquiv (m + 1) e q
    let τ₀ := (P.localComponent (finitePlaceEquiv e q)).representation
    let τ₁ := ((P.arithmeticComap e.symm).localComponent q).representation
    ∀ (_hα : ∀ g, c (α g) = α' (c g))
      (hτ : IsAdmissible (τ₀.comp α)) (f : SchwartzBruhat H₀),
    letI := c.isHaarMeasure_map μ
    ∃ hτ' : IsAdmissible (τ₁.comp α'),
      Character.distribution μ (τ₀.comp α) hτ f =
      Character.distribution (μ.map c) (τ₁.comp α') hτ'
        (Hecke.TestFunction.pullback c.symm.toHomeomorph f) := by
  intro c τ₀ τ₁ hα hτ f
  let B := P.arithmeticComapLocalComponentEquiv (K := L) (L := E)
    e.symm e (RingEquiv.symm_symm e).symm q
  have hB : τ₀.Equiv (τ₁.comp c.toMonoidHom) := by
    dsimp only [τ₀, τ₁, c]
    with_reducible_and_instances exact B
  exact characterDistribution_comp_transport (G := H₀) (H := H₁)
    (V := (P.localComponent (finitePlaceEquiv e q)).Space)
    (W := ((P.arithmeticComap e.symm).localComponent q).Space)
    c μ (ρ := τ₀) (ρ' := τ₁) hB α α' hα hτ f

end LocalComponentCharacters

private theorem restrictionEmbedding_transport_sameBase
    {K M M' : Type*} [Field K] [Field M] [Field M'] [Algebra K M] [Algebra K M']
    [TopologicalSpace M] [TopologicalSpace M']
    {m l : ℕ} (e : M' ≃ₐ[K] M) (he : Continuous e) (he' : Continuous e.symm)
    (b' : Module.Basis (Fin l) K M') (g : GeneralLinear m M') :
    let b := basisUnderRingEquiv (RingEquiv.refl K) e.toRingEquiv
      (fun a => e.commutes a) b'
    restrictionEmbedding b m (generalLinearRingEquiv e.toRingEquiv he he' g) =
      restrictionEmbedding b' m g := by
  intro b
  have hb (j : Fin l) : e.toRingEquiv (b' j) = b j := by
    apply b.repr.injective
    apply Finsupp.ext
    intro k
    rw [basisUnderRingEquiv_repr_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      RingEquiv.refl_apply]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, z⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [restrictionEmbedding_finProd, restrictionEmbedding_finProd,
    Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul,
    generalLinearRingEquiv_apply_apply, ← hb, ← map_mul, basisUnderRingEquiv_repr_apply,
    RingEquiv.refl_apply]

private theorem matching_transport_sameBase
    {K M M' : Type*} [Field K] [Field M] [Field M'] [Algebra K M] [Algebra K M']
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K]
    [TopologicalSpace M] [IsTopologicalRing M] [T2Space M] [IsModuleTopology K M]
    [TopologicalSpace M'] [IsTopologicalRing M'] [T2Space M'] [IsModuleTopology K M']
    {m l : ℕ}
    [MeasurableSpace (GeneralLinear (m * l) K)] [BorelSpace (GeneralLinear (m * l) K)]
    [MeasurableSpace (GeneralLinear m M)] [BorelSpace (GeneralLinear m M)]
    [MeasurableSpace (GeneralLinear m M')] [BorelSpace (GeneralLinear m M')]
    (e : M' ≃ₐ[K] M) (he : Continuous e) (he' : Continuous e.symm)
    (c : GeneralLinear m M ≃ₜ* GeneralLinear m M')
    (hc : (generalLinearRingEquiv e.toRingEquiv he he' : GeneralLinear m M' → _) = c.symm)
    (b' : Module.Basis (Fin l) K M') (σ : M ≃ₐ[K] M) (σ' : M' ≃ₐ[K] M')
    (hσ : ∀ x, e (σ' x) = σ (e x)) (κ : Kˣ →* Circle) (x' : M')
    (μG : Measure (GeneralLinear (m * l) K)) (μH : Measure (GeneralLinear m M))
    (φ : GeneralLinear (m * l) K → ℂ) (f : GeneralLinear m M → ℂ) :
    let b := basisUnderRingEquiv (RingEquiv.refl K) e.toRingEquiv
      (fun a => e.commutes a) b'
    AreKappaMatching b κ σ (e x') μG μH φ f →
      AreKappaMatching b' κ σ' x' μG (μH.map c) φ (f ∘ c.symm) := by
  intro b hMatch
  have hId : (generalLinearRingEquiv (n := m * l) (RingEquiv.refl K)
      continuous_id continuous_id : GeneralLinear (m * l) K → _) = id :=
    funext <| fun g => Matrix.GeneralLinearGroup.ext fun _ _ => rfl
  have hMap : (μH.map c).map c.symm = μH := by
    have hm : Measurable (c : GeneralLinear m M → GeneralLinear m M') :=
      c.continuous.measurable
    have hm' : Measurable (c.symm : GeneralLinear m M' → GeneralLinear m M) :=
      c.symm.continuous.measurable
    rw [Measure.map_map hm' hm,
      show c.symm ∘ c = id from funext c.symm_apply_apply, Measure.map_id]
  have key := cyclicInductionMatchingRingEquiv K M' K M m l
    (RingEquiv.refl K) e.toRingEquiv continuous_id continuous_id he he'
    (fun a => e.commutes a) b' σ' σ hσ κ x' μG (μH.map c) φ f
  dsimp only at key
  rw [hId, hc, Measure.map_id, hMap] at key
  exact key hMatch

set_option maxHeartbeats 1000000 in
/-- An arithmetic pullback of the inducing class preserves the trace identity at a unique
upper place, with the original lower realizations and coefficients. -/
theorem HasCyclicInductionTraceIdentityAt.of_upperArithmeticComap
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    [CompactSpace (AdeleQuotient L)] [Module.Finite F E] [Module.Finite F L]
    [IsGalois F E] [IsGalois F L] (e : E ≃ₐ[F] L) (σ : E ≃ₐ[F] E) (l : ℕ)
    (v : FinitePlace F) (q : FinitePlacesAbove L v) (hq : ∀ z, z = q)
    (hw : ∀ z, z = (finitePlacesAboveCongr e v).symm q)
    {m r : ℕ} (hr : r + 1 = (m + 1) * l) {T : CuspidalOperatorRealization E m}
    (P : CuspidalSpectralPresentation.{uE, uW} T)
    (h : HasCyclicInductionTraceIdentityAt.{uF, uL, uV, uW} (e.autCongr σ) l v q hq hr
      (P.arithmeticComap e.toRingEquiv.symm)) :
    HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v
      ((finitePlacesAboveCongr e v).symm q) hw hr P := by
  let w₀ : FinitePlace E := finitePlaceEquiv e.toRingEquiv q.1
  let w : FinitePlacesAbove E v := ⟨w₀, ((finitePlacesAboveCongr e v).symm q).2⟩
  let : w₀.asIdeal.LiesOver v.asIdeal := w.2
  let : w.1.asIdeal.LiesOver v.asIdeal := w.2
  let K := FiniteCompletion F v
  let M := FiniteCompletion E w₀
  let M' := FiniteCompletion L q.1
  let G := GeneralLinear ((m + 1) * l) K
  let H := FiniteLocalGL E (m + 1) w₀
  let H' := FiniteLocalGL L (m + 1) q.1
  let σ₁ := uniquePlaceCompletionAutEquiv w hw σ
  let σ₁' := uniquePlaceCompletionAutEquiv q hq (e.autCongr σ)
  let ε : M ≃ₐ[K] M' := upperCompletionEquiv e v q
  let c : H ≃ₜ* H' := localEquiv (m + 1) e.toRingEquiv q.1
  let α (j : Fin l) := (entrywiseAut (σ₁ ^ (j : ℕ)) (m + 1)).toMonoidHom
  let α' (j : Fin l) := (entrywiseAut (σ₁' ^ (j : ℕ)) (m + 1)).toMonoidHom
  let : MeasurableSpace G := borel G
  let : MeasurableSpace H := borel H
  let : MeasurableSpace H' := borel H'
  have : BorelSpace G := ⟨rfl⟩
  have : BorelSpace H := ⟨rfl⟩
  have : BorelSpace H' := ⟨rfl⟩
  have := isModuleTopology_adicCompletion w
  have := isModuleTopology_adicCompletion q
  have hε : Continuous ε.toRingEquiv := continuous_finiteCompletionEquiv e.toRingEquiv q.1
  have hε' : Continuous ε.symm.toRingEquiv :=
    continuous_finiteCompletionEquiv_symm e.toRingEquiv q.1
  have hσ : ∀ x, ε (σ₁ x) = σ₁' (ε x) := upperCompletionEquiv_conjugacy e v q hq hw σ
  have hσpow (j : Fin l) (x : M) : ε ((σ₁ ^ (j : ℕ)) x) = (σ₁' ^ (j : ℕ)) (ε x) := by
    have key := upperCompletionEquiv_conjugacy e v q hq hw (σ ^ (j : ℕ))
    change ∀ y : M, ε (uniquePlaceCompletionAutEquiv w hw (σ ^ (j : ℕ)) y) =
      uniquePlaceCompletionAutEquiv q hq (e.autCongr (σ ^ (j : ℕ))) (ε y) at key
    simpa only [map_pow] using key x
  have hα (j : Fin l) (g : H) : c (α j g) = α' j (c g) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i k
    exact hσpow j (g i k)
  have hcomm (a : K) : ε.symm.toRingEquiv (algebraMap K M' a) =
      algebraMap K M ((RingEquiv.refl K) a) := ε.symm.commutes a
  have hσ' (y : M') : ε.symm (σ₁' y) = σ₁ (ε.symm y) := by
    apply ε.injective
    rw [hσ, ε.apply_symm_apply, ε.apply_symm_apply]
  have hInv : (generalLinearRingEquiv (n := m + 1) ε.symm.toRingEquiv hε' hε : H' → H) =
      c.symm := by
    funext g
    apply Matrix.GeneralLinearGroup.ext
    intro i k
    rfl
  change HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v w hw hr P
  unfold HasCyclicInductionTraceIdentityAt at h ⊢
  dsimp only at h ⊢
  obtain ⟨κ, b', x', hκ, hNorm, hx', hEig, hTrace⟩ := h
  let b := basisUnderRingEquiv (RingEquiv.refl K) ε.symm.toRingEquiv hcomm b'
  have hRestrict (g : H') : restrictionEmbedding b (m + 1) (c.symm g) =
      restrictionEmbedding b' (m + 1) g := by
    rw [← hInv]
    exact restrictionEmbedding_transport_sameBase ε.symm hε' hε b' g
  have hNorm' : κ.ker = LocalClassField.normSubgroup K M :=
    hNorm.trans (ClassFieldTheory.Local.normSubgroup_eq_of_baseAlgEquiv K M M' ε).symm
  have hx : ε.symm x' ≠ 0 := by simpa only [ne_eq, map_eq_zero] using hx'
  have hEig' : σ₁ (ε.symm x') = (-1) ^ ((m + 1) * (l - 1)) * ε.symm x' := by
    change σ₁' x' = _ at hEig
    rw [← hσ', hEig]
    simp only [map_mul, map_pow, map_neg, map_one]
  refine ⟨κ, b, ε.symm x', hκ, hNorm', hx, hEig', ?_⟩
  intro μG _ μH hμH
  let μ : Measure H := μH
  let : μ.IsHaarMeasure := hμH
  let μH' : Measure H' := μ.map c
  have : μH'.IsHaarMeasure := c.isHaarMeasure_map μ
  obtain ⟨a, k, Ξ, D, hD, A, coeff, ha, hΞ, hSum⟩ := hTrace μG μH'
  refine ⟨a, k, Ξ, D, hD, A, coeff, ha, ?_, ?_⟩
  · intro i
    refine ⟨?_, (hΞ i).2⟩
    have hWeak := weakInductionUpperArithmeticComap.{uF, uE, uL, uV, uW}
      F E L e (Ξ i).isoClass (T.arithmeticComap e.toRingEquiv.symm).isoClass (hΞ i).1
    simpa only [← CuspidalOperatorRealization.IsoClass.arithmeticComap_isoClass,
      CuspidalOperatorRealization.IsoClass.arithmeticComap_arithmeticComap_symm] using hWeak
  intro φ f hφ hf hMatch hτ
  let f' := Hecke.TestFunction.pullback c.symm.toHomeomorph f
  have hf' (g : H') (hg : f' g ≠ 0) : IsRegularElliptic (restrictionEmbedding b' (m + 1) g) := by
    rw [← hRestrict]
    exact hf _ hg
  have hMatch' : AreKappaMatching b' κ σ₁' x' μG μH' φ f' :=
    matching_transport_sameBase ε.symm hε' hε c hInv b' σ₁ σ₁' hσ' κ x' μG μ φ f hMatch
  let τ₀ := (P.localComponent w₀).representation
  let τ₁ := ((P.arithmeticComap e.toRingEquiv.symm).localComponent q.1).representation
  have hτ₀ (j : Fin l) : IsAdmissible (τ₀.comp (α j)) := by
    have hj := hτ j
    dsimp only [τ₀, α, σ₁, w] at hj ⊢
    set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact hj
  have hOrdinary (j : Fin l) :
      ∃ hτ' : IsAdmissible (τ₁.comp (α' j)),
        Character.distribution μ (τ₀.comp (α j)) (hτ₀ j) f =
          Character.distribution μH' (τ₁.comp (α' j)) hτ' f' := by
    set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances
      exact arithmeticLocalCharacter_transport P e.toRingEquiv q.1 μ
        (α j) (α' j) (hα j) (hτ₀ j) f
  choose hτ' hChar using hOrdinary
  set_option backward.isDefEq.respectTransparency true in
  with_reducible_and_instances
    refine (hSum φ f' hφ hf' hMatch' hτ').trans ?_
  set_option backward.isDefEq.respectTransparency true in
  with_reducible_and_instances
    exact congrArg (fun z : ℂ => a * z) (Finset.sum_congr rfl fun j _ => (hChar j).symm)

/-- Arithmetic pullback in the upper field preserves the local cyclic induction identity. -/
abbrev CyclicInductionTraceIdentityArithmeticComapStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) (L : Type uL)
    [Field F] [NumberField F] [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra F E] [Algebra F L] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)] [CompactSpace (AdeleQuotient L)]
    [Module.Finite F E] [Module.Finite F L] [IsGalois F E] [IsGalois F L]
    (e : E ≃ₐ[F] L) (σ : E ≃ₐ[F] E) (l : ℕ) (v : FinitePlace F)
    (q : FinitePlacesAbove L v) (hq : ∀ z, z = q)
    (hw : ∀ z, z = (finitePlacesAboveCongr e v).symm q)
    {m r : ℕ} (hr : r + 1 = (m + 1) * l) {T : CuspidalOperatorRealization E m}
    (P : CuspidalSpectralPresentation.{uE, uW} T),
    HasCyclicInductionTraceIdentityAt.{uF, uL, uV, uW} (e.autCongr σ) l v q hq hr
      (P.arithmeticComap e.toRingEquiv.symm) →
    HasCyclicInductionTraceIdentityAt.{uF, uE, uV, uW} σ l v
      ((finitePlacesAboveCongr e v).symm q) hw hr P

end Langlands.TraceFormula
