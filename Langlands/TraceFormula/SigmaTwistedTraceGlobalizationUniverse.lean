import Langlands.TraceFormula.SigmaTwistedTraceGlobalizationStatement
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityUniverse
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.EllipticTraceIdentityTransport
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Classification.SupercuspidalContragredientAux

/-!
# Independent field universes in the σ-stable twisted trace globalization

`SigmaTwistedTraceGlobalizationStatement` for an extension `E` in the universe of the base field
`F` implies it for `E` in an arbitrary universe. The extension is replaced by an isomorphic
field `E'` in the universe of `F`. The local data at `v` move along the induced isomorphism
`F_v ⊗_F E ≃ F_v ⊗_F E'`. The cuspidal realization over `E'` comes back to `E` by arithmetic
pullback.

The local transport rests on one general fact,
`exists_twistedDistribution_eq_of_algEquiv`. A homeomorphic algebra isomorphism `R ≃ S` that
intertwines the twists carries a twisted trace on `GL_n(S)` to the same value on `GL_n(R)`, for
the pulled-back representation, Haar measure and test function. Its consequence
`exists_twistedDistribution_ne_zero_of_equiv_comp` moves a nonzero twisted trace of a local
component read through the tensor map back along the arithmetic pullback.

See `SigmaTwistedTraceGlobalizationUniverse.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

open NumberField IsDedekindDomain MeasureTheory Langlands.Automorphic Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGLTransport
open Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

universe uF uE uE' uR uW

attribute [local instance] sigmaTraceGlobalizationRationalAddCommGroup
  sigmaTraceGlobalizationContinuousAddCommGroup sigmaTraceGlobalizationSmoothAddCommGroup
  sigmaTraceGlobalizationFormsAddCommGroup sigmaTraceGlobalizationLocalSpaceAddCommGroup

section Transport

variable {F : Type*} {R : Type*} {S : Type*} [Field F]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
  [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S] [IsTopologicalRing S]
  {n : ℕ} {σ : R ≃ₐ[F] R} {σ' : S ≃ₐ[F] S}
  [MeasurableSpace (GeneralLinear n R)] [BorelSpace (GeneralLinear n R)]
  [MeasurableSpace (GeneralLinear n S)] [BorelSpace (GeneralLinear n S)]
  [T2Space (GeneralLinear n R)] [LocallyCompactSpace (GeneralLinear n R)]
  [TotallyDisconnectedSpace (GeneralLinear n R)]
  [T2Space (GeneralLinear n S)] [LocallyCompactSpace (GeneralLinear n S)]
  [TotallyDisconnectedSpace (GeneralLinear n S)]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Twisted traces along an algebra isomorphism.** Let `e : R ≃ₐ[F] S` be a homeomorphism with
`e ∘ σ = σ' ∘ e`, and `κ : GL_n(R) ≃ GL_n(S)` the induced group isomorphism. Let `τ'` be an
admissible representation of `GL_n(S)` with a `σ'`-intertwiner `A'`, and let `τ` be a
representation of `GL_n(R)` equivalent to `τ' ∘ κ`. Then `τ` is admissible and has a
`σ`-intertwiner `A` with `tr (τ(φ) ∘ A) = tr (τ'(φ') ∘ A')`, for a Haar measure `μ` with image
`μ'` under `κ` and test functions with `φ' ∘ κ = φ`. -/
theorem exists_twistedDistribution_eq_of_algEquiv
    (e : R ≃ₐ[F] S) (he : Continuous e) (he' : Continuous e.symm)
    (hσ : ∀ x, e (σ x) = σ' (e x))
    (τ : Representation ℂ (GeneralLinear n R) V) (τ' : Representation ℂ (GeneralLinear n S) W)
    (B : τ.Equiv (τ'.comp (generalLinearRingEquiv (n := n) e.toRingEquiv he he').toMonoidHom))
    (μ : Measure (GeneralLinear n R)) [μ.IsHaarMeasure]
    (μ' : Measure (GeneralLinear n S)) [μ'.IsHaarMeasure]
    (hμ : μ.map (generalLinearRingEquiv (n := n) e.toRingEquiv he he') = μ')
    (φ : SchwartzBruhat (GeneralLinear n R)) (φ' : SchwartzBruhat (GeneralLinear n S))
    (hφ : ∀ g, φ' (generalLinearRingEquiv (n := n) e.toRingEquiv he he' g) = φ g)
    (hτ' : IsAdmissible τ') (A' : SigmaIntertwiner σ' n τ') :
    ∃ (hτ : IsAdmissible τ) (A : SigmaIntertwiner σ n τ),
      twistedDistribution μ τ hτ A.toLinearMap φ =
        twistedDistribution μ' τ' hτ' A'.toLinearMap φ' := by
  let κ := generalLinearRingEquiv (n := n) e.toRingEquiv he he'
  have hτκ : IsAdmissible (τ'.comp κ.toMonoidHom) := isAdmissible_comp_continuousMulEquiv τ' κ hτ'
  have hτ : IsAdmissible τ := (isAdmissible_iff_of_equiv B).mpr hτκ
  let Aκ := SigmaIntertwiner.pullbackRingEquiv e.toRingEquiv he he' hσ A'
  refine ⟨hτ, Aκ.transport B.symm, ?_⟩
  have hφ' : φ' = Hecke.TestFunction.pullback κ.symm.toHomeomorph φ := by
    apply Subtype.ext
    funext g
    change φ' g = φ (κ.symm g)
    rw [← hφ (κ.symm g)]
    exact congrArg φ' (κ.apply_symm_apply g).symm
  subst hμ hφ'
  have htrace : twistedDistribution μ τ hτ (Aκ.transport B.symm).toLinearMap φ =
      twistedDistribution μ (τ'.comp κ.toMonoidHom) hτκ Aκ.toLinearMap φ := by
    rw [← twistedDistribution_eq_of_equivalent μ hτ hτκ B]
    congr 2
    rw [SigmaIntertwiner.transport_toLinearMap]
    exact LinearEquiv.conj_conj_symm _ _
  exact htrace.trans (twistedDistribution_comp_equiv κ μ τ' hτ' hτκ Aκ.toLinearMap φ)

/-- A nonzero twisted trace moves along a homeomorphic algebra isomorphism `e : R ≃ S` that
intertwines the twists, for representations read through group maps `ψ` and `ψ'` into the groups
of `ρ` and `ρ'`. Here `ρ'` is equivalent to `ρ ∘ c` and `c ∘ ψ' ∘ κ = ψ`, with `κ` the group
isomorphism induced by `e`. -/
theorem exists_twistedDistribution_ne_zero_of_equiv_comp
    (e : R ≃ₐ[F] S) (he : Continuous e) (he' : Continuous e.symm)
    (hσ : ∀ x, e (σ x) = σ' (e x))
    {H₁ H₂ : Type*} [Monoid H₁] [Monoid H₂]
    (ρ : Representation ℂ H₁ V) (ρ' : Representation ℂ H₂ W) (c : H₂ →* H₁)
    (B₀ : ρ'.Equiv (ρ.comp c)) (ψ : GeneralLinear n R →* H₁) (ψ' : GeneralLinear n S →* H₂)
    (hident : ∀ g, c (ψ' (generalLinearRingEquiv (n := n) e.toRingEquiv he he' g)) = ψ g)
    (μ : Measure (GeneralLinear n R)) [μ.IsHaarMeasure]
    (μ' : Measure (GeneralLinear n S)) [μ'.IsHaarMeasure]
    (hμ : μ.map (generalLinearRingEquiv (n := n) e.toRingEquiv he he') = μ')
    (φ : SchwartzBruhat (GeneralLinear n R)) (φ' : SchwartzBruhat (GeneralLinear n S))
    (hφ : ∀ g, φ' (generalLinearRingEquiv (n := n) e.toRingEquiv he he' g) = φ g)
    (hτ' : IsAdmissible (ρ'.comp ψ')) (A' : SigmaIntertwiner σ' n (ρ'.comp ψ'))
    (hne : twistedDistribution μ' (ρ'.comp ψ') hτ' A'.toLinearMap φ' ≠ 0) :
    ∃ (hτ : IsAdmissible (ρ.comp ψ)) (A : SigmaIntertwiner σ n (ρ.comp ψ)),
      twistedDistribution μ (ρ.comp ψ) hτ A.toLinearMap φ ≠ 0 := by
  let κ := generalLinearRingEquiv (n := n) e.toRingEquiv he he'
  let B : Representation.Equiv (ρ.comp ψ) ((ρ'.comp ψ').comp κ.toMonoidHom) :=
    Representation.Equiv.mk B₀.symm.toLinearEquiv fun g => by
      change B₀.symm.toLinearEquiv.toLinearMap ∘ₗ ρ (ψ g) =
        ρ' (ψ' (κ g)) ∘ₗ B₀.symm.toLinearEquiv.toLinearMap
      rw [← hident g]
      exact B₀.symm.toIntertwiningMap.isIntertwining' (ψ' (κ g))
  obtain ⟨hτ, A, htr⟩ :=
    exists_twistedDistribution_eq_of_algEquiv e he he' hσ (ρ.comp ψ) (ρ'.comp ψ') B μ μ' hμ
      φ φ' hφ hτ' A'
  exact ⟨hτ, A, htr.trans_ne hne⟩

end Transport

section Splitting

variable {F : Type uF} {E : Type uE} {E' : Type uE'} [Field F] [Field E] [Field E']
  [Algebra F E] [Algebra F E']
  (e : E ≃ₐ[F] E') (σ : E ≃ₐ[F] E) (A : Type*) [CommRing A] [Algebra F A]

/-- `id ⊗ e` intertwines `id ⊗ σ` with `id ⊗ (e σ e⁻¹)`. -/
theorem tensorCongr_autCongr_apply (x : A ⊗[F] E) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ x) =
      Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (e.autCongr σ)
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
      AlgEquiv.autCongr_apply]
    congr 1
    change e (σ y) = e (σ (e.symm (e y)))
    rw [AlgEquiv.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `id ⊗ e⁻¹` undoes `id ⊗ e`. -/
theorem tensorCongr_symm_tensorCongr_apply (x : A ⊗[F] E) :
    Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e.symm
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change a ⊗ₜ[F] e.symm (e y) = a ⊗ₜ[F] y
    rw [e.symm_apply_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `(id ⊗ e)⁻¹` intertwines `id ⊗ (e σ e⁻¹)` with `id ⊗ σ`. -/
theorem tensorCongr_symm_autCongr_apply (x : A ⊗[F] E') :
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e).symm
        (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) (e.autCongr σ) x) =
      Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) σ
        ((Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e).symm x) := by
  obtain ⟨y, rfl⟩ := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e).surjective x
  rw [← tensorCongr_autCongr_apply e σ A y, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply]

/-- Splitting as a cyclic shift is preserved by replacing `E` with an isomorphic extension. -/
theorem isCyclicShiftSplit_of_algEquiv {l : ℕ}
    (h : IsCyclicShiftSplit F E A σ l) : IsCyclicShiftSplit F E' A (e.autCongr σ) l := by
  obtain ⟨c, hc⟩ := h
  let ε := Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A) e
  refine ⟨ε.symm.trans c, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := ε.surjective y
  change c (ε.symm (Algebra.TensorProduct.congr AlgEquiv.refl (e.autCongr σ) (ε x))) =
    fun i => c (ε.symm (ε x)) (finRotate l i)
  rw [← tensorCongr_autCongr_apply e σ A x, ε.symm_apply_apply, ε.symm_apply_apply, hc]

end Splitting

/-- Irreducibility and admissibility pass along an equivalence `ρ ≃ ρ' ∘ c` with a topological
group isomorphism `c`. -/
private theorem irreducibleAdmissible_of_equiv_comp
    {G H V W : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {ρ' : Representation ℂ H W}
    (c : G ≃ₜ* H) (B : ρ.Equiv (ρ'.comp c.toMonoidHom))
    (hi : ρ.IsIrreducible) (ha : Langlands.IsAdmissible ρ) :
    ρ'.IsIrreducible ∧ Langlands.IsAdmissible ρ' :=
  ⟨(isIrreducible_comp_continuousMulEquiv_iff ρ' c).mp
      ((Langlands.isIrreducible_iff_of_equiv B).mp hi),
    (isAdmissible_comp_continuousMulEquiv_iff ρ' c).mp
      ((Langlands.isAdmissible_iff_of_equiv B).mp ha)⟩

/-- The σ-stable twisted trace globalization over fields in one universe implies it for
independently chosen field universes. -/
def SigmaTwistedTraceGlobalizationUniverseReductionStatement : Prop :=
  SigmaTwistedTraceGlobalizationStatement.{uF, uF, uR, uW} →
    SigmaTwistedTraceGlobalizationStatement.{uF, uE, uR, uW}

set_option maxHeartbeats 1000000 in
/-- Replace the extension by an isomorphic field in the base universe, carrying the local test
data at `v` forward and the cuspidal realization back. -/
theorem sigmaTwistedTraceGlobalization_of_sameUniverse :
    SigmaTwistedTraceGlobalizationUniverseReductionStatement.{uF, uE, uR, uW} := by
  classical
  intro H
  unfold SigmaTwistedTraceGlobalizationStatement at H ⊢
  intro F E _ _ _ _ _ _ _ σ l hcyc hinf v w hw v₁ v₂ v₃ h12 h13 h23 h1 h2 h3 hs₁ hs₂ hs₃ r
    σv μ _ φ W _ _ τ hτ hirr A htr
  have : Module.Finite F E := hcyc.1
  obtain ⟨E', _, _, ⟨e⟩⟩ := HeckeCharacter.exists_algEquiv_baseUniverse F E
  have : NumberField E' := NumberField.of_ringEquiv (K := E) (L := E') e.toRingEquiv
  have : CompactSpace (AdeleQuotient E') := adeleQuotientCompact E'
  let σ' := e.autCongr σ
  have hcyc' : IsCyclicAlgebra σ' l := by
    refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
      e.symm.toLinearEquiv.finrank_eq.trans hcyc.2.1, inferInstance,
      (e.autCongr.orderOf_eq σ).trans hcyc.2.2.2.1, ?_⟩
    intro x hx
    have hfixed : σ (e.symm x) = e.symm x := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hx
    obtain ⟨a, ha⟩ := hcyc.2.2.2.2 _ hfixed
    exact ⟨a, by rw [← e.commutes, ha, e.apply_symm_apply]⟩
  -- The place of `E'` above `v`.
  let q : FinitePlacesAbove E' v := ⟨finitePlaceEquiv e.toRingEquiv.symm w.1, by
    have := w.2
    exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e.symm v w.1⟩
  have hq : finitePlaceEquiv e.toRingEquiv q.1 = w.1 := by
    change finitePlaceEquiv e.toRingEquiv (finitePlaceEquiv e.toRingEquiv.symm w.1) = w.1
    rw [finitePlaceEquiv_symm, Equiv.apply_symm_apply]
  have hq_unique (q' : FinitePlacesAbove E' v) : q' = q := by
    apply Subtype.ext
    apply (finitePlaceEquiv e.toRingEquiv).injective
    have hp := q'.2
    exact (congrArg Subtype.val (hw ⟨finitePlaceEquiv e.toRingEquiv q'.1,
      HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e v q'.1⟩)).trans hq.symm
  have hInfinity (u : NumberField.InfinitePlace F) : IsCyclicShiftSplit F E' u.Completion σ' l :=
    isCyclicShiftSplit_of_algEquiv e σ u.Completion (hinf u)
  have hSplit₁ := isCyclicShiftSplit_of_algEquiv e σ _ hs₁
  have hSplit₂ := isCyclicShiftSplit_of_algEquiv e σ _ hs₂
  have hSplit₃ := isCyclicShiftSplit_of_algEquiv e σ _ hs₃
  -- The local structures at `v`, written as in the statement.
  let : ValuativeRel (v.adicCompletion F) := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField (v.adicCompletion F) :=
    (CompletionPadic.topologicalData v).localField
  let : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
  have : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
  have : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  let : TopologicalSpace (v.adicCompletion F ⊗[F] E') :=
    moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E')
  have : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E') := ⟨rfl⟩
  have : IsTopologicalRing (v.adicCompletion F ⊗[F] E') :=
    IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
  have := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E) (r + 1)
  have := generalLinear_t2Space_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E') (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E') (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
    (v.adicCompletion F ⊗[F] E') (r + 1)
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E')) := borel _
  have : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E')) := ⟨rfl⟩
  let σv' : (v.adicCompletion F ⊗[F] E') ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E') :=
    Algebra.TensorProduct.congr AlgEquiv.refl σ'
  let ε : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E') :=
    Algebra.TensorProduct.congr AlgEquiv.refl e
  have hε : Continuous ε := IsModuleTopology.continuous_of_linearMap ε.toLinearEquiv.toLinearMap
  have hε' : Continuous ε.symm :=
    IsModuleTopology.continuous_of_linearMap ε.symm.toLinearEquiv.toLinearMap
  let κ := generalLinearRingEquiv (n := r + 1) ε.toRingEquiv hε hε'
  let κ' := generalLinearRingEquiv (n := r + 1) ε.symm.toRingEquiv hε' hε
  have hκ' (g : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E')) : κ' g = κ.symm g := by
    ext i j
    rfl
  -- The local data over `E'`.
  let μ' := μ.map κ
  have : μ'.IsHaarMeasure := κ.isHaarMeasure_map μ
  let φ' := Hecke.TestFunction.pullback κ.symm.toHomeomorph φ
  let τ' := τ.comp κ'.toMonoidHom
  have hμ : μ'.map κ' = μ := by
    have hfun : (κ' : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E') → _) = κ.symm :=
      funext hκ'
    rw [hfun]
    exact MeasurableEquiv.map_symm_map κ.toHomeomorph.toMeasurableEquiv
  have hφ (g : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E')) : φ (κ' g) = φ' g := by
    change φ (κ' g) = φ (κ.symm g)
    rw [hκ']
  have hσ' (x : v.adicCompletion F ⊗[F] E') : ε.symm (σv' x) = σv (ε.symm x) :=
    tensorCongr_symm_autCongr_apply e σ (v.adicCompletion F) x
  have hSource := exists_twistedDistribution_eq_of_algEquiv (σ := σv') (σ' := σv) ε.symm hε' hε
    hσ' τ' τ (Representation.Equiv.refl _) μ' μ hμ φ' φ hφ hτ A
  obtain ⟨hτ', A', hSourceEq⟩ := hSource
  have htr' : twistedDistribution μ' τ' hτ' A'.toLinearMap φ' ≠ 0 := hSourceEq.trans_ne htr
  have hirr' : Representation.IsIrreducible τ' :=
    (isIrreducible_comp_continuousMulEquiv_iff τ κ').mpr hirr
  -- The globalization over `E'`.
  have hH := H F E' σ' l hcyc' hInfinity v q hq_unique v₁ v₂ v₃ h12 h13 h23 h1 h2 h3
    hSplit₁ hSplit₂ hSplit₃ r μ' φ' W τ' hτ' hirr' A' htr'
  obtain ⟨T', P', hunit', hstab', hsc₁', hsc₂', hirrq, hadmq, hlocq⟩ := hH
  obtain ⟨hP', A'', hne'⟩ := hlocq
  -- Pull the realization back to `E`.
  let T := T'.arithmeticComap e.toRingEquiv
  let P := P'.arithmeticComap e.toRingEquiv
  have hunit := arithmeticComapUnitaryCentralCharacter E E' e.toRingEquiv r T' hunit'
  have hstab : T.isoClass.IsGaloisStable σ := by
    have hT : CuspidalOperatorRealization.IsoClass.IsArithmeticTransport e.toRingEquiv
        T.isoClass T'.isoClass :=
      (CuspidalOperatorRealization.IsoClass.isArithmeticTransport_isoClass_iff _ _ _).mpr
        (CuspidalOperatorRealization.isArithmeticTransport_arithmeticComap e.toRingEquiv T')
    have hcomp : (e.toRingEquiv.trans σ'.toRingEquiv).trans e.toRingEquiv.symm =
        σ.toRingEquiv := by
      ext x
      change e.symm (e (σ (e.symm (e x)))) = σ x
      rw [e.symm_apply_apply, e.symm_apply_apply]
    change CuspidalOperatorRealization.IsoClass.IsArithmeticTransport σ.toRingEquiv _ _
    rw [← hcomp]
    exact (hT.trans hstab').trans hT.symm
  have hsuper {p : Langlands.Global.FinitePlace F}
      (hs : ∀ z : FinitePlacesAbove E' p, (P'.localComponent z.1).IsSupercuspidal)
      (z : FinitePlacesAbove E p) : (P.localComponent z.1).IsSupercuspidal :=
    (P'.arithmeticComap_localComponent_isSupercuspidal_iff e.toRingEquiv z.1).mpr
      (hs ⟨finitePlaceEquiv e.toRingEquiv.symm z.1, by
        have := z.2
        exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e.symm p z.1⟩)
  let c := localEquiv (r + 1) e.toRingEquiv.symm w.1
  let B₀ := P'.arithmeticComapLocalComponentEquiv e.toRingEquiv e.toRingEquiv.symm rfl w.1
  refine ⟨T, P, hunit, hstab, hsuper hsc₁', hsuper hsc₂', ?_, ?_, ?_⟩
  · with_reducible_and_instances exact (irreducibleAdmissible_of_equiv_comp c B₀ hirrq hadmq).1
  · with_reducible_and_instances exact (irreducibleAdmissible_of_equiv_comp c B₀ hirrq hadmq).2
  intro PiV
  have hident (g : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) :
      c.toMonoidHom (tensorComponentMap (r + 1) v q (κ g)) =
        tensorComponentMap (r + 1) v w g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    have h := finiteTensorMap_congr_apply e.symm v w q.2 (ε (g i j))
    rw [tensorCongr_symm_tensorCongr_apply e (v.adicCompletion F) (g i j)] at h
    exact h
  unfold tensorComponentMap at hident
  have hφ' (g : GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) : φ' (κ g) = φ g := by
    change φ (κ.symm (κ g)) = φ g
    rw [κ.symm_apply_apply]
  with_reducible_and_instances
    exact exists_twistedDistribution_ne_zero_of_equiv_comp (σ := σv) (σ' := σv') ε hε hε'
      (tensorCongr_autCongr_apply e σ (v.adicCompletion F))
      (P.localComponent w.1).representation (P'.localComponent q.1).representation
      c.toMonoidHom B₀ _ _ hident μ μ' rfl φ φ' hφ' hP' A'' hne'

end Langlands.TraceFormula
