import Langlands.TraceFormula.RestrictedTensor.Twisted
import Langlands.TraceFormula.RestrictedTensor.CharacterLocalOperator
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # Restricted tensor trace for a character trivial at infinity -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.RestrictedTensor

set_option backward.isDefEq.respectTransparency false

universe u uE uV

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (U : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : AdelicGroupPoints F G →* (E →L[ℂ] E))

local notation "Adeles" => AdelicGroupPoints F G
local notation "ιp" => fun p : Langlands.Global.FinitePlace F => ofPlace F G (Sum.inr p)

omit [IsAffine G.X.left] in
/-- A character intertwiner commutes with the projection onto the tail fixed vectors when the
character is trivial on the entire compact tail. -/
theorem tailProjection_commute_of_character (χ : Adeles →* ℂˣ) (J : E ≃ₗᵢ[ℂ] E)
    (hJ : ∀ a x, π a (J x) = (χ a : ℂ) • J (π a x)) (S : Finset (Langlands.Global.FinitePlace F))
    (hχ : ∀ a ∈ compactTail U S, χ a = 1) :
    J.toContinuousLinearEquiv.toContinuousLinearMap ∘L tailProjection U π S =
      tailProjection U π S ∘L J.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hcomm (a : Adeles) (ha : a ∈ compactTail U S) (x : E) :
      π a (J x) = J (π a x) := by rw [hJ, hχ a ha, Units.val_one, one_smul]
  refine comp_fixedProjection_of_isometry J.toContinuousLinearEquiv.toContinuousLinearMap
    J.symm.toContinuousLinearEquiv.toContinuousLinearMap J.norm_map J.apply_symm_apply
    (fun x hx k => ?_) (fun x hx k => ?_)
  · change π k.1 (J x) = J x
    rw [hcomm k.1 k.2]
    exact congrArg J (hx k)
  · change π k.1 (J.symm x) = J.symm x
    apply J.injective
    rw [← hcomm k.1 k.2, J.apply_symm_apply]
    exact hx k

variable [LocallyOfFiniteType G.X.hom]
  [∀ p : Langlands.Global.FinitePlace F, MeasurableSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Langlands.Global.FinitePlace F, BorelSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Langlands.Global.FinitePlace F, LocallyCompactSpace (PlaceGroupPoints F G (.inr p))]
  [∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr p))]
  (hUc : ∀ p, IsCompact (U p : Set (PlaceGroupPoints F G (.inr p))))
  (μp : ∀ p : Langlands.Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr p))) [∀ p, (μp p).IsHaarMeasure]
  (hπn : ∀ a x, ‖π a x‖ = ‖x‖) (hπc : ∀ x, Continuous fun a => π a x)
  {V : Langlands.Global.FinitePlace F → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (PlaceGroupPoints F G (.inr p)) (V p)}
  (hρ : ∀ p, IsAdmissible (ρ p)) (Ebad : Finset (Langlands.Global.FinitePlace F))
  (ψ : ∀ p, Module.Dual ℂ (V p)) (w : ∀ p, V p)
  (hirr : ∀ p, (ρ p).IsIrreducible)
  (hsep : ∀ p, OccurrencesSeparate π (ofPlace F G (.inr p)) (ρ p))
  (hψw : ∀ p, ψ p (w p) = 1)
  (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (w p)))
  (hunit : ∀ p, p ∉ Ebad → (ψ p).smulRight (w p) = Hecke.heckeAction (μp p) (ρ p) (hρ p).1
    (Hecke.HeckeAlgebra.normalizedIndicator (μp p) (U p) (hUc p)))

local notation "σ" => unitAction U μp π hπn hπc hρ Ebad ψ w hirr hsep he
local notation "M₀" => unitSpace U μp π hπn hπc hρ Ebad ψ w

include hψw hunit in
omit [LocallyOfFiniteType G.X.hom] in
private theorem smulRight_comp_symm_eq_of_commutes {p : Langlands.Global.FinitePlace F} (hp : p ∉ Ebad)
    (A : V p ≃ₗ[ℂ] V p) (hAw : A (w p) = w p)
    (hA : ∀ k ∈ U p, ∀ x, ρ p k (A x) = A (ρ p k x)) :
    (ψ p ∘ₗ A.symm.toLinearMap).smulRight (w p) = (ψ p).smulRight (w p) := by
  have h := isRankOneAt_of_eq_heckeAction (μp p) (hρ p).1 (U p) (hUc p) (hψw p) (hunit p hp)
  have h' : IsRankOneAt (ρ p) (U p) (ψ p ∘ₗ A.symm.toLinearMap) (w p) := by
    refine ⟨h.1, fun k hk => ?_⟩
    apply LinearMap.ext
    intro x
    change ψ p (A.symm (ρ p k x)) = ψ p (A.symm x)
    have hs : A.symm (ρ p k x) = ρ p k (A.symm x) := by
      apply A.injective
      rw [A.apply_symm_apply, ← hA k hk, A.apply_symm_apply]
    rw [hs]
    exact DFunLike.congr_fun (h.2 k hk) (A.symm x)
  have hAws : A.symm (w p) = w p := by rw [LinearEquiv.symm_apply_eq, hAw]
  rw [← smulRight_mul_heckeAction (μp p) (hρ p).1 (U p) (hUc p) h', ← hunit p hp,
    smulRight_mul_smulRight, LinearMap.comp_apply, LinearEquiv.coe_coe, hAws, hψw, one_smul]

open scoped Classical in
/-- The trace of the weighted factored operator has a single nonzero coefficient for all finite
sets containing `S` and all admissible tests. -/
def UnitCharacterTraceFactorization (I : E →L[ℂ] E) (A : ∀ p, V p ≃ₗ[ℂ] V p)
    (S : Finset (Langlands.Global.FinitePlace F)) (μinf : Measure (InfiniteAdelicGroupPoints F G)) (ν : Measure Adeles) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∀ places : Finset (Langlands.Global.FinitePlace F), S ⊆ places →
    ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf),
      IsTraceClass (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) →
      ∀ (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
        (hf : Integrable (fun g => finf (infinite F G g) *
          (∏ p : places, fs p.1 (atPlace F G (.inr p.1) g)) *
          Set.indicator {g' : Adeles | ∀ v, v ∉ places → atPlace F G (.inr v) g' ∈ U v}
            (fun _ => (1 : ℂ)) g) ν),
        IsTraceClass (Langlands.Analysis.integratedIsometricAction ν π hπn
          (fun x => (hπc x).aestronglyMeasurable) _ hf ∘L I) ∧
        operatorTrace (Langlands.Analysis.integratedIsometricAction ν π hπn
          (fun x => (hπc x).aestronglyMeasurable) _ hf ∘L I) =
          c * operatorTrace (unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf) *
            ∏ p ∈ places, Langlands.BaseChange.twistedDistribution (μp p) (ρ p) (hρ p)
              (A p).toLinearMap (fs p)

open scoped Classical in
include hUc hψw hunit in
/-- For a character trivial on the compact tail and at infinity, the archimedean compression
of the weighted intertwiner is a nonzero scalar if the unit action is irreducible. -/
theorem unitCharacterTraceFactorization (χ : Adeles →* ℂˣ) (J : E ≃ₗᵢ[ℂ] E)
    (hJ : ∀ a x, π a (J x) = (χ a : ℂ) • J (π a x))
    (A : ∀ p, V p ≃ₗ[ℂ] V p)
    (hA : ∀ p g x, ρ p g (A p x) = (χ (ιp p g) : ℂ) • A p (ρ p g x))
    (hχopen : ∀ p, IsOpen ((χ.comp (ιp p)).ker : Set (PlaceGroupPoints F G (.inr p))))
    {S : Finset (Langlands.Global.FinitePlace F)} (hS : Ebad ⊆ S) (hχtail : ∀ a ∈ compactTail U S, χ a = 1)
    (hχinf : ∀ a : InfiniteAdelicGroupPoints F G, χ (ofInfinite F G a) = 1)
    (hAw : ∀ p ∉ S, A p (w p) = w p) (hσ : IsTopologicallyIrreducible σ)
    (hint : IsUniformlyIntegral F G (extendFinite F G fun p => (U p).toSubgroup))
    (hev : ∀ g : Adeles, ∀ᶠ p : Langlands.Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr p) g ∈ U p)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (ν : Measure Adeles) [ν.IsHaarMeasure] (hμU : ∀ p ∉ Ebad, μp p (U p) = 1) :
    UnitCharacterTraceFactorization U π μp hπn hπc hρ Ebad ψ w hirr hsep he
      J.toContinuousLinearEquiv.toContinuousLinearMap A S μinf ν := by
  let I := J.toContinuousLinearEquiv.toContinuousLinearMap
  let Iinv := J.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let χp (p : Langlands.Global.FinitePlace F) := χ.comp (ιp p)
  let K (p : Langlands.Global.FinitePlace F) : OpenSubgroup (PlaceGroupPoints F G (.inr p)) :=
    ⟨(χp p).ker, hχopen p⟩
  have hAK (p : Langlands.Global.FinitePlace F) (k : PlaceGroupPoints F G (.inr p)) (hk : k ∈ K p) (x : V p) :
      ρ p k (A p x) = A p (ρ p k x) := by
    have hk' : χ (ιp p k) = 1 := hk
    rw [hA, hk', Units.val_one, one_smul]
  have hAp (p : Langlands.Global.FinitePlace F) : PreservesSmoothFiniteRank (ρ p) (A p) :=
    preservesSmoothFiniteRank_of_commutes_on_openSubgroup (K p) (A p) (hAK p)
  have hAs (p : Langlands.Global.FinitePlace F) : PreservesSmoothFiniteRank (ρ p) (A p).symm := by
    refine preservesSmoothFiniteRank_of_commutes_on_openSubgroup (K p) (A p).symm fun k hk x => ?_
    apply (A p).injective
    rw [← hAK p k hk, (A p).apply_symm_apply, (A p).apply_symm_apply]
  have hcov : ConjugatesLocalOperators μp π ιp hπn (continuous_ofPlace_orbit hπc)
      (fun p => (hρ p).1) A I := by
    intro p z hz
    exact localOperator_characterTwist (μp p) π (ιp p) hπn (continuous_ofPlace_orbit hπc p)
      (hρ p).1 (hsep p) (χp p) I (fun g x => hJ (ιp p g) x) (A p) (hA p)
      (isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) hz)
      (isHeckeOperator_of_isSmoothFiniteRank (μp p) (hρ p) (hirr p) ((hAp p).1 hz))
  have hRank (p : Langlands.Global.FinitePlace F) (hp : p ∉ S) :
      (ψ p ∘ₗ (A p).symm.toLinearMap).smulRight (w p) = (ψ p).smulRight (w p) := by
    refine smulRight_comp_symm_eq_of_commutes U hUc μp hρ Ebad ψ w hψw hunit
      (fun h => hp (hS h)) (A p) (hAw p hp) fun k hk x => ?_
    exact hAK p k (hχtail _ (ofPlace_mem_compactTail U hp hk)) x
  let D := unitTwistAction_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w
    hirr hsep hψw he hunit A hAp hS I
  let Dinv := unitTwistAction_of_preservesSmoothFiniteRank U hUc μp π hπn hπc hρ Ebad ψ w
    hirr hsep hψw he hunit (fun p => (A p).symm) hAs hS Iinv
  have hmul := unitTwist_comp_unitTwist_of_localCovariance U μp π hπn hπc hρ ψ w
    hirr hsep hψw he A hAp hAs S I Iinv hcov
    (tailProjection_commute_of_character U π χ J hJ S hχtail)
    (ContinuousLinearMap.ext J.apply_symm_apply)
  rw [unitProjection_eq_of_subset U hUc μp π hπn hπc hρ Ebad ψ w hirr hsep he hunit hS] at hmul
  have hRight (m : M₀) : D (Dinv m) = m := by
    apply Subtype.ext
    change (unitTwist U μp π hπn hπc hρ ψ w A S I ∘L
      unitTwist U μp π hπn hπc hρ ψ w (fun p => (A p).symm) S Iinv) m = m
    rw [hmul]
    exact unitProjection_apply_of_mem U μp π hπn hπc hρ Ebad ψ w m.2
  have hInf (g : InfiniteAdelicGroupPoints F G) :
      I ∘L π (ofInfinite F G g) = π (ofInfinite F G g) ∘L I := by
    apply ContinuousLinearMap.ext
    intro x
    change J (π (ofInfinite F G g) x) = π (ofInfinite F G g) (J x)
    rw [hJ, hχinf g, Units.val_one, one_smul]
  have hDcomm (g : InfiniteAdelicGroupPoints F G) : Commute D (σ g) := by
    change D ∘L σ g = σ g ∘L D
    apply ContinuousLinearMap.ext
    intro m
    apply Subtype.ext
    change unitTwist U μp π hπn hπc hρ ψ w A S I (π (ofInfinite F G g) m) =
      π (ofInfinite F G g) (unitTwist U μp π hπn hπc hρ ψ w A S I m)
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      unitTwist_ofInfinite_of_preservesSmoothFiniteRank U μp π hπn hπc hρ ψ w hirr hsep he
        A hAp S I (MulEquiv.refl _) hInf g]
    rfl
  obtain ⟨d, hd⟩ := exists_eq_scalar_of_unitary_commute σ
    (fun g => inner_map_map_of_norm _ (unitAction_norm U μp π hπn hπc hρ Ebad ψ w hirr hsep he g))
    hσ D hDcomm
  have hd0 : d ≠ 0 := by
    let : Nontrivial M₀ := hσ.1
    obtain ⟨m, hm⟩ := exists_ne (0 : M₀)
    intro hd'
    have h := hRight m
    rw [hd, hd', zero_smul, zero_apply] at h
    exact hm h.symm
  obtain ⟨κ, hκ, htr⟩ := exists_unitTwistedTrace_factorization_of_localCovariance U hUc μp π
    hπn hπc hρ Ebad ψ w hirr hsep hψw he hunit I A hAp hcov hS hRank hint hev μinf ν hμU
  refine ⟨(κ : ℂ) * d, mul_ne_zero (by exact_mod_cast hκ.ne') hd0, ?_⟩
  intro places hplaces finf hfinf hTC fs hf
  obtain ⟨hweighted, htrace⟩ := htr places hplaces finf hfinf hTC fs hf
  refine ⟨hweighted, ?_⟩
  let X := unitIntegrated U μp π hπn hπc hρ Ebad ψ w hirr hsep he μinf finf hfinf
  have hXD : X ∘L D = d • X := by
    rw [hd]
    apply ContinuousLinearMap.ext
    intro m
    simp
  change _ = (κ : ℂ) * operatorTrace (X ∘L D) * _ at htrace
  rw [hXD, operatorTrace_smul d X hTC] at htrace
  simpa only [mul_assoc] using htrace

end Langlands.TraceFormula.RestrictedTensor
