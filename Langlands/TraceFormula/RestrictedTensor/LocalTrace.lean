import Langlands.TraceFormula.RestrictedTensor.LocalOperator
import Langlands.Analysis.OperatorTraceProof
import Langlands.LinearAlgebra.FiniteRankTrace

/-!
# Traces of products of local operators

Let `ρ` be an irreducible admissible representation of a second countable topological group
`Gv` with a Haar measure, let `π` be a norm-preserving action of a group `A` on a Hilbert space
`E`, and let `ι : Gv → A` be a homomorphism with continuous orbit maps, such that the
occurrences of `ρ` in `E` separate operators. Let `Y = localOperator`.

* `localOperator_trace`: let `e = ψ ⊗ u` satisfy `IsSmoothFiniteRank` with `ψ u = 1`, let `Aρ`
  be a `θ`-twisted automorphism of `ρ`, let `L` satisfy `L ∘ Y z = Y (Aρ z Aρ⁻¹) ∘ L` for
  every `z` with `IsSmoothFiniteRank ρ z`, and
  assume `Y z ∘ L` is trace class for every `z` with `IsSmoothFiniteRank ρ z` and `e ∘ z = z`.
  Then for every `y` with `IsSmoothFiniteRank ρ y`,
  `Y y ∘ L` is trace class with trace `tr (y ∘ Aρ) · tr (Y e' ∘ L)`, where
  `e' = (ψ ∘ Aρ⁻¹) ⊗ u`.
* `localProd_trace`: the same over a finite list of places without repetitions, when the
  actions at distinct places commute, for the product `localProd` of local operators, by
  induction on the list.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.RestrictedTensor

universe uA uG uE uV uI

section Trace

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite sum of trace-class operators is trace class, with the sum of the traces as
trace. -/
theorem isTraceClass_sum_and_trace {Ix : Type*} (s : Finset Ix) (T : Ix → E →L[ℂ] E)
    (hT : ∀ i ∈ s, IsTraceClass (T i)) :
    IsTraceClass (∑ i ∈ s, T i) ∧ operatorTrace (∑ i ∈ s, T i) = ∑ i ∈ s, operatorTrace (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isTraceClass_zero, operatorTrace_zero]
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hT i (Finset.mem_insert_of_mem hi)
    have ha' := hT a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨isTraceClass_add _ _ ha' h1, by rw [operatorTrace_add _ _ ha' h1, h2]⟩

/-- Cyclicity for a trace-class right factor. -/
theorem operatorTrace_comp_comm (X T : E →L[ℂ] E) (hT : IsTraceClass T) :
    IsTraceClass (X ∘L T) ∧ IsTraceClass (T ∘L X) ∧
      operatorTrace (X ∘L T) = operatorTrace (T ∘L X) := by
  obtain ⟨h1, h2, h3⟩ := operatorTraceCyclicity E E T X (ContinuousLinearMap.id ℂ E) hT
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Trace

section Smooth

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}

/-- The composite of two smooth finite-rank endomorphisms is smooth of finite rank. -/
theorem IsSmoothFiniteRank.comp {y z : Module.End ℂ V} (hy : IsSmoothFiniteRank ρ y)
    (hz : IsSmoothFiniteRank ρ z) : IsSmoothFiniteRank ρ (y ∘ₗ z) := by
  obtain ⟨K, hK, -, hrange⟩ := hy
  obtain ⟨K', hK', hinv', -⟩ := hz
  refine ⟨K ⊓ K', hK.inter_right K'.isClosed, fun k hk => ?_, fun v => ?_⟩
  · rw [LinearMap.comp_assoc, hinv' k hk.2]
  · exact (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk =>
      (mem_fixedVectors_iff (ρ := ρ)).mp (hrange (z v)) k hk.1

/-- Precomposing a smooth finite-rank endomorphism with the inverse of a twisted automorphism
keeps it smooth of finite rank. -/
theorem IsSmoothFiniteRank.comp_symm (θ : Gv ≃ₜ* Gv) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, Aρ (ρ g x) = ρ (θ g) (Aρ x)) {y : Module.End ℂ V}
    (hy : IsSmoothFiniteRank ρ y) : IsSmoothFiniteRank ρ (y ∘ₗ Aρ.symm.toLinearMap) := by
  obtain ⟨K, hK, hinv, hrange⟩ := hy
  let K' : OpenSubgroup Gv := OpenSubgroup.comap (θ.symm : Gv →* Gv) θ.symm.continuous K
  have hK'c : IsCompact (K' : Set Gv) := (θ.symm.toHomeomorph.isCompact_preimage).mpr hK
  have hAinv : ∀ g x, Aρ.symm (ρ g x) = ρ (θ.symm g) (Aρ.symm x) := by
    intro g x
    apply Aρ.injective
    rw [Aρ.apply_symm_apply, hA, ContinuousMulEquiv.apply_symm_apply, Aρ.apply_symm_apply]
  refine ⟨K ⊓ K', hK.inter_right K'.isClosed, fun k hk => ?_, fun v => ?_⟩
  · ext x
    have hk' : θ.symm k ∈ K := hk.2
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hAinv, ← LinearMap.comp_apply y (ρ (θ.symm k)), hinv _ hk']
  · exact (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk =>
      (mem_fixedVectors_iff (ρ := ρ)).mp (hrange _) k hk.1

/-- Conjugation by a linear equivalence and right composition by its inverse preserve
smooth finite rank for the given representation. -/
def PreservesSmoothFiniteRank (ρ : Representation ℂ Gv V) (Aρ : V ≃ₗ[ℂ] V) : Prop :=
  (∀ ⦃y : Module.End ℂ V⦄, IsSmoothFiniteRank ρ y →
    IsSmoothFiniteRank ρ (Aρ.toLinearMap ∘ₗ y ∘ₗ Aρ.symm.toLinearMap)) ∧
  (∀ ⦃y : Module.End ℂ V⦄, IsSmoothFiniteRank ρ y →
    IsSmoothFiniteRank ρ (y ∘ₗ Aρ.symm.toLinearMap))

/-- A continuous group automorphism transports the compact open subgroups witnessing
smooth finite rank. -/
theorem preservesSmoothFiniteRank_of_groupAutomorphism (θ : Gv ≃ₜ* Gv) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, Aρ (ρ g x) = ρ (θ g) (Aρ x)) : PreservesSmoothFiniteRank ρ Aρ := by
  constructor
  · intro y hy
    exact hy.conj θ Aρ hA
  · intro y hy
    exact hy.comp_symm θ Aρ hA

omit [IsTopologicalGroup Gv] in
/-- Precomposing the functional of a smooth rank-one map with the inverse equivalence
preserves smooth finite rank. -/
theorem PreservesSmoothFiniteRank.smulRight_comp_symm {Aρ : V ≃ₗ[ℂ] V}
    (hA : PreservesSmoothFiniteRank ρ Aρ) {ψ : Module.Dual ℂ V} {u : V}
    (he : IsSmoothFiniteRank ρ (ψ.smulRight u)) :
    IsSmoothFiniteRank ρ ((ψ ∘ₗ Aρ.symm.toLinearMap).smulRight u) := by
  have heq : (ψ.smulRight u) ∘ₗ Aρ.symm.toLinearMap = (ψ ∘ₗ Aρ.symm.toLinearMap).smulRight u := by
    ext v
    simp [LinearMap.smulRight_apply]
  rw [← heq]
  exact hA.2 he

/-- Twisting the functional of a smooth rank-one endomorphism `ψ ⊗ u` by the inverse of a
twisted automorphism keeps it smooth. -/
theorem IsSmoothFiniteRank.smulRight_comp_symm (θ : Gv ≃ₜ* Gv) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, Aρ (ρ g x) = ρ (θ g) (Aρ x)) {ψ : Module.Dual ℂ V} {u : V}
    (he : IsSmoothFiniteRank ρ (ψ.smulRight u)) :
    IsSmoothFiniteRank ρ ((ψ ∘ₗ Aρ.symm.toLinearMap).smulRight u) :=
  (preservesSmoothFiniteRank_of_groupAutomorphism θ Aρ hA).smulRight_comp_symm he

theorem IsSmoothFiniteRank.add {y z : Module.End ℂ V} (hy : IsSmoothFiniteRank ρ y)
    (hz : IsSmoothFiniteRank ρ z) : IsSmoothFiniteRank ρ (y + z) := by
  obtain ⟨K, hK, hinv, hrange⟩ := hy
  obtain ⟨K', hK', hinv', hrange'⟩ := hz
  refine ⟨K ⊓ K', hK.inter_right K'.isClosed, fun k hk => ?_, fun v => ?_⟩
  · rw [LinearMap.add_comp, hinv k hk.1, hinv' k hk.2]
  · refine (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk => ?_
    rw [LinearMap.add_apply, map_add, (mem_fixedVectors_iff (ρ := ρ)).mp (hrange v) k hk.1,
      (mem_fixedVectors_iff (ρ := ρ)).mp (hrange' v) k hk.2]

end Smooth

section OnePlace

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] (μ : Measure Gv)
  [μ.IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ x, Continuous fun y => π (ι y) x)

omit [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] in
/-- The vector and the functional of a smooth rank-one endomorphism `ψ ⊗ u` with `ψ u = 1`
are smooth for a common compact open subgroup. -/
theorem IsSmoothFiniteRank.rankOne_parts {ψ : Module.Dual ℂ V} {u : V} (hψu : ψ u = 1)
    (he : IsSmoothFiniteRank ρ (ψ.smulRight u)) :
    ∃ K : OpenSubgroup Gv, IsCompact (K : Set Gv) ∧ u ∈ fixedVectors ρ K.toSubgroup ∧
      ∀ k ∈ K, ψ ∘ₗ ρ k = ψ := by
  obtain ⟨K, hK, hinv, hrange⟩ := he
  refine ⟨K, hK, ?_, fun k hk => ?_⟩
  · simpa [LinearMap.smulRight_apply, hψu] using hrange u
  · ext v
    have h := congrArg (fun T : Module.End ℂ V => ψ (T v)) (hinv k hk)
    simpa [LinearMap.smulRight_apply, hψu] using h

variable (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hsep : OccurrencesSeparate π ι ρ)

include hsep hirr in
/-- **One-place trace factorization.** Let `Aρ` preserve smooth finite rank and `L` be a
bounded operator with `L ∘ Y z = Y (Aρ z Aρ⁻¹) ∘ L` for all smooth finite-rank `z`. Let
`e = ψ ⊗ u` be smooth of finite rank with `ψ u = 1`, and assume `Y z ∘ L` is trace class for
every smooth finite-rank `z` with `e ∘ z = z`. Then for smooth finite-rank `y`, with `T` the
finite-rank endomorphism `y ∘ Aρ`, the operator `Y y ∘ L` is trace class with trace
`tr T · tr (Y e' ∘ L)`, where `e' = (ψ ∘ Aρ⁻¹) ⊗ u`. -/
theorem localOperator_trace_of_preservesSmoothFiniteRank (Aρ : V ≃ₗ[ℂ] V)
    (hA : PreservesSmoothFiniteRank ρ Aρ) (L : E →L[ℂ] E)
    (hL : ∀ z, IsSmoothFiniteRank ρ z →
      L ∘L localOperator μ π ι hπnorm hcont hρ.1 z =
        localOperator μ π ι hπnorm hcont hρ.1 (Aρ.toLinearMap ∘ₗ z ∘ₗ Aρ.symm.toLinearMap) ∘L L)
    {ψ : Module.Dual ℂ V} {u : V} (hψu : ψ u = 1) (he : IsSmoothFiniteRank ρ (ψ.smulRight u))
    (hTC : ∀ z, IsSmoothFiniteRank ρ z → ψ.smulRight u ∘ₗ z = z →
      IsTraceClass (localOperator μ π ι hπnorm hcont hρ.1 z ∘L L))
    {y : Module.End ℂ V} (hy : IsSmoothFiniteRank ρ y) (T : finiteRankEnd V)
    (hT : T.val = y ∘ₗ Aρ.toLinearMap) :
    IsTraceClass (localOperator μ π ι hπnorm hcont hρ.1 y ∘L L) ∧
      operatorTrace (localOperator μ π ι hπnorm hcont hρ.1 y ∘L L) =
        FiniteRankEnd.trace T * operatorTrace (localOperator μ π ι hπnorm hcont hρ.1
          ((ψ ∘ₗ Aρ.symm.toLinearMap).smulRight u) ∘L L) := by
  classical
  let Y := localOperator μ π ι hπnorm hcont hρ.1
  have hH : ∀ {z}, IsSmoothFiniteRank ρ z → IsHeckeOperator μ ρ hρ.1 z := fun hz =>
    isHeckeOperator_of_isSmoothFiniteRank μ hρ hirr hz
  obtain ⟨K₀, hK₀, hu, hψinv⟩ := IsSmoothFiniteRank.rankOne_parts hψu he
  obtain ⟨K, hK, n, w, φ, hw, hφ, hsum⟩ := hy.eq_sum hρ
  let K' := K ⊓ K₀
  have hK' : IsCompact (K' : Set Gv) := hK.inter_right K₀.isClosed
  have hfix : ∀ {K₁ K₂ : OpenSubgroup Gv}, K₂ ≤ K₁ → ∀ {x : V},
      x ∈ fixedVectors ρ K₁.toSubgroup → x ∈ fixedVectors ρ K₂.toSubgroup := fun h _ hx =>
    (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk => (mem_fixedVectors_iff (ρ := ρ)).mp hx k (h hk)
  let a (i : Fin n) : Module.End ℂ V := ψ.smulRight (w i)
  let b (i : Fin n) : Module.End ℂ V := (φ i).smulRight u
  let e' : Module.End ℂ V := (ψ ∘ₗ Aρ.symm.toLinearMap).smulRight u
  let c (i : Fin n) : ℂ := φ i (Aρ (w i))
  have ha : ∀ i, IsSmoothFiniteRank ρ (a i) := fun i =>
    isSmoothFiniteRank_smulRight K' hK' (hfix inf_le_left (hw i)) ψ
      fun k hk => hψinv k hk.2
  have hb : ∀ i, IsSmoothFiniteRank ρ (b i) := fun i =>
    isSmoothFiniteRank_smulRight K' hK' (hfix inf_le_right hu) (φ i) fun k hk => hφ i k hk.1
  have he' : IsSmoothFiniteRank ρ e' := hA.smulRight_comp_symm he
  have hab : ∀ i, a i * b i = (φ i).smulRight (w i) := fun i => by
    ext v
    simp [a, b, LinearMap.smulRight_apply, hψu]
  have heb : ∀ i, ψ.smulRight u ∘ₗ b i = b i := fun i => by
    ext v
    simp [b, LinearMap.smulRight_apply, hψu]
  have hee' : ψ.smulRight u ∘ₗ e' = e' := by
    ext v
    simp [e', LinearMap.smulRight_apply, hψu]
  have hbAa : ∀ i, b i * (Aρ.toLinearMap ∘ₗ a i ∘ₗ Aρ.symm.toLinearMap) = c i • e' := fun i => by
    ext v
    simp [a, b, c, e', LinearMap.smulRight_apply, smul_smul, mul_comm]
  have hAa : ∀ i, IsSmoothFiniteRank ρ (Aρ.toLinearMap ∘ₗ a i ∘ₗ Aρ.symm.toLinearMap) :=
    fun i => hA.1 (ha i)
  -- the summands are trace class
  have hbL : ∀ i, IsTraceClass (Y (b i) ∘L L) := fun i => hTC _ (hb i) (heb i)
  have he'L : IsTraceClass (Y e' ∘L L) := hTC _ he' hee'
  have hyprod : Y y = ∑ i, Y (a i) ∘L Y (b i) := by
    have hy' : y = ∑ i, a i * b i := by
      rw [hsum]
      exact Finset.sum_congr rfl fun i _ => (hab i).symm
    rw [hy']
    exact (localOperator_sum μ π ι hπnorm hcont hρ.1 hsep (fun i => a i * b i) fun i =>
      hH ((ha i).comp (hb i))).trans (Finset.sum_congr rfl fun i _ =>
      localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (hH (ha i)) (hH (hb i)))
  have hsumL : Y y ∘L L = ∑ i, Y (a i) ∘L (Y (b i) ∘L L) := by
    rw [hyprod]
    ext x
    simp
  have hterm : ∀ i, IsTraceClass (Y (a i) ∘L (Y (b i) ∘L L)) ∧
      operatorTrace (Y (a i) ∘L (Y (b i) ∘L L)) = c i * operatorTrace (Y e' ∘L L) := by
    intro i
    obtain ⟨h1, -, h3⟩ := operatorTrace_comp_comm (Y (a i)) _ (hbL i)
    refine ⟨h1, ?_⟩
    rw [h3]
    have hswap : (Y (b i) ∘L L) ∘L Y (a i) = c i • (Y e' ∘L L) := by
      rw [ContinuousLinearMap.comp_assoc, hL _ (ha i), ← ContinuousLinearMap.comp_assoc,
        ← localOperator_mul μ π ι hπnorm hcont hρ.1 hsep (hH (hb i)) (hH (hAa i)), hbAa,
        localOperator_smul μ π ι hπnorm hcont hρ.1 hsep _ (hH he'),
        ContinuousLinearMap.smul_comp]
    rw [hswap, operatorTrace_smul _ _ he'L]
  have htotal := isTraceClass_sum_and_trace Finset.univ
    (fun i => Y (a i) ∘L (Y (b i) ∘L L)) fun i _ => (hterm i).1
  refine ⟨hsumL ▸ htotal.1, ?_⟩
  change operatorTrace (Y y ∘L L) = _ * operatorTrace (Y e' ∘L L)
  rw [hsumL, htotal.2]
  have htr : FiniteRankEnd.trace T = ∑ i, c i := by
    have hTsum : T = ∑ i, FiniteRankEnd.rankOne (φ i ∘ₗ Aρ.toLinearMap) (w i) := by
      apply Subtype.ext
      rw [hT, Submodule.coe_sum]
      ext v
      simp [hsum, FiniteRankEnd.rankOne_apply, LinearMap.sum_apply]
    rw [hTsum, map_sum]
    simp [FiniteRankEnd.trace_rankOne, c]
  rw [htr, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (hterm i).2

include hsep hirr in
/-- One-place trace factorization for a continuous group automorphism. -/
theorem localOperator_trace (θ : Gv ≃ₜ* Gv) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, Aρ (ρ g x) = ρ (θ g) (Aρ x)) (L : E →L[ℂ] E)
    (hL : ∀ z, IsSmoothFiniteRank ρ z →
      L ∘L localOperator μ π ι hπnorm hcont hρ.1 z =
        localOperator μ π ι hπnorm hcont hρ.1 (Aρ.toLinearMap ∘ₗ z ∘ₗ Aρ.symm.toLinearMap) ∘L L)
    {ψ : Module.Dual ℂ V} {u : V} (hψu : ψ u = 1) (he : IsSmoothFiniteRank ρ (ψ.smulRight u))
    (hTC : ∀ z, IsSmoothFiniteRank ρ z → ψ.smulRight u ∘ₗ z = z →
      IsTraceClass (localOperator μ π ι hπnorm hcont hρ.1 z ∘L L))
    {y : Module.End ℂ V} (hy : IsSmoothFiniteRank ρ y) (T : finiteRankEnd V)
    (hT : T.val = y ∘ₗ Aρ.toLinearMap) :
    IsTraceClass (localOperator μ π ι hπnorm hcont hρ.1 y ∘L L) ∧
      operatorTrace (localOperator μ π ι hπnorm hcont hρ.1 y ∘L L) =
        FiniteRankEnd.trace T * operatorTrace (localOperator μ π ι hπnorm hcont hρ.1
          ((ψ ∘ₗ Aρ.symm.toLinearMap).smulRight u) ∘L L) :=
  localOperator_trace_of_preservesSmoothFiniteRank μ π ι hπnorm hcont hρ hirr hsep Aρ
    (preservesSmoothFiniteRank_of_groupAutomorphism θ Aρ hA) L hL hψu he hTC hy T hT

end OnePlace

section ListProd

variable {A : Type uA} [Group A]
variable {Pl : Type uI} [DecidableEq Pl]
variable {Gv : Pl → Type uG} [∀ p, Group (Gv p)] [∀ p, TopologicalSpace (Gv p)]
  [∀ p, IsTopologicalGroup (Gv p)] [∀ p, MeasurableSpace (Gv p)] [∀ p, BorelSpace (Gv p)]
  [∀ p, SecondCountableTopology (Gv p)] (μ : ∀ p, Measure (Gv p)) [∀ p, (μ p).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : ∀ p, Gv p →* A)
variable {V : Pl → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (Gv p) (V p)}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ p x, Continuous fun y => π (ι p y) x)
variable (hρ : ∀ p, IsSmooth (ρ p))

/-- The product, in the order of a list of places, of the local operators of a family of local
endomorphisms. -/
def localProd (l : List Pl) (z : ∀ p, Module.End ℂ (V p)) : E →L[ℂ] E :=
  (l.map fun p => localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) (z p)).prod

omit [DecidableEq Pl] in
theorem localProd_nil (z : ∀ p, Module.End ℂ (V p)) :
    localProd μ π ι hπnorm hcont hρ [] z = 1 := rfl

omit [DecidableEq Pl] in
theorem localProd_cons (p : Pl) (l : List Pl) (z : ∀ p, Module.End ℂ (V p)) :
    localProd μ π ι hπnorm hcont hρ (p :: l) z =
      localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) (z p) ∘L
        localProd μ π ι hπnorm hcont hρ l z := by
  simp [localProd, ContinuousLinearMap.mul_def]

omit [DecidableEq Pl] in
theorem localProd_congr {l : List Pl} {z z' : ∀ p, Module.End ℂ (V p)}
    (h : ∀ p ∈ l, z p = z' p) :
    localProd μ π ι hπnorm hcont hρ l z = localProd μ π ι hπnorm hcont hρ l z' := by
  unfold localProd
  congr 1
  exact List.map_congr_left fun p hp => by rw [h p hp]

variable (hsep : ∀ p, OccurrencesSeparate π (ι p) (ρ p))
variable (hcomm : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g))

omit [DecidableEq Pl] in
include hsep hcomm in
/-- Local operators of Hecke operators at distinct places commute. -/
theorem localOperator_commute_of_ne {p q : Pl} (hpq : p ≠ q) {w : Module.End ℂ (V p)}
    {w' : Module.End ℂ (V q)} (hw : IsHeckeOperator (μ p) (ρ p) (hρ p) w)
    (hw' : IsHeckeOperator (μ q) (ρ q) (hρ q) w') :
    localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) w ∘L
        localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q) w' =
      localOperator (μ q) π (ι q) hπnorm (hcont q) (hρ q) w' ∘L
        localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) w :=
  localOperator_commute (μ q) π (ι q) hπnorm (hcont q) (hρ q) (hsep q) hw' _ fun h =>
    (localOperator_commute (μ p) π (ι p) hπnorm (hcont p) (hρ p) (hsep p) hw (π (ι q h))
      fun g => hcomm q p (Ne.symm hpq) h g).symm

omit [DecidableEq Pl] in
include hsep hcomm in
/-- The local operator of a Hecke operator at a place off a list commutes with the product
over the list of the local operators of Hecke operators. -/
theorem localOperator_comp_localProd {p : Pl} {l : List Pl} (hp : p ∉ l)
    {w : Module.End ℂ (V p)} (hw : IsHeckeOperator (μ p) (ρ p) (hρ p) w)
    {z : ∀ q, Module.End ℂ (V q)} (hz : ∀ q ∈ l, IsHeckeOperator (μ q) (ρ q) (hρ q) (z q)) :
    localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) w ∘L
        localProd μ π ι hπnorm hcont hρ l z =
      localProd μ π ι hπnorm hcont hρ l z ∘L
        localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) w := by
  have h : Commute (localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p) w)
      (localProd μ π ι hπnorm hcont hρ l z) := by
    refine Commute.list_prod_right _ _ fun X hX => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hX
    exact localOperator_commute_of_ne μ π ι hπnorm hcont hρ hsep hcomm
      (show p ≠ q from fun h => hp (h ▸ hq)) hw (hz q hq)
  exact h

end ListProd

section ListTrace

variable {A : Type uA} [Group A]
variable {Pl : Type uI} [DecidableEq Pl]
variable {Gv : Pl → Type uG} [∀ p, Group (Gv p)] [∀ p, TopologicalSpace (Gv p)]
  [∀ p, IsTopologicalGroup (Gv p)] [∀ p, MeasurableSpace (Gv p)] [∀ p, BorelSpace (Gv p)]
  [∀ p, SecondCountableTopology (Gv p)] (μ : ∀ p, Measure (Gv p)) [∀ p, (μ p).IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : ∀ p, Gv p →* A)
variable {V : Pl → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  {ρ : ∀ p, Representation ℂ (Gv p) (V p)}
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ p x, Continuous fun y => π (ι p y) x)
variable (hρ : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
variable (hsep : ∀ p, OccurrencesSeparate π (ι p) (ρ p))
variable (hcomm : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g))

include hirr hsep hcomm in
/-- **Trace factorization over a list of places.** Let `L` satisfy, at every place `p` of a
list `l` without repetitions, the twisted commutation `L ∘ Y z = Y (Aρ z Aρ⁻¹) ∘ L` with the
local operators `Y` of smooth finite-rank `z`, and assume `(∏_{p ∈ l} Y (z p)) ∘ L` is trace class
for every family `z` such that, for all `p ∈ l`, `IsSmoothFiniteRank (ρ p) (z p)` and
`e p ∘ z p = z p`, where `e p = ψ p ⊗ u p` are smooth rank-one with `ψ p (u p) = 1`. Then for
`y p` with `IsSmoothFiniteRank (ρ p) (y p)`, `(∏_{p ∈ l} Y (y p)) ∘ L` is trace class with
trace `∏_{p ∈ l} tr (y p ∘ Aρ p) · tr ((∏_{p ∈ l} Y (e' p)) ∘ L)`, `e' p = (ψ p ∘ Aρ p⁻¹) ⊗ u p`. -/
theorem localProd_trace_of_preservesSmoothFiniteRank (Aρ : ∀ p, V p ≃ₗ[ℂ] V p)
    (hA : ∀ p, PreservesSmoothFiniteRank (ρ p) (Aρ p))
    {ψ : ∀ p, Module.Dual ℂ (V p)} {u : ∀ p, V p} (hψu : ∀ p, ψ p (u p) = 1)
    (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (u p)))
    {y : ∀ p, Module.End ℂ (V p)} (T : ∀ p, finiteRankEnd (V p)) (l : List Pl)
    (hy : ∀ p ∈ l, IsSmoothFiniteRank (ρ p) (y p))
    (hT : ∀ p ∈ l, (T p).val = y p ∘ₗ (Aρ p).toLinearMap) (hl : l.Nodup) (L : E →L[ℂ] E)
    (hL : ∀ p ∈ l, ∀ z, IsSmoothFiniteRank (ρ p) z →
      L ∘L localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p).1 z =
        localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p).1
          ((Aρ p).toLinearMap ∘ₗ z ∘ₗ (Aρ p).symm.toLinearMap) ∘L L)
    (hTC : ∀ z : ∀ p, Module.End ℂ (V p),
      (∀ p ∈ l, IsSmoothFiniteRank (ρ p) (z p) ∧ (ψ p).smulRight (u p) ∘ₗ z p = z p) →
      IsTraceClass (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l z ∘L L)) :
    IsTraceClass (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l y ∘L L) ∧
      operatorTrace (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l y ∘L L) =
        (l.map fun p => FiniteRankEnd.trace (T p)).prod *
          operatorTrace (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l
            (fun p => (ψ p ∘ₗ (Aρ p).symm.toLinearMap).smulRight (u p)) ∘L L) := by
  classical
  let hs : ∀ p, IsSmooth (ρ p) := fun p => (hρ p).1
  let Y : ∀ p, Module.End ℂ (V p) → E →L[ℂ] E := fun p =>
    localOperator (μ p) π (ι p) hπnorm (hcont p) (hs p)
  let e' : ∀ p, Module.End ℂ (V p) := fun p => (ψ p ∘ₗ (Aρ p).symm.toLinearMap).smulRight (u p)
  have hH : ∀ {p} {z : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) z →
      IsHeckeOperator (μ p) (ρ p) (hs p) z := fun hz =>
    isHeckeOperator_of_isSmoothFiniteRank (μ _) (hρ _) (hirr _) hz
  have he' : ∀ p, IsSmoothFiniteRank (ρ p) (e' p) := fun p =>
    (hA p).smulRight_comp_symm (he p)
  have hee' : ∀ p, (ψ p).smulRight (u p) ∘ₗ e' p = e' p := fun p => by
    ext v
    simp [e', LinearMap.smulRight_apply, hψu]
  induction l generalizing L with
  | nil =>
    refine ⟨hTC y (by simp), ?_⟩
    simp [localProd_nil]
  | cons p l ih =>
    obtain ⟨hp, hl'⟩ := List.nodup_cons.mp hl
    have hy' : ∀ q ∈ l, IsSmoothFiniteRank (ρ q) (y q) := fun q hq =>
      hy q (List.mem_cons_of_mem p hq)
    have hT' : ∀ q ∈ l, (T q).val = y q ∘ₗ (Aρ q).toLinearMap := fun q hq =>
      hT q (List.mem_cons_of_mem p hq)
    -- commutation of a local operator at `p` with products over `l`
    have hcommp : ∀ {w : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) w →
        ∀ {z : ∀ q, Module.End ℂ (V q)}, (∀ q ∈ l, IsSmoothFiniteRank (ρ q) (z q)) →
        Y p w ∘L localProd μ π ι hπnorm hcont hs l z =
          localProd μ π ι hπnorm hcont hs l z ∘L Y p w := fun {_} hw {_} hz =>
      localOperator_comp_localProd μ π ι hπnorm hcont hs hsep hcomm hp (hH hw)
        fun q hq => hH (hz q hq)
    -- the induction hypothesis applies to `Y p w ∘ L` for `w` absorbed by `e p`
    have hstep : ∀ {w : Module.End ℂ (V p)}, IsSmoothFiniteRank (ρ p) w →
        (ψ p).smulRight (u p) ∘ₗ w = w →
        IsTraceClass (localProd μ π ι hπnorm hcont hs l y ∘L (Y p w ∘L L)) ∧
          operatorTrace (localProd μ π ι hπnorm hcont hs l y ∘L (Y p w ∘L L)) =
            (l.map fun p => FiniteRankEnd.trace (T p)).prod *
              operatorTrace (localProd μ π ι hπnorm hcont hs l e' ∘L (Y p w ∘L L)) := by
      intro w hw hew
      refine ih hy' hT' hl' (Y p w ∘L L) (fun q hq z hz => ?_) (fun z hz => ?_)
      · have hqp : q ≠ p := fun h => hp (h ▸ hq)
        rw [ContinuousLinearMap.comp_assoc, hL q (List.mem_cons_of_mem p hq) z hz,
          ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc]
        congr 1
        exact localOperator_commute_of_ne μ π ι hπnorm hcont hs hsep hcomm hqp.symm (hH hw)
          (hH ((hA q).1 hz))
      · have h := hTC (Function.update z p w) fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · simpa using ⟨hw, hew⟩
          · have hqp : q ≠ p := fun h => hp (h ▸ hq)
            simpa [Function.update_of_ne hqp] using hz q hq
        rw [localProd_cons, Function.update_self,
          localProd_congr μ π ι hπnorm hcont hs (z' := z) fun q hq => by
            have hqp : q ≠ p := fun h => hp (h ▸ hq)
            simp [Function.update_of_ne hqp],
          ContinuousLinearMap.comp_assoc] at h
        rw [← ContinuousLinearMap.comp_assoc, ← hcommp hw fun q hq => (hz q hq).1,
          ContinuousLinearMap.comp_assoc]
        exact h
    -- peel off the place `p`
    have hone := localOperator_trace_of_preservesSmoothFiniteRank (μ p) π (ι p) (hcont := hcont p) hπnorm (hρ p) (hirr p)
      (hsep p) (Aρ p) (hA p) (localProd μ π ι hπnorm hcont hs l y ∘L L)
      (fun z hz => by
        rw [ContinuousLinearMap.comp_assoc, hL p (List.mem_cons_self) z hz,
          ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc]
        congr 1
        exact (hcommp ((hA p).1 hz) hy').symm)
      (hψu p) (he p)
      (fun z hz hez => by
        have h := (hstep hz hez).1
        rwa [← ContinuousLinearMap.comp_assoc, ← hcommp hz hy',
          ContinuousLinearMap.comp_assoc] at h)
      (hy p List.mem_cons_self) (T p) (hT p List.mem_cons_self)
    have hrest := hstep (he' p) (hee' p)
    have hcons : ∀ z : ∀ q, Module.End ℂ (V q),
        localProd μ π ι hπnorm hcont hs (p :: l) z ∘L L =
          Y p (z p) ∘L (localProd μ π ι hπnorm hcont hs l z ∘L L) := fun z => by
      rw [localProd_cons, ContinuousLinearMap.comp_assoc]
    refine ⟨(hcons y).symm ▸ hone.1, ?_⟩
    change operatorTrace (localProd μ π ι hπnorm hcont hs (p :: l) y ∘L L) = _ *
      operatorTrace (localProd μ π ι hπnorm hcont hs (p :: l) e' ∘L L)
    rw [hcons y, hone.2, hcons e', ← ContinuousLinearMap.comp_assoc,
      hcommp (he' p) hy', ContinuousLinearMap.comp_assoc, hrest.2,
      ← ContinuousLinearMap.comp_assoc (localProd μ π ι hπnorm hcont hs l e'),
      ← hcommp (he' p) fun q _ => he' q, ContinuousLinearMap.comp_assoc, List.map_cons,
      List.prod_cons, mul_assoc]

include hirr hsep hcomm in
/-- Trace factorization over a list of places for continuous group automorphisms. -/
theorem localProd_trace (θ : ∀ p, Gv p ≃ₜ* Gv p) (Aρ : ∀ p, V p ≃ₗ[ℂ] V p)
    (hA : ∀ p g x, Aρ p (ρ p g x) = ρ p (θ p g) (Aρ p x))
    {ψ : ∀ p, Module.Dual ℂ (V p)} {u : ∀ p, V p} (hψu : ∀ p, ψ p (u p) = 1)
    (he : ∀ p, IsSmoothFiniteRank (ρ p) ((ψ p).smulRight (u p)))
    {y : ∀ p, Module.End ℂ (V p)} (T : ∀ p, finiteRankEnd (V p)) (l : List Pl)
    (hy : ∀ p ∈ l, IsSmoothFiniteRank (ρ p) (y p))
    (hT : ∀ p ∈ l, (T p).val = y p ∘ₗ (Aρ p).toLinearMap) (hl : l.Nodup) (L : E →L[ℂ] E)
    (hL : ∀ p ∈ l, ∀ z, IsSmoothFiniteRank (ρ p) z →
      L ∘L localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p).1 z =
        localOperator (μ p) π (ι p) hπnorm (hcont p) (hρ p).1
          ((Aρ p).toLinearMap ∘ₗ z ∘ₗ (Aρ p).symm.toLinearMap) ∘L L)
    (hTC : ∀ z : ∀ p, Module.End ℂ (V p),
      (∀ p ∈ l, IsSmoothFiniteRank (ρ p) (z p) ∧ (ψ p).smulRight (u p) ∘ₗ z p = z p) →
      IsTraceClass (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l z ∘L L)) :
    IsTraceClass (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l y ∘L L) ∧
      operatorTrace (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l y ∘L L) =
        (l.map fun p => FiniteRankEnd.trace (T p)).prod *
          operatorTrace (localProd μ π ι hπnorm hcont (fun p => (hρ p).1) l
            (fun p => (ψ p ∘ₗ (Aρ p).symm.toLinearMap).smulRight (u p)) ∘L L) :=
  localProd_trace_of_preservesSmoothFiniteRank μ π ι hπnorm hcont hρ hirr hsep hcomm Aρ
    (fun p => preservesSmoothFiniteRank_of_groupAutomorphism (θ p) (Aρ p) (hA p))
    hψu he T l hy hT hl L hL hTC

end ListTrace

end Langlands.TraceFormula.RestrictedTensor
