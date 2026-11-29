import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.Representation.CompactCoefficient.FixedLevelFiniteness
import Langlands.Representation.Hecke.ContragredientDualModuleProof
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Local operators attached to smooth finite-rank endomorphisms

Let `ρ` be an irreducible admissible representation of a locally profinite group `Gv`.

* An endomorphism `y` of `V` is *smooth of finite rank* (`IsSmoothFiniteRank`) if for some
  compact open subgroup `K` it is right `K`-invariant and has values in `V^K`. Every such `y`
  is the Hecke action of a test function (`isHeckeOperator_of_isSmoothFiniteRank`): the
  corner `H(G//K)` acts on the finite-dimensional space `V^K` through all of `End(V^K)`
  (`exists_cornerAction_eq`). If `V^K = 0` the zero corner element suffices; otherwise `V^K`
  is a simple corner module (Bushnell–Henniart, *The local Langlands conjecture for GL(2)*,
  Ch. 1, §4.3, Proposition (1)), and Schur's lemma with the Jacobson density theorem
  gives the claim.
* Let `Gv` be second countable, `π` an action of a group `A` on a Hilbert space `E` by
  norm-preserving operators and `ι : Gv → A` a homomorphism with continuous orbit maps
  `y ↦ π (ι y) x`. The Bochner integral of a test function against `π ∘ ι` is `heckeOperator`.
  For a Hecke endomorphism `y` of `V` (the Hecke action of some test function),
  `localOperator y` is the Bochner integral of a test function whose Hecke action is `y`. It
  satisfies `localOperator y (J v) = J (y v)` for every `Gv`-equivariant linear map
  `J : V → E` (`localOperator_occurrence`).
* Under the hypotheses of `IsotypicTrace.exists_occurrence_decomposition` (an action
  preserving the inner product whose closed invariant subspaces are `0` and `E`, `A` split by
  `ι`, a nonzero occurrence of an irreducible `ρ`), bounded operators are determined by their
  values on all occurrences (`occurrencesSeparate`). When this holds (`OccurrencesSeparate`),
  `localOperator` is multiplicative and linear on Hecke endomorphisms, the local operator of a
  Hecke endomorphism commutes with every operator commuting with `π ∘ ι`, an operator `I`
  twisting `π ∘ ι` by `θ` satisfies `I ∘ localOperator z = localOperator (Aρ ∘ z ∘ Aρ⁻¹) ∘ I`
  for a `θ`-twisted automorphism `Aρ` of `ρ` when `z` and `Aρ ∘ z ∘ Aρ⁻¹` are Hecke
  endomorphisms (`localOperator_twist`), and for a rank-one Hecke endomorphism `e = ψ ⊗ u`,
  `localOperator e ∘ π (ι g) ∘ localOperator e = ψ (ρ g u) • localOperator e`
  (`localOperator_sandwich`).
* For a second countable locally profinite `Gv` and an irreducible admissible `ρ`, when
  occurrences separate operators, the local operator of a rank-one endomorphism `ψ ⊗ u`
  satisfying `IsSmoothFiniteRank` with `ψ u = 1` detects vanishing: a bounded operator `X`
  commuting with `π ∘ ι` whose range it annihilates is zero
  (`eq_zero_of_localOperator_comp_eq_zero`).
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.RestrictedTensor

universe uA uG uE uV

section Corner

variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] (μ : Measure Gv) [μ.IsHaarMeasure]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)

/-- An endomorphism that is right invariant under some compact open subgroup `K` and has
values in the `K`-fixed vectors. Finite rank is not part of the definition; it follows when
`ρ` is admissible, since `V^K` is then finite-dimensional. -/
def IsSmoothFiniteRank (y : Module.End ℂ V) : Prop :=
  ∃ K : OpenSubgroup Gv, IsCompact (K : Set Gv) ∧ (∀ k ∈ K, y ∘ₗ ρ k = y) ∧
    ∀ v, y v ∈ fixedVectors ρ K.toSubgroup

/-- An endomorphism that is the Hecke action of a test function. -/
def IsHeckeOperator (hρ : IsSmooth ρ) (y : Module.End ℂ V) : Prop :=
  ∃ f : SchwartzBruhat Gv, Hecke.integratedAction μ ρ hρ f = y

variable {ρ}

/-- A right `K`-invariant linear map is unchanged by first projecting to `K`-fixed vectors. -/
theorem apply_normalizedIndicator_of_rightInvariant (hρ : IsSmooth ρ)
    (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv)) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (y : V →ₗ[ℂ] W) (hy : ∀ k ∈ K, y ∘ₗ ρ k = y) (v : V) :
    y (Hecke.heckeAction μ ρ hρ (Hecke.HeckeAlgebra.normalizedIndicator μ K hK) v) = y v := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun L => ?_)
  rw [map_sub, sub_eq_zero]
  have h := Hecke.integratedAction_dual μ ρ hρ
    (Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) v
    (L ∘ₗ y)
  rw [Hecke.heckeAction_apply]
  rw [LinearMap.comp_apply] at h
  rw [h]
  have hint : ∀ g, (Hecke.HeckeAlgebra.toTestFunction μ
      (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) g * (L ∘ₗ y) (ρ g v) =
      ((μ.real (K : Set Gv) : ℂ)⁻¹ * L (y v)) *
        (K : Set Gv).indicator (fun _ => (1 : ℂ)) g := by
    intro g
    change Hecke.HeckeAlgebra.normalizedIndicator μ K hK g * L (y (ρ g v)) = _
    rw [Hecke.HeckeAlgebra.normalizedIndicator_apply]
    by_cases hg : g ∈ (K : Set Gv)
    · have hyg : y (ρ g v) = y v := by
        have := congrArg (fun T : V →ₗ[ℂ] W => T v) (hy g hg)
        simpa using this
      rw [hyg, Set.indicator_of_mem hg]
      ring
    · rw [Set.indicator_of_notMem hg]
      ring
  simp_rw [hint]
  rw [integral_const_mul, integral_indicator_const _ K.isOpen.measurableSet,
    Complex.real_smul, mul_one]
  have hne := Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK
  field_simp

/-- **Corner density.** For an irreducible admissible representation and a compact open
subgroup `K`, every complex endomorphism of the finite-dimensional space `V^K` is the action
of an element of the corner. If `V^K = 0` the zero element works; otherwise `V^K` is a simple
corner module, and Schur's lemma and the Jacobson density theorem apply. -/
theorem exists_cornerAction_eq (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv))
    (z : Module.End ℂ (fixedVectors ρ K.toSubgroup)) :
    ∃ f : Hecke.HeckeAlgebra.Corner μ K hK, Hecke.cornerAction μ ρ hρ.1 K hK f = z := by
  classical
  by_cases h0 : fixedVectors ρ K.toSubgroup = ⊥
  · refine ⟨0, ?_⟩
    have : Subsingleton (fixedVectors ρ K.toSubgroup) := by
      rw [h0]
      infer_instance
    ext m
    exact congrArg Subtype.val (Subsingleton.elim _ _)
  let M := fixedVectors ρ K.toSubgroup
  let _ := Hecke.cornerModule μ ρ hρ.1 K hK
  have _ := Hecke.cornerModule_isScalarTower μ ρ hρ.1 K hK
  have _ := CompactCoefficientClass.isSimpleModule_fixedVectors μ ρ hρ.1 K hK hirr h0
  have _ : Module.Finite ℂ M := hρ.2 K
  have _ : Nontrivial M := Submodule.nontrivial_iff_ne_bot.mpr h0
  have schur : ∀ φ : M →ₗ[Hecke.HeckeAlgebra.Corner μ K hK] M, ∃ c : ℂ, ∀ m, φ m = c • m := by
    intro φ
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (φ.restrictScalars ℂ)
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    let N : Submodule (Hecke.HeckeAlgebra.Corner μ K hK) M :=
      { carrier := {m | φ m = c • m}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_add, ha, hb, smul_add]
        zero_mem' := by simp
        smul_mem' := fun r m hm => by
          simp only [Set.mem_ofPred_eq] at hm ⊢
          rw [map_smul, hm]
          change Hecke.cornerAction μ ρ hρ.1 K hK r (c • m) =
            c • Hecke.cornerAction μ ρ hρ.1 K hK r m
          exact map_smul _ _ _ }
    have hxN : x ∈ N := by
      change φ x = c • x
      exact hx.apply_eq_smul
    rcases IsSimpleOrder.eq_bot_or_eq_top N with hN | hN
    · exact absurd ((Submodule.mem_bot _).mp (hN ▸ hxN)) hx.2
    · exact ⟨c, fun m => by
        have : m ∈ N := hN ▸ Submodule.mem_top
        exact this⟩
  let F : Module.End (Module.End (Hecke.HeckeAlgebra.Corner μ K hK) M) M :=
    { toFun := z
      map_add' := z.map_add
      map_smul' := fun φ m => by
        obtain ⟨c, hc⟩ := schur φ
        change z (φ m) = φ (z m)
        rw [hc, hc, map_smul] }
  let b := Module.finBasis ℂ M
  obtain ⟨r, hr⟩ := jacobson_density F (Finset.univ.image b)
  refine ⟨r, b.ext fun i => ?_⟩
  exact (hr (b i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm

/-- For an irreducible admissible representation, every smooth finite-rank endomorphism is the
Hecke action of a test function. -/
theorem isHeckeOperator_of_isSmoothFiniteRank (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    {y : Module.End ℂ V} (hy : IsSmoothFiniteRank ρ y) : IsHeckeOperator μ ρ hρ.1 y := by
  obtain ⟨K, hK, hinv, hrange⟩ := hy
  let z : Module.End ℂ (fixedVectors ρ K.toSubgroup) :=
    (y.comp (fixedVectors ρ K.toSubgroup).subtype).codRestrict _ fun v => hrange v
  obtain ⟨f, hf⟩ := exists_cornerAction_eq μ hρ hirr K hK z
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f),
    LinearMap.ext fun v => ?_⟩
  let nI := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  have hmul : Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f * nI =
      Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f :=
    Hecke.HeckeAlgebra.mul_normalizedIndicator_of_rightInvariant μ K hK _
      (fun k x => Hecke.HeckeAlgebra.Corner.rightInvariant μ K hK f k x)
  rw [← Hecke.heckeAction_apply, ← hmul, map_mul, Module.End.mul_apply]
  have hmem : Hecke.heckeAction μ ρ hρ.1 nI v ∈ fixedVectors ρ K.toSubgroup :=
    Hecke.heckeAction_normalizedIndicator_mem μ ρ hρ.1 K hK v
  have h1 := congrArg (fun T : Module.End ℂ (fixedVectors ρ K.toSubgroup) =>
    (T ⟨_, hmem⟩ : V)) hf
  simp only [Hecke.cornerAction_apply] at h1
  rw [h1]
  exact apply_normalizedIndicator_of_rightInvariant μ hρ.1 K hK y hinv v

variable (ρ) in
theorem isHeckeOperator_mul (hρ : IsSmooth ρ) {y y' : Module.End ℂ V}
    (hy : IsHeckeOperator μ ρ hρ y) (hy' : IsHeckeOperator μ ρ hρ y') :
    IsHeckeOperator μ ρ hρ (y * y') := by
  obtain ⟨f, rfl⟩ := hy
  obtain ⟨f', rfl⟩ := hy'
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ
    ((Hecke.HeckeAlgebra.toTestFunction μ).symm f * (Hecke.HeckeAlgebra.toTestFunction μ).symm f'),
    ?_⟩
  have h := map_mul (Hecke.heckeAction μ ρ hρ) ((Hecke.HeckeAlgebra.toTestFunction μ).symm f)
    ((Hecke.HeckeAlgebra.toTestFunction μ).symm f')
  ext v
  have hv := congrArg (fun T : Module.End ℂ V => T v) h
  simp only [Hecke.heckeAction_apply] at hv
  exact hv

variable (ρ) in
theorem isHeckeOperator_add (hρ : IsSmooth ρ) {y y' : Module.End ℂ V}
    (hy : IsHeckeOperator μ ρ hρ y) (hy' : IsHeckeOperator μ ρ hρ y') :
    IsHeckeOperator μ ρ hρ (y + y') := by
  obtain ⟨f, rfl⟩ := hy
  obtain ⟨f', rfl⟩ := hy'
  exact ⟨f + f', map_add _ _ _⟩

variable (ρ) in
theorem isHeckeOperator_smul (hρ : IsSmooth ρ) (c : ℂ) {y : Module.End ℂ V}
    (hy : IsHeckeOperator μ ρ hρ y) : IsHeckeOperator μ ρ hρ (c • y) := by
  obtain ⟨f, rfl⟩ := hy
  exact ⟨c • f, map_smul _ _ _⟩

variable (ρ) in
theorem isHeckeOperator_integratedAction (hρ : IsSmooth ρ) (f : SchwartzBruhat Gv) :
    IsHeckeOperator μ ρ hρ (Hecke.integratedAction μ ρ hρ f) := ⟨f, rfl⟩

omit [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] in
/-- A rank-one endomorphism `v ↦ φ v • w` with `w` fixed by a compact open subgroup `K` and `φ`
right `K`-invariant is smooth of finite rank. -/
theorem isSmoothFiniteRank_smulRight (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv))
    {w : V} (hw : w ∈ fixedVectors ρ K.toSubgroup) (φ : Module.Dual ℂ V)
    (hφ : ∀ k ∈ K, φ ∘ₗ ρ k = φ) : IsSmoothFiniteRank ρ (φ.smulRight w) := by
  refine ⟨K, hK, fun k hk => ?_, fun v => ?_⟩
  · ext v
    simp only [LinearMap.comp_apply, LinearMap.smulRight_apply]
    rw [← LinearMap.comp_apply φ (ρ k), hφ k hk]
  · simp only [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ hw

omit [TopologicalSpace Gv] [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] in
theorem mem_fixedVectors_iff {K : Subgroup Gv} {v : V} :
    v ∈ fixedVectors ρ K ↔ ∀ k ∈ K, ρ k v = v := by
  constructor
  · intro h k hk
    exact h ⟨k, hk⟩
  · intro h k
    exact h k k.property

omit [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] in
/-- Conjugation by a `θ`-twisted automorphism of `ρ`, for a topological automorphism `θ` of
`Gv`, preserves smooth finite rank. -/
theorem IsSmoothFiniteRank.conj (θ : Gv ≃ₜ* Gv) (A : V ≃ₗ[ℂ] V)
    (hA : ∀ g v, A (ρ g v) = ρ (θ g) (A v)) {y : Module.End ℂ V}
    (hy : IsSmoothFiniteRank ρ y) :
    IsSmoothFiniteRank ρ (A.toLinearMap ∘ₗ y ∘ₗ A.symm.toLinearMap) := by
  obtain ⟨K, hK, hinv, hrange⟩ := hy
  let K' : OpenSubgroup Gv :=
    OpenSubgroup.comap (θ.symm : Gv →* Gv) θ.symm.continuous K
  have hmem : ∀ k, k ∈ K' ↔ θ.symm k ∈ K := fun k => Iff.rfl
  have hAinv : ∀ g x, A.symm (ρ (θ g) x) = ρ g (A.symm x) := by
    intro g x
    apply A.injective
    rw [A.apply_symm_apply, hA, A.apply_symm_apply]
  refine ⟨K', ?_, fun k hk => ?_, fun v => ?_⟩
  · exact (θ.symm.toHomeomorph.isCompact_preimage).mpr hK
  · ext x
    have hk' : θ.symm k ∈ K := (hmem k).mp hk
    have h1 : A.symm (ρ k x) = ρ (θ.symm k) (A.symm x) := by
      have := hAinv (θ.symm k) x
      rwa [ContinuousMulEquiv.apply_symm_apply] at this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1, ← LinearMap.comp_apply y (ρ (θ.symm k)), hinv _ hk']
  · refine (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk => ?_
    have hk' : θ.symm k ∈ K := (hmem k).mp hk
    have hw := (mem_fixedVectors_iff (ρ := ρ)).mp (hrange (A.symm v)) _ hk'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    have := hA (θ.symm k) (y (A.symm v))
    rw [ContinuousMulEquiv.apply_symm_apply, hw] at this
    exact this.symm

omit [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv] in
/-- A smooth finite-rank endomorphism of an admissible representation is a finite sum of
rank-one maps `v ↦ φ v • w` with `w` fixed by a compact open subgroup `K` and `φ` right
`K`-invariant. -/
theorem IsSmoothFiniteRank.eq_sum (hρ : IsAdmissible ρ) {y : Module.End ℂ V}
    (hy : IsSmoothFiniteRank ρ y) :
    ∃ K : OpenSubgroup Gv, IsCompact (K : Set Gv) ∧
      ∃ (n : ℕ) (w : Fin n → V) (φ : Fin n → Module.Dual ℂ V),
        (∀ i, w i ∈ fixedVectors ρ K.toSubgroup) ∧ (∀ i, ∀ k ∈ K, φ i ∘ₗ ρ k = φ i) ∧
          y = ∑ i, (φ i).smulRight (w i) := by
  obtain ⟨K, hK, hinv, hrange⟩ := hy
  let M := fixedVectors ρ K.toSubgroup
  have _ : Module.Finite ℂ M := hρ.2 K
  let b := Module.finBasis ℂ M
  let y' : V →ₗ[ℂ] M := y.codRestrict M hrange
  refine ⟨K, hK, Module.finrank ℂ M, fun i => (b i : V), fun i => (b.coord i).comp y',
    fun i => (b i).property, fun i k hk => ?_, ?_⟩
  · ext v
    have hyv : y' (ρ k v) = y' v := Subtype.ext (by
      change y (ρ k v) = y v
      rw [← LinearMap.comp_apply y (ρ k), hinv k hk])
    simp only [LinearMap.comp_apply]
    rw [hyv]
  · ext v
    have h := congrArg Subtype.val (b.sum_repr (y' v))
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, Module.Basis.coord_apply]
    rw [h]
    rfl

end Corner

section Hilbert

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] (μ : Measure Gv)
  [μ.IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)

/-- A linear map from `ρ` to `E`, equivariant for `π ∘ ι`. -/
def IsOccurrence (J : V →ₗ[ℂ] E) : Prop := ∀ y x, J (ρ y x) = π (ι y) (J x)

/-- Bounded operators on `E` are determined by their values on the ranges of the occurrences
of `ρ`. -/
def OccurrencesSeparate : Prop :=
  ∀ B B' : E →L[ℂ] E, (∀ J : V →ₗ[ℂ] E, IsOccurrence π ι ρ J → ∀ v, B (J v) = B' (J v)) →
    B = B'

omit [TopologicalSpace Gv] [IsTopologicalGroup Gv] [MeasurableSpace Gv] [BorelSpace Gv]
  [SecondCountableTopology Gv] in
/-- For an irreducible unitary action split by `ι`, with an occurrence of an irreducible `ρ`,
the closures of the ranges of the occurrences span a dense subspace, so occurrences separate
bounded operators. -/
theorem occurrencesSeparate (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hρirr : Representation.IsIrreducible ρ) (j₀ : V →ₗ[ℂ] E) (hj₀ : IsOccurrence π ι ρ j₀)
    (hj₀0 : j₀ ≠ 0) : OccurrencesSeparate π ι ρ := by
  intro B B' hBB'
  obtain ⟨𝒜, J, hJ, -, htop⟩ := IsotypicTrace.exists_occurrence_decomposition π ι ρ hπinner
    hsplit hirr hρirr j₀ hj₀ hj₀0
  have hker : ∀ P : 𝒜, (LinearMap.range (J P)).topologicalClosure ≤
      LinearMap.ker ((B - B' : E →L[ℂ] E) : E →ₗ[ℂ] E) := by
    intro P
    apply Submodule.topologicalClosure_minimal
    · rintro _ ⟨v, rfl⟩
      simp [LinearMap.mem_ker, hBB' (J P) (hJ P).1 v]
    · exact (B - B').isClosed_ker
  have h := Submodule.topologicalClosure_minimal _ (iSup_le hker) (B - B').isClosed_ker
  rw [htop] at h
  ext x
  have hx := h (Submodule.mem_top (x := x))
  simpa [sub_eq_zero] using hx

variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ x, Continuous fun y => π (ι y) x)

/-- The Bochner integral of a test function against the orbits of `π ∘ ι`. -/
def heckeOperator (f : SchwartzBruhat Gv) : E →L[ℂ] E :=
  Langlands.Analysis.integratedIsometricAction μ (π.comp ι) (fun y x => hπnorm (ι y) x)
    (fun x => (hcont x).aestronglyMeasurable) f (f.integrable μ)

omit [IsTopologicalGroup Gv] in
theorem heckeOperator_apply (f : SchwartzBruhat Gv) (x : E) :
    heckeOperator μ π ι hπnorm hcont f x = ∫ y, f y • π (ι y) x ∂μ := rfl

variable {ρ}

theorem heckeOperator_occurrence (hρ : IsSmooth ρ) {J : V →ₗ[ℂ] E}
    (hJ : IsOccurrence π ι ρ J) (f : SchwartzBruhat Gv) (v : V) :
    heckeOperator μ π ι hπnorm hcont f (J v) = J (Hecke.integratedAction μ ρ hρ f v) := by
  rw [heckeOperator_apply]
  exact (IsotypicTrace.map_integratedAction (π.comp ι) ρ μ hcont hρ J hJ f v).symm

open Classical in
/-- The operator on `E` of a Hecke endomorphism of `V`: the Bochner integral of a test function
whose Hecke action is the given endomorphism, and `0` for other endomorphisms. -/
def localOperator (hρ : IsSmooth ρ) (y : Module.End ℂ V) : E →L[ℂ] E :=
  if h : IsHeckeOperator μ ρ hρ y then heckeOperator μ π ι hπnorm hcont h.choose else 0

theorem localOperator_occurrence (hρ : IsSmooth ρ) {y : Module.End ℂ V}
    (hy : IsHeckeOperator μ ρ hρ y) {J : V →ₗ[ℂ] E} (hJ : IsOccurrence π ι ρ J) (v : V) :
    localOperator μ π ι hπnorm hcont hρ y (J v) = J (y v) := by
  rw [localOperator, dite_eq_left hy, heckeOperator_occurrence μ π ι hπnorm hcont hρ hJ,
    hy.choose_spec]

variable (hρ : IsSmooth ρ) (hsep : OccurrencesSeparate π ι ρ)
include hsep

theorem localOperator_integratedAction (f : SchwartzBruhat Gv) :
    localOperator μ π ι hπnorm hcont hρ (Hecke.integratedAction μ ρ hρ f) =
      heckeOperator μ π ι hπnorm hcont f :=
  hsep _ _ fun J hJ v => by
    rw [localOperator_occurrence μ π ι hπnorm hcont hρ ⟨f, rfl⟩ hJ,
      heckeOperator_occurrence μ π ι hπnorm hcont hρ hJ]

theorem localOperator_mul {y y' : Module.End ℂ V} (hy : IsHeckeOperator μ ρ hρ y)
    (hy' : IsHeckeOperator μ ρ hρ y') :
    localOperator μ π ι hπnorm hcont hρ (y * y') =
      localOperator μ π ι hπnorm hcont hρ y ∘L localOperator μ π ι hπnorm hcont hρ y' :=
  hsep _ _ fun J hJ v => by
    rw [localOperator_occurrence μ π ι hπnorm hcont hρ (isHeckeOperator_mul μ ρ hρ hy hy') hJ,
      ContinuousLinearMap.comp_apply, localOperator_occurrence μ π ι hπnorm hcont hρ hy' hJ,
      localOperator_occurrence μ π ι hπnorm hcont hρ hy hJ]
    rfl

theorem localOperator_add {y y' : Module.End ℂ V} (hy : IsHeckeOperator μ ρ hρ y)
    (hy' : IsHeckeOperator μ ρ hρ y') :
    localOperator μ π ι hπnorm hcont hρ (y + y') =
      localOperator μ π ι hπnorm hcont hρ y + localOperator μ π ι hπnorm hcont hρ y' :=
  hsep _ _ fun J hJ v => by
    rw [localOperator_occurrence μ π ι hπnorm hcont hρ (isHeckeOperator_add μ ρ hρ hy hy') hJ,
      LinearMap.add_apply, map_add, ← localOperator_occurrence μ π ι hπnorm hcont hρ hy' hJ,
      ← localOperator_occurrence μ π ι hπnorm hcont hρ hy hJ]
    rfl

theorem localOperator_smul (c : ℂ) {y : Module.End ℂ V} (hy : IsHeckeOperator μ ρ hρ y) :
    localOperator μ π ι hπnorm hcont hρ (c • y) = c • localOperator μ π ι hπnorm hcont hρ y :=
  hsep _ _ fun J hJ v => by
    rw [localOperator_occurrence μ π ι hπnorm hcont hρ (isHeckeOperator_smul μ ρ hρ c hy) hJ,
      LinearMap.smul_apply, map_smul, ← localOperator_occurrence μ π ι hπnorm hcont hρ hy hJ]
    rfl

omit [Group A] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SecondCountableTopology Gv] hsep in
theorem isHeckeOperator_sum {n : ℕ} (y : Fin n → Module.End ℂ V)
    (hy : ∀ i, IsHeckeOperator μ ρ hρ (y i)) : IsHeckeOperator μ ρ hρ (∑ i, y i) := by
  classical
  have key : ∀ s : Finset (Fin n), IsHeckeOperator μ ρ hρ (∑ i ∈ s, y i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact isHeckeOperator_add μ ρ hρ (hy i) ih
  exact key Finset.univ

theorem localOperator_sum {n : ℕ} (y : Fin n → Module.End ℂ V)
    (hy : ∀ i, IsHeckeOperator μ ρ hρ (y i)) :
    localOperator μ π ι hπnorm hcont hρ (∑ i, y i) =
      ∑ i, localOperator μ π ι hπnorm hcont hρ (y i) :=
  hsep _ _ fun J hJ v => by
    rw [localOperator_occurrence μ π ι hπnorm hcont hρ (isHeckeOperator_sum μ hρ y hy)
      hJ, LinearMap.sum_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ =>
      (localOperator_occurrence μ π ι hπnorm hcont hρ (hy i) hJ v).symm

/-- When occurrences separate operators, an operator commuting with `π ∘ ι` commutes with the
local operator of every Hecke endomorphism. -/
theorem localOperator_commute {y : Module.End ℂ V} (hy : IsHeckeOperator μ ρ hρ y)
    (B : E →L[ℂ] E) (hB : ∀ g, B ∘L π (ι g) = π (ι g) ∘L B) :
    B ∘L localOperator μ π ι hπnorm hcont hρ y = localOperator μ π ι hπnorm hcont hρ y ∘L B :=
  hsep _ _ fun J hJ v => by
    have hBJ : IsOccurrence π ι ρ ((B : E →ₗ[ℂ] E) ∘ₗ J) := fun g x => by
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [hJ, ← ContinuousLinearMap.comp_apply, hB, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      localOperator_occurrence μ π ι hπnorm hcont hρ hy hJ]
    exact (localOperator_occurrence μ π ι hπnorm hcont hρ hy hBJ v).symm

/-- **Twisting.** Let occurrences separate operators. If `I ∘ π (ι g) = π (ι (θ g)) ∘ I` for
all `g`, `Aρ` is a `θ`-twisted automorphism of `ρ`, and `z` and `Aρ ∘ z ∘ Aρ⁻¹` are Hecke
endomorphisms, then `I ∘ localOperator z = localOperator (Aρ ∘ z ∘ Aρ⁻¹) ∘ I`. -/
theorem localOperator_twist (θ : Gv ≃* Gv) (I : E →L[ℂ] E)
    (hI : ∀ g, I ∘L π (ι g) = π (ι (θ g)) ∘L I) (Aρ : V ≃ₗ[ℂ] V)
    (hA : ∀ g x, Aρ (ρ g x) = ρ (θ g) (Aρ x)) {z : Module.End ℂ V}
    (hz : IsHeckeOperator μ ρ hρ z)
    (hz' : IsHeckeOperator μ ρ hρ (Aρ.toLinearMap ∘ₗ z ∘ₗ Aρ.symm.toLinearMap)) :
    I ∘L localOperator μ π ι hπnorm hcont hρ z =
      localOperator μ π ι hπnorm hcont hρ (Aρ.toLinearMap ∘ₗ z ∘ₗ Aρ.symm.toLinearMap) ∘L I :=
  hsep _ _ fun J hJ v => by
    have hJ' : IsOccurrence π ι ρ ((I : E →ₗ[ℂ] E) ∘ₗ J ∘ₗ Aρ.symm.toLinearMap) := by
      intro g x
      have h1 : Aρ.symm (ρ g x) = ρ (θ.symm g) (Aρ.symm x) := by
        apply Aρ.injective
        rw [Aρ.apply_symm_apply, hA, MulEquiv.apply_symm_apply, Aρ.apply_symm_apply]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe]
      rw [h1, hJ, ← ContinuousLinearMap.comp_apply, hI, MulEquiv.apply_symm_apply,
        ContinuousLinearMap.comp_apply]
    have h2 := localOperator_occurrence μ π ι hπnorm hcont hρ hz' hJ' (Aρ v)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] at h2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      localOperator_occurrence μ π ι hπnorm hcont hρ hz hJ, h2]

/-- **Sandwich.** Let occurrences separate operators. For a rank-one Hecke endomorphism
`e = ψ ⊗ u`, the compression of `π (ι g)` by the local operator of `e` is `ψ (ρ g u)` times the
local operator of `e`. -/
theorem localOperator_sandwich {ψ : Module.Dual ℂ V} {u : V}
    (he : IsHeckeOperator μ ρ hρ (ψ.smulRight u)) (g : Gv) :
    localOperator μ π ι hπnorm hcont hρ (ψ.smulRight u) ∘L π (ι g) ∘L
        localOperator μ π ι hπnorm hcont hρ (ψ.smulRight u) =
      ψ (ρ g u) • localOperator μ π ι hπnorm hcont hρ (ψ.smulRight u) :=
  hsep _ _ fun J hJ v => by
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply]
    rw [localOperator_occurrence μ π ι hπnorm hcont hρ he hJ, ← hJ,
      localOperator_occurrence μ π ι hπnorm hcont hρ he hJ]
    simp only [LinearMap.smulRight_apply, map_smul, smul_smul, mul_comm]

end Hilbert

section Nonvanishing

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] [T2Space Gv]
  [LocallyCompactSpace Gv] [TotallyDisconnectedSpace Gv] (μ : Measure Gv) [μ.IsHaarMeasure]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable (hπnorm : ∀ a x, ‖π a x‖ = ‖x‖) (hcont : ∀ x, Continuous fun y => π (ι y) x)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ Gv V}

omit [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] in
/-- Every neighbourhood of `1` contains a compact open subgroup (van Dantzig). -/
theorem exists_compact_openSubgroup_subset {U : Set Gv} (hU : U ∈ nhds (1 : Gv)) :
    ∃ K : OpenSubgroup Gv, IsCompact (K : Set Gv) ∧ (K : Set Gv) ⊆ U :=
  ((Topology.LocallyProfiniteProof.vanDantzig Gv).mp Topology.isLocallyProfinite_of_mathlib).2 U hU

omit [MeasurableSpace Gv] [BorelSpace Gv] [SecondCountableTopology Gv] in
theorem nonarchimedeanGroup_of_locallyProfinite : NonarchimedeanGroup Gv where
  is_nonarchimedean U hU := by
    obtain ⟨K, -, hKU⟩ := exists_compact_openSubgroup_subset hU
    exact ⟨K, hKU⟩

/-- For every vector `x` and every `ε > 0` there is a compact open subgroup `K` such that the
Hecke operator of the normalized indicator of `K` moves `x` by at most `ε`. -/
theorem exists_heckeOperator_normalizedIndicator_near (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv)),
      ‖heckeOperator μ π ι hπnorm hcont (Hecke.HeckeAlgebra.toTestFunction μ
        (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) x - x‖ ≤ ε := by
  have hU : {y : Gv | ‖π (ι y) x - x‖ < ε} ∈ nhds (1 : Gv) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt ((hcont x).sub continuous_const).norm continuous_const
    · simp [hε]
  obtain ⟨K, hKc, hKU⟩ := exists_compact_openSubgroup_subset hU
  refine ⟨K, hKc, ?_⟩
  set f := Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.normalizedIndicator μ K hKc)
    with hfdef
  have hf : ∀ y, f y = (μ.real (K : Set Gv) : ℂ)⁻¹ *
      (K : Set Gv).indicator (fun _ => (1 : ℂ)) y := fun y => rfl
  have hmass := Hecke.HeckeAlgebra.compactOpen_mass_pos μ K hKc
  have hint1 : ∫ y, f y ∂μ = 1 := by
    simp_rw [hf]
    rw [integral_const_mul, integral_indicator_const _ K.isOpen.measurableSet,
      Complex.real_smul, mul_one,
      inv_mul_cancel₀ (Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hKc)]
  have hdiff : ∫ y, f y • π (ι y) x ∂μ - x = ∫ y, f y • (π (ι y) x - x) ∂μ := by
    have hi : Integrable (fun y => f y • π (ι y) x) μ :=
      IsotypicTrace.testFunction_orbit_integrable (π.comp ι) μ hcont f x
    simp_rw [smul_sub]
    rw [integral_sub hi ((f.integrable μ).smul_const x), integral_smul_const, hint1, one_smul]
  rw [heckeOperator_apply, hdiff]
  have hbound : ∀ y, ‖f y • (π (ι y) x - x)‖ ≤
      ((μ.real (K : Set Gv))⁻¹ * ε) * (K : Set Gv).indicator (fun _ => (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ (K : Set Gv)
    · rw [hf, Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, mul_one, norm_smul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hmass.le]
      exact mul_le_mul_of_nonneg_left (hKU hy).le (inv_nonneg.mpr hmass.le)
    · rw [hf, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
      simp
  have hbint : Integrable (fun y => ((μ.real (K : Set Gv))⁻¹ * ε) *
      (K : Set Gv).indicator (fun _ => (1 : ℝ)) y) μ :=
    ((integrable_indicator_iff K.isOpen.measurableSet).mpr
      (integrableOn_const hKc.measure_lt_top.ne)).const_mul _
  calc ‖∫ y, f y • (π (ι y) x - x) ∂μ‖
      ≤ ∫ y, ((μ.real (K : Set Gv))⁻¹ * ε) * (K : Set Gv).indicator (fun _ => (1 : ℝ)) y ∂μ :=
        norm_integral_le_of_norm_le hbint (Filter.Eventually.of_forall hbound)
    _ = ε := by
        rw [integral_const_mul, integral_indicator_const _ K.isOpen.measurableSet, smul_eq_mul,
          mul_one]
        field_simp

/-- **Nonvanishing.** Let `ρ` be irreducible and admissible with separating occurrences, let
`X` commute with `π ∘ ι`, and let `e = ψ ⊗ u` be a smooth finite-rank endomorphism with
`ψ u = 1`. If the local operator of `e` annihilates the range of `X`, then `X = 0`. -/
theorem eq_zero_of_localOperator_comp_eq_zero (hρ : IsAdmissible ρ)
    (hsep : OccurrencesSeparate π ι ρ) {ψ : Module.Dual ℂ V} {u : V} (hψu : ψ u = 1)
    (he : IsSmoothFiniteRank ρ (ψ.smulRight u)) (hirr : ρ.IsIrreducible) (X : E →L[ℂ] E)
    (hX : ∀ g, X ∘L π (ι g) = π (ι g) ∘L X)
    (h0 : localOperator μ π ι hπnorm hcont hρ.1 (ψ.smulRight u) ∘L X = 0) : X = 0 := by
  have _ := nonarchimedeanGroup_of_locallyProfinite (Gv := Gv)
  let Y := localOperator μ π ι hπnorm hcont hρ.1
  obtain ⟨K₀, hK₀, hinv₀, hrange₀⟩ := he
  have hu : u ∈ fixedVectors ρ K₀.toSubgroup := by
    have h := hrange₀ u
    simpa [LinearMap.smulRight_apply, hψu] using h
  have hψinv : ∀ k ∈ K₀, ψ ∘ₗ ρ k = ψ := by
    intro k hk
    ext v
    have h := congrArg (fun T : Module.End ℂ V => ψ (T v)) (hinv₀ k hk)
    simpa [LinearMap.smulRight_apply, hψu] using h
  have hfix_mono : ∀ {K K' : OpenSubgroup Gv}, K' ≤ K → ∀ {w : V},
      w ∈ fixedVectors ρ K.toSubgroup → w ∈ fixedVectors ρ K'.toSubgroup := by
    intro K K' hKK' w hw
    exact (mem_fixedVectors_iff (ρ := ρ)).mpr fun k hk =>
      (mem_fixedVectors_iff (ρ := ρ)).mp hw k (hKK' hk)
  -- every smooth rank-one local operator annihilates the range of `X`
  have stepA : ∀ (K : OpenSubgroup Gv), IsCompact (K : Set Gv) →
      ∀ w ∈ fixedVectors ρ K.toSubgroup, ∀ φ : Module.Dual ℂ V, (∀ k ∈ K, φ ∘ₗ ρ k = φ) →
        Y (φ.smulRight w) ∘L X = 0 := by
    intro K hK w hw φ hφ
    let K' := K ⊓ K₀
    have hK' : IsCompact (K' : Set Gv) := hK.inter_right K₀.isClosed
    have hle₁ : K' ≤ K := inf_le_left
    have hle₂ : K' ≤ K₀ := inf_le_right
    have H1 : IsHeckeOperator μ ρ hρ.1 (ψ.smulRight w) :=
      isHeckeOperator_of_isSmoothFiniteRank μ hρ hirr
        (isSmoothFiniteRank_smulRight K' hK' (hfix_mono hle₁ hw) ψ
          fun k hk => hψinv k (hle₂ hk))
    have H2 : IsHeckeOperator μ ρ hρ.1 (φ.smulRight u) :=
      isHeckeOperator_of_isSmoothFiniteRank μ hρ hirr
        (isSmoothFiniteRank_smulRight K' hK' (hfix_mono hle₂ hu) φ
          fun k hk => hφ k (hle₁ hk))
    have H0 : IsHeckeOperator μ ρ hρ.1 (ψ.smulRight u) :=
      isHeckeOperator_of_isSmoothFiniteRank μ hρ hirr
        (isSmoothFiniteRank_smulRight K₀ hK₀ hu ψ hψinv)
    have hfac1 : φ.smulRight w = ψ.smulRight w * φ.smulRight u := by
      ext v
      simp [LinearMap.smulRight_apply, hψu]
    have hfac2 : φ.smulRight u = ψ.smulRight u * φ.smulRight u := by
      ext v
      simp [LinearMap.smulRight_apply, hψu]
    have hc := localOperator_commute μ π ι hπnorm hcont hρ.1 hsep H2 X hX
    have h2 : Y (φ.smulRight u) ∘L X = 0 := by
      change localOperator μ π ι hπnorm hcont hρ.1 (φ.smulRight u) ∘L X = 0
      rw [hfac2, localOperator_mul μ π ι hπnorm hcont hρ.1 hsep H0 H2,
        ContinuousLinearMap.comp_assoc, ← hc, ← ContinuousLinearMap.comp_assoc, h0,
        ContinuousLinearMap.zero_comp]
    change localOperator μ π ι hπnorm hcont hρ.1 (φ.smulRight w) ∘L X = 0
    rw [hfac1, localOperator_mul μ π ι hπnorm hcont hρ.1 hsep H1 H2,
      ContinuousLinearMap.comp_assoc]
    change _ ∘L (Y (φ.smulRight u) ∘L X) = 0
    rw [h2, ContinuousLinearMap.comp_zero]
  -- hence every average over a compact open subgroup annihilates the range of `X`
  have stepB : ∀ (K : OpenSubgroup Gv) (hK : IsCompact (K : Set Gv)),
      heckeOperator μ π ι hπnorm hcont (Hecke.HeckeAlgebra.toTestFunction μ
        (Hecke.HeckeAlgebra.normalizedIndicator μ K hK)) ∘L X = 0 := by
    intro K hK
    let nI := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
    have hsfr : IsSmoothFiniteRank ρ (Hecke.heckeAction μ ρ hρ.1 nI) := by
      refine ⟨K, hK, fun k hk => ?_, fun v =>
        Hecke.heckeAction_normalizedIndicator_mem μ ρ hρ.1 K hK v⟩
      ext v
      have hnI : ∀ k : K, ∀ x, nI (x * k) = nI x := by
        intro k x
        have hmem : x * k ∈ K ↔ x ∈ K := by
          constructor
          · intro h
            have := K.mul_mem h (K.inv_mem k.property)
            simpa using this
          · intro h
            exact K.mul_mem h k.property
        simp only [nI, Hecke.HeckeAlgebra.normalizedIndicator_apply]
        congr 1
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem (show x * k ∈ (K : Set Gv) from hmem.mpr hx),
            Set.indicator_of_mem (show x ∈ (K : Set Gv) from hx)]
        · rw [Set.indicator_of_notMem (show x * k ∉ (K : Set Gv) from fun h => hx (hmem.mp h)),
            Set.indicator_of_notMem (show x ∉ (K : Set Gv) from hx)]
      exact Hecke.heckeAction_group_of_rightInvariant μ ρ hρ.1 K hK nI hnI ⟨k, hk⟩ v
    obtain ⟨K', hK', n, w, φ, hw, hφ, hsum⟩ := hsfr.eq_sum hρ
    have hrank : ∀ i, IsHeckeOperator μ ρ hρ.1 ((φ i).smulRight (w i)) := fun i =>
      isHeckeOperator_of_isSmoothFiniteRank μ hρ hirr
        (isSmoothFiniteRank_smulRight K' hK' (hw i) (φ i) (hφ i))
    have h1 : heckeOperator μ π ι hπnorm hcont (Hecke.HeckeAlgebra.toTestFunction μ nI) =
        Y (Hecke.heckeAction μ ρ hρ.1 nI) :=
      (localOperator_integratedAction μ π ι hπnorm hcont hρ.1 hsep _).symm
    change heckeOperator μ π ι hπnorm hcont (Hecke.HeckeAlgebra.toTestFunction μ nI) ∘L X = 0
    rw [h1]
    change localOperator μ π ι hπnorm hcont hρ.1 _ ∘L X = 0
    rw [hsum, localOperator_sum μ π ι hπnorm hcont hρ.1 hsep _ hrank]
    have hsc : ∀ (T : Fin n → E →L[ℂ] E), (∑ i, T i) ∘L X = ∑ i, T i ∘L X := by
      intro T
      ext x
      simp
    rw [hsc]
    exact Finset.sum_eq_zero fun i _ => stepA K' hK' (w i) (hw i) (φ i) (hφ i)
  ext x
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨K, hK, hnear⟩ := exists_heckeOperator_normalizedIndicator_near μ π ι hπnorm hcont
    (X x) hε
  have hz := congrArg (fun T : E →L[ℂ] E => T x) (stepB K hK)
  simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply] at hz
  rw [hz, zero_sub, norm_neg] at hnear
  simpa using hnear

end Nonvanishing

end Langlands.TraceFormula.RestrictedTensor
