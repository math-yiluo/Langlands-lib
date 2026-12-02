import Langlands.TraceFormula.IsotypicTrace.OccurrenceReduction
import Langlands.Representation.GodementJacquet.Zeta
import Langlands.Representation.Unitary.AdmissibleFormUniqueness
import Langlands.Representation.Smooth.Transfer.GroupEquivalence
import Langlands.Topology.LocallyProfiniteProof

/-!
# Coefficients of an irreducible unitary representation through one local occurrence

Let `π` be an inner-product-preserving action of a group `A` on a Hilbert space `E` with no
closed invariant subspaces other than `⊥` and `⊤`, and let `ι : Gv →* A` be a homomorphism from a
totally disconnected locally compact second countable group such that every element of `A` is
`ι y * c` with `c` commuting with the image of `ι`, and such that the local orbits are
continuous. Suppose an irreducible admissible representation `ρ` of `Gv` has a nonzero
equivariant linear map `j₀ : V → E`. This module proves that for vectors `y`, `z ∈ E` fixed by
open subgroups of `Gv`, the coefficient `g ↦ ⟪y, π (ι g) z⟫` lies in the span of the coefficients
of `ρ` with smooth functionals and smooth vectors
(`inner_mem_biSmoothMatrixCoefficients`).

The proof decomposes `E` as the Hilbert sum of the closures of the ranges of equivariant
injections `J_P : V → E` (`exists_occurrence_decomposition`), expands `z` as the sum of its
projections (`hasSum_starProjection_of_isHilbertSum`), lifts the projections of `y` and `z` to
vectors of `ρ` fixed by a common open subgroup `K`, and compares the forms
`(u, v) ↦ ⟪J_P u, J_P v⟫` with `(u, v) ↦ ⟪j₀ u, j₀ v⟫` by the uniqueness of invariant positive
forms on an irreducible admissible representation
(`InvariantPositiveForm.exists_pos_rescale_eq`). Every term of the expansion is then in the
finite-dimensional space spanned by the coefficients `g ↦ ⟪j₀ u, j₀ (ρ g v)⟫` with `u`, `v` fixed
by `K`, which is closed for pointwise convergence.

The module also transports this span along an isomorphism of topological groups
(`GodementJacquet.biSmoothMatrixCoefficients_comp`).
-/

noncomputable section

open MeasureTheory

namespace Langlands.GodementJacquet

universe uG uH uV

/-- Composing with an isomorphism of topological groups `e : H ≃ₜ* G` carries the span of the
coefficients of `ρ` with smooth functionals and smooth vectors into that of `ρ ∘ e`. -/
theorem biSmoothMatrixCoefficients_comp {G : Type uG} [Group G] [TopologicalSpace G]
    {H : Type uH} [Group H] [TopologicalSpace H] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (e : H ≃ₜ* G) {f : G → ℂ}
    (hf : f ∈ biSmoothMatrixCoefficients ρ) :
    (fun h => f (e h)) ∈ biSmoothMatrixCoefficients (ρ.comp e.toMonoidHom) := by
  let L : (G → ℂ) →ₗ[ℂ] (H → ℂ) := LinearMap.funLeft ℂ ℂ e
  have hle : biSmoothMatrixCoefficients ρ ≤
      (biSmoothMatrixCoefficients (ρ.comp e.toMonoidHom)).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ℓ, v, rfl⟩
    exact Submodule.subset_span
      ⟨⟨ℓ.1, (isSmoothVector_dual_comp_continuousMulEquiv_iff ρ e ℓ.1).mpr ℓ.2⟩,
        ⟨v.1, (isSmoothVector_comp_continuousMulEquiv_iff ρ e v.1).mpr v.2⟩, rfl⟩
  exact hle hf

end Langlands.GodementJacquet

namespace Langlands.TraceFormula.IsotypicTrace

universe uA uG uE uV

section HilbertSum

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- In an internal Hilbert sum of closed subspaces, every vector is the sum of its orthogonal
projections to the summands. -/
theorem hasSum_starProjection_of_isHilbertSum {ι : Type*} (W : ι → Submodule ℂ E)
    [∀ i, CompleteSpace (W i)]
    (hW : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ)) (x : E) :
    HasSum (fun i => (W i).starProjection x) x := by
  classical
  have h1 : HasSum (fun i => ((hW.linearIsometryEquiv x i : W i) : E)) x := by
    have h := hW.hasSum_linearIsometryEquiv_symm (hW.linearIsometryEquiv x)
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  have hcoord : ∀ i, (W i).starProjection x = ((hW.linearIsometryEquiv x i : W i) : E) := by
    intro i
    have h2 := (W i).starProjection.hasSum h1
    have h3 : (fun j => (W i).starProjection ((hW.linearIsometryEquiv x j : W j) : E)) =
        fun j => if j = i then ((hW.linearIsometryEquiv x i : W i) : E) else 0 := by
      funext j
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte]
        rw [Submodule.starProjection_eq_self_iff]
        exact (hW.linearIsometryEquiv x j).2
      · simp only [hji, ↓reduceIte]
        rw [Submodule.starProjection_apply_eq_zero_iff]
        intro u hu
        exact hW.OrthogonalFamily (Ne.symm hji) ⟨u, hu⟩ (hW.linearIsometryEquiv x j)
    rw [h3] at h2
    exact h2.unique (hasSum_ite_eq i _)
  simp_rw [hcoord]
  exact h1

end HilbertSum

section Coefficients

variable {Gv : Type uG} [Group Gv]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)

/-- The invariant positive form `(u, v) ↦ ⟪j u, j v⟫` on `V`, for an injective linear map `j`
into a Hilbert space intertwining `ρ` with an inner-product-preserving action `σ`. -/
def occurrenceForm (σ : Gv →* (E →L[ℂ] E))
    (hσinner : ∀ y x x', inner ℂ (σ y x) (σ y x') = inner ℂ x x')
    (j : V →ₗ[ℂ] E) (hj : ∀ y x, j (ρ y x) = σ y (j x)) (hinj : Function.Injective j) :
    InvariantPositiveForm ρ where
  inner u v := inner ℂ (j u) (j v)
  conj_inner_symm u v := inner_conj_symm (j u) (j v)
  re_inner_nonneg u := inner_self_nonneg (x := j u)
  add_left u v w := by
    change inner ℂ (j (u + v)) (j w) = inner ℂ (j u) (j w) + inner ℂ (j v) (j w)
    rw [map_add, inner_add_left]
  smul_left u v c := by
    change inner ℂ (j (c • u)) (j v) = (starRingEnd ℂ) c * inner ℂ (j u) (j v)
    rw [map_smul, inner_smul_left]
  definite u h := hinj (by rw [map_zero]; exact inner_self_eq_zero.mp h)
  invariant g u v := by
    rw [hj, hj, hσinner]

end Coefficients

section Main

variable {A : Type uA} [Group A]
variable {Gv : Type uG} [Group Gv] [TopologicalSpace Gv] [IsTopologicalGroup Gv]
  [MeasurableSpace Gv] [BorelSpace Gv] [T2Space Gv] [LocallyCompactSpace Gv]
  [TotallyDisconnectedSpace Gv] [SecondCountableTopology Gv]
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (π : A →* (E →L[ℂ] E)) (ι : Gv →* A)
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gv V)

/-- **Coefficients through one local occurrence.** For vectors `y`, `z ∈ E` fixed by open
subgroups of `Gv`, the coefficient `g ↦ ⟪y, π (ι g) z⟫` lies in the span of the coefficients of
`ρ` with smooth functionals and smooth vectors. -/
theorem inner_mem_biSmoothMatrixCoefficients
    (hπinner : ∀ a x y, inner ℂ (π a x) (π a y) = inner ℂ x y)
    (hcont : ∀ x, Continuous fun y => π (ι y) x)
    (hsplit : ∀ a, ∃ y c, a = ι y * c ∧ ∀ y', ι y' * c = c * ι y')
    (hirr : ∀ Q : Submodule ℂ E, IsClosed (Q : Set E) →
      (∀ a, ∀ x ∈ Q, π a x ∈ Q) → Q = ⊥ ∨ Q = ⊤)
    (hρ : IsAdmissible ρ) (hρirr : Representation.IsIrreducible ρ)
    (j₀ : V →ₗ[ℂ] E) (hj₀ : ∀ y x, j₀ (ρ y x) = π (ι y) (j₀ x)) (hj₀0 : j₀ ≠ 0)
    (Ky Kz : OpenSubgroup Gv) (y z : E) (hy : ∀ k ∈ Ky, π (ι k) y = y)
    (hz : ∀ k ∈ Kz, π (ι k) z = z) :
    (fun g => inner ℂ y (π (ι g) z)) ∈ GodementJacquet.biSmoothMatrixCoefficients ρ := by
  classical
  let σ : Gv →* (E →L[ℂ] E) := π.comp ι
  have hσinner : ∀ g x x', inner ℂ (σ g x) (σ g x') = inner ℂ x x' := fun g => hπinner (ι g)
  have hσnorm : ∀ g x, ‖σ g x‖ = ‖x‖ :=
    fun g => (LinearMap.norm_map_iff_inner_map_map (σ g)).2 (hσinner g)
  let K : OpenSubgroup Gv := Ky ⊓ Kz
  have hyK : ∀ k ∈ K, σ k y = y := fun k hk => hy k hk.1
  have hzK : ∀ k ∈ K, σ k z = z := fun k hk => hz k hk.2
  obtain ⟨𝒜, J, hJ, hsum, -⟩ :=
    exists_occurrence_decomposition π ι ρ hπinner hsplit hirr hρirr j₀ hj₀ hj₀0
  have hinj₀ : Function.Injective j₀ := injective_of_isIrreducible σ ρ hρirr j₀ hj₀ hj₀0
  have hcof : ∀ L : OpenSubgroup Gv, ∃ L' : OpenSubgroup Gv,
      IsCompact (L' : Set Gv) ∧ L' ≤ L := fun L =>
    ((Topology.LocallyProfiniteProof.vanDantzig Gv).mp
      Topology.isLocallyProfinite_of_mathlib).2 L L.mem_nhds_one
  let b₀ := occurrenceForm ρ σ hσinner j₀ hj₀ hinj₀
  have hW : ∀ P : 𝒜, CompleteSpace ((LinearMap.range (J P)).topologicalClosure) :=
    fun P => (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  -- The space of `K`-fixed vectors and the coefficients `g ↦ ⟪j₀ u, σ g (j₀ v)⟫`.
  let S : Submodule ℂ V := fixedVectors ρ K.toSubgroup
  have hSfin : Module.Finite ℂ S := hρ.2 K
  let coef : V → S →ₗ[ℂ] (Gv → ℂ) := fun u =>
    { toFun := fun v g => inner ℂ (j₀ u) (σ g (j₀ (v : V)))
      map_add' := fun v v' => by
        funext g
        simp only [Submodule.coe_add, map_add, inner_add_right, Pi.add_apply]
      map_smul' := fun c v => by
        funext g
        simp only [Submodule.coe_smul, map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  have hcoef_apply : ∀ u (v : S) g, coef u v g = inner ℂ (j₀ u) (σ g (j₀ (v : V))) :=
    fun _ _ _ => rfl
  let bS := Module.finBasis ℂ S
  let M : Submodule ℂ (Gv → ℂ) := ⨆ i, LinearMap.range (coef (bS i : V))
  have hMfd : FiniteDimensional ℂ M := by
    have : FiniteDimensional ℂ S := hSfin
    show FiniteDimensional ℂ ↥(⨆ i, LinearMap.range (coef (bS i : V)))
    infer_instance
  have hcoef_mem : ∀ u ∈ S, ∀ v : S, coef u v ∈ M := by
    intro u hu v
    have hu' : u = ∑ i, bS.repr ⟨u, hu⟩ i • (bS i : V) := by
      have h := congrArg Subtype.val (bS.sum_repr ⟨u, hu⟩)
      rw [Submodule.coe_sum] at h
      simp only [Submodule.coe_smul] at h
      exact h.symm
    have heq : coef u v = ∑ i, (starRingEnd ℂ) (bS.repr ⟨u, hu⟩ i) • coef (bS i : V) v := by
      funext g
      rw [hcoef_apply, Finset.sum_apply]
      conv_lhs => rw [hu']
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.smul_apply, hcoef_apply, map_smul, inner_smul_left, smul_eq_mul]
    rw [heq]
    exact M.sum_mem fun i _ => M.smul_mem _
      (Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ v))
  -- These coefficients are coefficients of `ρ` with smooth functionals and smooth vectors.
  have hcoef_bi : ∀ u ∈ S, ∀ v : S,
      coef u v ∈ GodementJacquet.biSmoothMatrixCoefficients ρ := by
    intro u hu v
    let ℓ : Module.Dual ℂ V := (innerₛₗ ℂ (j₀ u)).comp j₀
    have hℓ : IsSmoothVector ρ.dual ℓ := by
      refine ⟨K, fun k => ?_⟩
      apply LinearMap.ext
      intro x
      have hku : ρ (k : Gv) u = u := hu k
      have hinv : ρ (k : Gv) (ρ (k : Gv)⁻¹ x) = x := by
        change (ρ (k : Gv) * ρ (k : Gv)⁻¹) x = x
        rw [← map_mul, mul_inv_cancel, map_one]
        rfl
      change inner ℂ (j₀ u) (j₀ (ρ ((k : Gv)⁻¹) x)) = inner ℂ (j₀ u) (j₀ x)
      calc inner ℂ (j₀ u) (j₀ (ρ ((k : Gv)⁻¹) x))
          = inner ℂ (σ k (j₀ u)) (σ k (j₀ (ρ ((k : Gv)⁻¹) x))) := (hσinner _ _ _).symm
        _ = inner ℂ (j₀ (ρ k u)) (j₀ (ρ (k : Gv) (ρ ((k : Gv)⁻¹) x))) :=
          congrArg₂ (inner ℂ) (hj₀ _ _).symm (hj₀ _ _).symm
        _ = inner ℂ (j₀ u) (j₀ x) := by rw [hku, hinv]
    have hv : IsSmoothVector ρ (v : V) := ⟨K, v.2⟩
    refine Submodule.subset_span ⟨⟨ℓ, hℓ⟩, ⟨(v : V), hv⟩, ?_⟩
    funext g
    change inner ℂ (j₀ u) (j₀ (ρ g (v : V))) = inner ℂ (j₀ u) (σ g (j₀ (v : V)))
    rw [hj₀]
    rfl
  have hMle : M ≤ GodementJacquet.biSmoothMatrixCoefficients ρ := by
    refine iSup_le fun i => ?_
    rintro _ ⟨v, rfl⟩
    exact hcoef_bi _ (bS i).2 v
  -- Each term of the expansion of `z` gives a coefficient in `M`.
  have hterm : ∀ P : 𝒜, (fun g => inner ℂ y
      (σ g (((LinearMap.range (J P)).topologicalClosure).starProjection z))) ∈ M := by
    intro P
    obtain ⟨hJeq, hJinj⟩ := hJ P
    set W := (LinearMap.range (J P)).topologicalClosure with hWdef
    have hcomm : ∀ g x, W.starProjection (σ g x) = σ g (W.starProjection x) :=
      fun g x => starProjection_closureRange_commute σ ρ hσinner (J P) hJeq g x
    obtain ⟨v, hv, hJv⟩ := exists_fixed_preimage_of_mem_closure σ ρ Measure.haar hσnorm hcont hρ
      (J P) hJeq hJinj K (W.starProjection z) (W.starProjection_apply_mem z)
      (fun k hk => by rw [← hcomm, hzK k hk])
    obtain ⟨u, hu, hJu⟩ := exists_fixed_preimage_of_mem_closure σ ρ Measure.haar hσnorm hcont hρ
      (J P) hJeq hJinj K (W.starProjection y) (W.starProjection_apply_mem y)
      (fun k hk => by rw [← hcomm, hyK k hk])
    obtain ⟨a, ha, hab⟩ := InvariantPositiveForm.exists_pos_rescale_eq b₀
      (occurrenceForm ρ σ hσinner (J P) hJeq hJinj) hcof hρ hρirr
    have hinner : ∀ u' v', inner ℂ (J P u') (J P v') = (a : ℂ) * inner ℂ (j₀ u') (j₀ v') :=
      fun u' v' => congrArg (fun b : InvariantPositiveForm ρ => b.inner u' v') hab
    have heq : (fun g => inner ℂ y (σ g (W.starProjection z))) =
        coef ((a : ℂ) • u) ⟨v, hv⟩ := by
      funext g
      have hmem : J P (ρ g v) ∈ W :=
        Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ _)
      rw [hcoef_apply, ← hJv]
      change inner ℂ y (π (ι g) (J P v)) = _
      rw [← hJeq, ← (Submodule.starProjection_eq_self_iff).mpr hmem,
        ← Submodule.inner_starProjection_left_eq_right, ← hJu, hinner, map_smul,
        inner_smul_left, Complex.conj_ofReal]
      exact congrArg (fun t => (a : ℂ) * inner ℂ (j₀ u) t) (hj₀ g v)
    rw [heq]
    exact hcoef_mem _ (S.smul_mem _ hu) _
  -- Expansion of the coefficient and passage to the limit in the closed space `M`.
  have hsumz := hasSum_starProjection_of_isHilbertSum
    (fun P : 𝒜 => (LinearMap.range (J P)).topologicalClosure) hsum z
  have hpt : HasSum (fun P : 𝒜 => fun g => inner ℂ y
      (σ g (((LinearMap.range (J P)).topologicalClosure).starProjection z)))
      (fun g => inner ℂ y (σ g z)) := by
    rw [Pi.hasSum]
    intro g
    have h := ((innerSL ℂ y).comp (σ g)).hasSum hsumz
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using h
  have hMc : IsClosed (M : Set (Gv → ℂ)) := M.closed_of_finiteDimensional
  exact hMle (hMc.mem_of_tendsto hpt
    (Filter.Eventually.of_forall fun s => M.sum_mem fun P _ => hterm P))

end Main

end Langlands.TraceFormula.IsotypicTrace
