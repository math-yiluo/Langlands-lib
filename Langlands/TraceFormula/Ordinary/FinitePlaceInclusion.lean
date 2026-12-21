import Langlands.TraceFormula.Ordinary.FinitePlace
import Langlands.TraceFormula.Ordinary.Nonarchimedean

/-! # The inclusion of the finite-place Hecke tests into the Schwartz tests

For a totally disconnected locally compact Hausdorff group `G`, a normal central subgroup `Z`,
a smooth unitary character `ζ` of `Z` and weights `W` on `G ⧸ Z`, `toFiniteSchwartz W hZ` is
the identity on functions as a continuous linear map from `finiteHecke Z ζ` to
`finiteSchwartz Z ζ W`. It is injective and has dense range (`finiteHecke_denseInclusion`),
and every element of `H(G, ζ)` is bi-invariant under a compact open subgroup contained in any
prescribed open subgroup (`exists_isBiInvariant_le`).

The density is `NonarchimedeanHecke.denseRange_toCentralSchwartz` for the pulled-back weights
`pullXi Z W` and `pullHeight Z W`, carried along the identity map
`ofCentralSchwartz W` from `CentralSchwartz (pullXi Z W) (pullHeight Z W) Z ζ` to
`finiteSchwartz Z ζ W`, which is surjective and continuous level by level.
-/

noncomputable section

open Function TopologicalSpace
open scoped Pointwise

namespace Langlands.TraceFormula.Ordinary

open HarishChandraSchwartz (CompactOpenSubgroup IsBiInvariant)

universe u

namespace FinitePlaceInclusion

section Weights

variable {G : Type u} [Group G] [TopologicalSpace G] {Z : Subgroup G} [Z.Normal]
  (W : FiniteWeights (G ⧸ Z))

theorem continuous_pullXi : Continuous (pullXi Z W) :=
  W.continuousXi.comp continuous_quotient_mk'

theorem continuous_pullHeight : Continuous (pullHeight Z W) :=
  W.continuousHeight.comp continuous_quotient_mk'

theorem pullXi_pos (g : G) : 0 < pullXi Z W g :=
  W.positive _

theorem pullHeight_nonneg (g : G) : 0 ≤ pullHeight Z W g :=
  W.nonnegative _

omit [TopologicalSpace G] in
theorem mk_center_mul (z : Z) (g : G) :
    (QuotientGroup.mk (z.val * g) : G ⧸ Z) = QuotientGroup.mk g := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr z.2, one_mul]

theorem pullXi_center_mul (z : Z) (g : G) : pullXi Z W (z.val * g) = pullXi Z W g :=
  congrArg W.Ξ (mk_center_mul z g)

theorem pullHeight_center_mul (z : Z) (g : G) :
    pullHeight Z W (z.val * g) = pullHeight Z W g :=
  congrArg W.σ (mk_center_mul z g)

/-- The sublevel sets of the pulled-back height are compact modulo `Z`. -/
theorem exists_compact_sublevel [IsTopologicalGroup G] [LocallyCompactSpace G] (N : ℝ) :
    ∃ C : Set G, IsCompact C ∧ {g | pullHeight Z W g ≤ N} ⊆ (Z : Set G) * C := by
  obtain ⟨C, hC, hQC⟩ :=
    CentralCharacterTestSupport.exists_isCompact_image_superset (Z := Z) (W.compact N)
  exact ⟨C, hC, fun g hg => CentralCharacterTestSupport.mem_mul_of_mk_mem_image (hQC hg)⟩

theorem centralSchwartz_mem {ζ : Hecke.SmoothUnitaryCharacter Z}
    (f : CentralSchwartz (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom) :
    (f : G → ℂ) ∈ (finiteSchwartz Z ζ W).carrier :=
  Submodule.mem_inf.mpr ⟨(Submodule.mem_inf.mp (CentralSchwartz.coe_mem f)).2,
    (Submodule.mem_inf.mp (CentralSchwartz.coe_mem f)).1⟩

variable {ζ : Hecke.SmoothUnitaryCharacter Z}

/-- The identity on functions from the central-character Schwartz space with the pulled-back
weights to the finite-place Schwartz tests. -/
def ofCentralSchwartz : CentralSchwartz (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom →ₗ[ℂ]
    (finiteSchwartz Z ζ W).Tests where
  toFun f := (finiteSchwartz Z ζ W).test f (centralSchwartz_mem W f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem continuous_ofCentralSchwartz : Continuous (ofCentralSchwartz (ζ := ζ) W) := by
  rw [CentralSchwartz.continuous_iff_continuous_comp]
  intro K
  let ι : CentralSchwartz.Level (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom K →
      finiteLevel Z ζ W K :=
    fun f => ⟨CentralSchwartz.Level.toLevel K f, CentralSchwartz.Level.isEquivariant f⟩
  have hι : Continuous ι := (CentralSchwartz.Level.continuous_toLevel K).subtype_mk _
  have h : (ofCentralSchwartz (ζ := ζ) W ∘ CentralSchwartz.ofLevel K) =
      finiteLevelInclusion Z ζ W K ∘ ι := rfl
  rw [h]
  exact (finiteLevelInclusion Z ζ W K).continuous.comp hι

theorem surjective_ofCentralSchwartz : Surjective (ofCentralSchwartz (ζ := ζ) W) := by
  intro F
  have hF := Submodule.mem_inf.mp (TestModel.mem F)
  refine ⟨(⟨(F : G → ℂ), Submodule.mem_inf.mpr ⟨hF.2, hF.1⟩⟩ :
    CentralSchwartz.submodule (pullXi Z W) (pullHeight Z W) Z ζ.toMonoidHom), ?_⟩
  exact TestModel.ext fun _ => rfl

end Weights

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- Every open subgroup contains a compact open subgroup (van Dantzig). -/
theorem exists_compactOpenSubgroup_le (U : OpenSubgroup G) :
    ∃ K : CompactOpenSubgroup G, K.1 ≤ U := by
  obtain ⟨K, hK, -⟩ := HarishChandraSchwartz.exists_isBiInvariant_schwartzBruhat
    (0 : HarmonicAnalysis.SchwartzBruhat G) U
  exact ⟨K, hK⟩

variable {Z : Subgroup G} [Z.Normal] {ζ : Hecke.SmoothUnitaryCharacter Z}

/-- An element of `H(G, ζ)` is bi-invariant under a compact open subgroup contained in any
prescribed open subgroup. -/
theorem exists_isBiInvariant_le (hZ : Z ≤ Subgroup.center G)
    (f : Hecke.CentralCharacterTest Z ζ) (U : OpenSubgroup G) :
    ∃ K : CompactOpenSubgroup G, K.1 ≤ U ∧ IsBiInvariant K.toSubgroup (f : G → ℂ) := by
  obtain ⟨K₁, hK₁⟩ := CentralCharacterTest.exists_isBiInvariant hZ f
  obtain ⟨K, hK⟩ := exists_compactOpenSubgroup_le (K₁.1 ⊓ U)
  exact ⟨K, le_trans hK inf_le_right,
    hK₁.mono (OpenSubgroup.toSubgroup_le.mpr (le_trans hK inf_le_left))⟩

variable (W : FiniteWeights (G ⧸ Z))

/-- A compact open subgroup of `G` under which the pulled-back height is bi-invariant: one
inside the preimage of `W.level`. -/
theorem exists_level :
    ∃ K₀ : CompactOpenSubgroup G, ∀ k₁ ∈ K₀.toSubgroup, ∀ k₂ ∈ K₀.toSubgroup, ∀ g,
      pullHeight Z W (k₁ * g * k₂) = pullHeight Z W g := by
  obtain ⟨K₀, hK₀⟩ := exists_compactOpenSubgroup_le
    (OpenSubgroup.comap (QuotientGroup.mk' Z) continuous_quotient_mk' W.level)
  refine ⟨K₀, fun k₁ h₁ k₂ h₂ g => ?_⟩
  simp only [pullHeight, Function.comp_apply, QuotientGroup.mk_mul]
  exact W.invariant _ (hK₀ h₁) _ (hK₀ h₂) _

theorem mem_finiteSchwartz (hZ : Z ≤ Subgroup.center G) (f : Hecke.CentralCharacterTest Z ζ) :
    (f : G → ℂ) ∈ (finiteSchwartz Z ζ W).carrier :=
  centralSchwartz_mem W (NonarchimedeanHecke.toCentralSchwartz hZ (continuous_pullXi W)
    (pullXi_pos W) (continuous_pullHeight W) (pullHeight_nonneg W) (pullXi_center_mul W)
    (pullHeight_center_mul W) f)

/-- The identity on functions `finiteHecke Z ζ → finiteSchwartz Z ζ W`. -/
def toFiniteSchwartzLinear (hZ : Z ≤ Subgroup.center G) :
    (finiteHecke Z ζ).Tests →ₗ[ℂ] (finiteSchwartz Z ζ W).Tests where
  toFun f := (finiteSchwartz Z ζ W).test f (mem_finiteSchwartz W hZ f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identity on functions is continuous, since `finiteHecke Z ζ` carries the finest
locally convex topology. -/
def toFiniteSchwartz (hZ : Z ≤ Subgroup.center G) :
    (finiteHecke Z ζ).Tests →L[ℂ] (finiteSchwartz Z ζ W).Tests :=
  ⟨toFiniteSchwartzLinear W hZ,
    (TestModel.continuous_iff _ (toFiniteSchwartzLinear W hZ)).mpr bot_le⟩

@[simp] theorem toFiniteSchwartz_apply (hZ : Z ≤ Subgroup.center G)
    (f : (finiteHecke Z ζ).Tests) (x : G) : toFiniteSchwartz W hZ f x = f x :=
  rfl

theorem injective_toFiniteSchwartz (hZ : Z ≤ Subgroup.center G) :
    Injective (toFiniteSchwartz (ζ := ζ) W hZ) :=
  fun _ _ h => TestModel.ext fun x => DFunLike.congr_fun h x

theorem denseRange_toFiniteSchwartz (hZ : Z ≤ Subgroup.center G) :
    DenseRange (toFiniteSchwartz (ζ := ζ) W hZ) := by
  obtain ⟨K₀, hK₀⟩ := exists_level W
  have hd := NonarchimedeanHecke.denseRange_toCentralSchwartz (ω := ζ) hZ (continuous_pullXi W)
    (pullXi_pos W) (continuous_pullHeight W) (pullHeight_nonneg W) (pullXi_center_mul W)
    (pullHeight_center_mul W) K₀ hK₀ (exists_compact_sublevel W)
  have h2 := (surjective_ofCentralSchwartz (ζ := ζ) W).denseRange.comp hd
    (continuous_ofCentralSchwartz W)
  refine Dense.mono ?_ h2
  rintro _ ⟨f, rfl⟩
  exact ⟨f, TestModel.ext fun _ => rfl⟩

/-- `H(G, ζ) → C(G, ζ)` at a finite place: the identity on functions is a continuous injective
linear map with dense range. -/
theorem finiteHecke_denseInclusion (hZ : Z ≤ Subgroup.center G) :
    (finiteHecke Z ζ).DenseInclusion (finiteSchwartz Z ζ W) :=
  ⟨toFiniteSchwartz W hZ, toFiniteSchwartz_apply W hZ, injective_toFiniteSchwartz W hZ,
    denseRange_toFiniteSchwartz W hZ⟩

end FinitePlaceInclusion

end Langlands.TraceFormula.Ordinary
