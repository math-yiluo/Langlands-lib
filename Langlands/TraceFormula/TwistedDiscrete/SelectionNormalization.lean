import Langlands.TraceFormula.TwistedDiscrete.Selection
import Langlands.Representation.Unitary.IntegratedOperator

/-! # Normalizations of the selected discrete term

The twist of a representation by a unitary character `λ` (`characterTwist`), its effect on the
selection (the spherical character becomes `c ⊗ λ`) and on integrated operators (the twist is
absorbed into the test function), and the central determinant `|det(1 - θ)|_{𝔞_G/𝔞_G̃}|`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.Analysis Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uH uA uM uL uR

section CharacterTwist

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The twist `ρ ⊗ χ : g ↦ χ(g) ρ(g)` of a representation by a unitary character. -/
def characterTwist (ρ : Representation ℂ G H) (χ : G →* Circle) : Representation ℂ G H where
  toFun g := (χ g : ℂ) • ρ g
  map_one' := by
    rw [map_one, map_one, Circle.coe_one, one_smul]
  map_mul' g h := by
    rw [map_mul, map_mul, Circle.coe_mul, smul_mul_smul_comm]

@[simp]
theorem characterTwist_apply (ρ : Representation ℂ G H) (χ : G →* Circle) (g : G) (x : H) :
    characterTwist ρ χ g x = (χ g : ℂ) • ρ g x :=
  rfl

/-- The twist of a norm-preserving representation preserves norms. -/
theorem norm_characterTwist {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (χ : G →* Circle) (g : G) (x : H) : ‖characterTwist ρ χ g x‖ = ‖x‖ := by
  rw [characterTwist_apply, norm_smul, Circle.norm_coe, one_mul, hρ]

/-- A subspace is invariant under `ρ ⊗ χ` exactly when it is invariant under `ρ`. -/
theorem characterTwist_invariant_iff (ρ : Representation ℂ G H) (χ : G →* Circle)
    (W : Submodule ℂ H) :
    (∀ g, ∀ x ∈ W, characterTwist ρ χ g x ∈ W) ↔ ∀ g, ∀ x ∈ W, ρ g x ∈ W := by
  refine forall_congr' fun g => forall₂_congr fun x _ => ?_
  rw [characterTwist_apply]
  exact Submodule.smul_mem_iff W (Circle.coe_ne_zero (χ g))

/-- Irreducible subrepresentations of `ρ ⊗ χ` and of `ρ` coincide. -/
theorem isIrreducibleSubrepresentation_characterTwist_iff (ρ : Representation ℂ G H)
    (χ : G →* Circle) (V : Submodule ℂ H) :
    IsIrreducibleSubrepresentation (characterTwist ρ χ) V ↔
      IsIrreducibleSubrepresentation ρ V := by
  unfold IsIrreducibleSubrepresentation
  simp only [characterTwist_invariant_iff]

/-- For `χ` trivial on `K`, the `K`-fixed vectors of `ρ ⊗ χ` and of `ρ` coincide. -/
theorem characterTwist_fixed_iff (ρ : Representation ℂ G H) {χ : G →* Circle} {K : Subgroup G}
    (hχK : ∀ k ∈ K, χ k = 1) (v : H) :
    (∀ k ∈ K, characterTwist ρ χ k v = v) ↔ ∀ k ∈ K, ρ k v = v := by
  refine forall₂_congr fun k hk => ?_
  rw [characterTwist_apply, hχK k hk, Circle.coe_one, one_smul]

/-- A character trivial on `K` is constant on each double coset `K g K`. -/
theorem character_eq_of_isDoubleCosetTransversal {χ : G →* Circle} {K : Subgroup G}
    (hχK : ∀ k ∈ K, χ k = 1) {g : G} {s : Finset G} (hs : IsDoubleCosetTransversal K g s)
    {x : G} (hx : x ∈ s) : χ x = χ g := by
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hs.1 x hx
  rw [map_mul, map_mul, hχK k₁ hk₁, hχK k₂ hk₂, one_mul, mul_one]

/-- **The Hecke side of the twist by `λ`.** For a unitary character `χ` trivial on `K`, the
Hecke algebra of `K` acts on the `K`-fixed vectors of `ρ ⊗ χ` by the character `c ⊗ χ`
(`g ↦ χ(g) c(g)`) exactly when it acts on those of `ρ` by `c`. -/
theorem hasSphericalCharacter_characterTwist_iff (ρ : Representation ℂ G H) {χ : G →* Circle}
    {K : Subgroup G} (hχK : ∀ k ∈ K, χ k = 1) (GV : Subgroup G) (c : G → ℂ)
    (V : Submodule ℂ H) :
    HasSphericalCharacter (characterTwist ρ χ) K GV (fun g => (χ g : ℂ) * c g) V ↔
      HasSphericalCharacter ρ K GV c V := by
  unfold HasSphericalCharacter
  refine forall₂_congr fun g _ => forall₂_congr fun s hs => forall₂_congr fun v _ => ?_
  rw [characterTwist_fixed_iff ρ hχK v]
  refine imp_congr_right fun _ => ?_
  have hsum : ∑ x ∈ s, characterTwist ρ χ x v = (χ g : ℂ) • ∑ x ∈ s, ρ x v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [characterTwist_apply, character_eq_of_isDoubleCosetTransversal hχK hs hx]
  rw [hsum, mul_smul]
  exact (smul_right_injective H (Circle.coe_ne_zero (χ g))).eq_iff

/-- **The twist by `λ` is absorbed into the test function.** The integrated operator of
`ρ ⊗ χ` at `f` is the integrated operator of `ρ` at `χ f`. -/
theorem integratedIsometricAction_characterTwist [MeasurableSpace G] [CompleteSpace H]
    (μ : Measure G) {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hm : ∀ x, AEStronglyMeasurable (fun g => ρ g x) μ) (χ : G →* Circle)
    (hmχ : ∀ x, AEStronglyMeasurable (fun g => characterTwist ρ χ g x) μ)
    (f : G → ℂ) (hf : Integrable f μ) (hfχ : Integrable (fun g => (χ g : ℂ) * f g) μ) :
    integratedIsometricAction μ (boundedAction (characterTwist ρ χ) (norm_characterTwist hρ χ))
        (norm_characterTwist hρ χ) hmχ f hf =
      integratedIsometricAction μ (boundedAction ρ hρ) hρ hm (fun g => (χ g : ℂ) * f g) hfχ := by
  ext x
  change ∫ g, f g • boundedAction (characterTwist ρ χ) (norm_characterTwist hρ χ) g x ∂μ =
    ∫ g, ((χ g : ℂ) * f g) • boundedAction ρ hρ g x ∂μ
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only [boundedAction_apply, characterTwist_apply, smul_smul]
  rw [mul_comm]

end CharacterTwist

section Selection

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] {I : ModelWithCorners ℝ A HM} [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [CompleteSpace A] [I.Boundaryless] [TopologicalSpace L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L] in
/-- For `χ` trivial on `ι(L)`, `ρ ⊗ χ` and `ρ` have the same archimedean action. -/
theorem archimedeanAction_characterTwist {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G} (hχι : ∀ y, χ (ι y) = 1) :
    archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι =
      archimedeanAction ρ hρ ι := by
  ext y x
  rw [archimedeanAction_apply, archimedeanAction_apply, characterTwist_apply, hχι y,
    Circle.coe_one, one_smul]

/-- The infinitesimal character condition depends only on the archimedean action. -/
theorem hasInfinitesimalCharacter_congr {ρ ρ' : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖} {ι : L →* G}
    (h : archimedeanAction ρ hρ ι = archimedeanAction ρ' hρ' ι)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (V : Submodule ℂ H) :
    HasInfinitesimalCharacter I ρ hρ ι ν V ↔ HasInfinitesimalCharacter I ρ' hρ' ι ν V := by
  have key : ∀ π π' : L →* (H →L[ℂ] H), π = π' →
      ((∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
        ∀ v : Archimedean.smoothVectors I π, (v : H) ∈ V →
        (SmoothVectorManifold.envelopingAction I π
          (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) v : H) = ν z • (v : H)) ↔
      (∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
        ∀ v : Archimedean.smoothVectors I π', (v : H) ∈ V →
        (SmoothVectorManifold.envelopingAction I π'
          (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) v : H) =
            ν z • (v : H))) := by
    rintro π _ rfl
    exact Iff.rfl
  exact key _ _ h

/-- **Selection after a twist by `λ`.** For a unitary character `χ` trivial on `K` and on
`ι(L)`, an irreducible `V` is selected for `ρ ⊗ χ` with Hecke character `c ⊗ χ` exactly when it is
selected for `ρ` with `c`. -/
theorem isSelectedIrreducible_characterTwist_iff {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    {K : Subgroup G} (GV : Subgroup G) (c : G → ℂ) (hχK : ∀ k ∈ K, χ k = 1)
    (hχι : ∀ y, χ (ι y) = 1) (V : Submodule ℂ H) :
    IsSelectedIrreducible I (characterTwist ρ χ) (norm_characterTwist hρ χ) ι ν K GV
        (fun g => (χ g : ℂ) * c g) V ↔
      IsSelectedIrreducible I ρ hρ ι ν K GV c V := by
  unfold IsSelectedIrreducible
  rw [hasInfinitesimalCharacter_congr (archimedeanAction_characterTwist hρ hχι) ν V,
    isIrreducibleSubrepresentation_characterTwist_iff,
    hasSphericalCharacter_characterTwist_iff ρ hχK GV c V, archimedeanAction_characterTwist hρ hχι]
  simp only [characterTwist_fixed_iff ρ hχK]

/-- The selected subspace of `ρ ⊗ χ` for `c ⊗ χ` equals the selected subspace of `ρ` for `c`,
when `χ` is trivial on `K` and on `ι(L)`. -/
theorem selectedSubspace_characterTwist [CompleteSpace H] {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) {χ : G →* Circle} {ι : L →* G}
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    {K : Subgroup G} (GV : Subgroup G) (c : G → ℂ) (hχK : ∀ k ∈ K, χ k = 1)
    (hχι : ∀ y, χ (ι y) = 1) :
    selectedSubspace I (characterTwist ρ χ) (norm_characterTwist hρ χ) ι ν K GV
        (fun g => (χ g : ℂ) * c g) =
      selectedSubspace I ρ hρ ι ν K GV c := by
  rw [selectedSubspace_eq, selectedSubspace_eq]
  congr 2
  ext V
  exact isSelectedIrreducible_characterTwist_iff hρ ν GV c hχK hχι V

end Selection

section CentralDeterminant

variable {A : Type uR} [AddCommGroup A] [Module ℝ A]

/-- The map induced by `1 - θ` on `A ⧸ ker (1 - θ)`; for `A = 𝔞_G`, `ker (1 - θ) = 𝔞_G̃`. -/
def centralQuotientMap (θa : A →ₗ[ℝ] A) :
    (A ⧸ LinearMap.ker (1 - θa)) →ₗ[ℝ] A ⧸ LinearMap.ker (1 - θa) :=
  Submodule.mapQ _ _ (1 - θa) fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _

@[simp]
theorem centralQuotientMap_mk (θa : A →ₗ[ℝ] A) (x : A) :
    centralQuotientMap θa (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((1 - θa) x) :=
  rfl

/-- **The central determinant** `|det(1 - θ)|_{𝔞_G/𝔞_G̃}|`: the absolute value of the determinant
of `1 - θ` on the quotient of `A` by the `θ`-fixed vectors. -/
def centralDeterminant (θa : A →ₗ[ℝ] A) : ℝ :=
  |LinearMap.det (centralQuotientMap θa)|

/-- For `θ = id` the quotient is zero and the central determinant is `1`. -/
theorem centralDeterminant_one : centralDeterminant (1 : A →ₗ[ℝ] A) = 1 := by
  have hker : LinearMap.ker ((1 : A →ₗ[ℝ] A) - 1) = ⊤ := by
    rw [sub_self, LinearMap.ker_zero]
  have : Subsingleton (A ⧸ LinearMap.ker ((1 : A →ₗ[ℝ] A) - 1)) :=
    Submodule.Quotient.subsingleton_iff.mpr hker
  have h1 : centralQuotientMap (1 : A →ₗ[ℝ] A) = 1 :=
    LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [centralDeterminant, h1, map_one, abs_one]

/-- For `θ` of finite order, a vector `x` with `(1 - θ) x` fixed by `θ` is itself fixed. -/
theorem sub_apply_eq_zero_of_pow_eq_one {θa : A →ₗ[ℝ] A} {n : ℕ} (hn : 0 < n)
    (hθ : θa ^ n = 1) {x : A} (hx : (1 - θa) ((1 - θa) x) = 0) : (1 - θa) x = 0 := by
  set y := (1 - θa) x with hy
  have hθy : θa y = y := by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx
    exact hx.symm
  have hθx : θa x = x - y := by
    rw [hy, LinearMap.sub_apply, Module.End.one_apply, sub_sub_cancel]
  have hpow : ∀ k : ℕ, (θa ^ k) x = x - (k : ℝ) • y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_sub, map_smul, hθx, hθy, Nat.cast_succ,
        add_smul, one_smul]
      abel
  have h := hpow n
  rw [hθ, Module.End.one_apply, eq_comm, sub_eq_self] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- **The central determinant of a finite-order `θ` is nonzero**, so the scalar
`|det(1 - θ)|_{𝔞_G/𝔞_G̃}|⁻¹` of the source is defined. -/
theorem centralDeterminant_pos [FiniteDimensional ℝ A] {θa : A →ₗ[ℝ] A} {n : ℕ} (hn : 0 < n)
    (hθ : θa ^ n = 1) : 0 < centralDeterminant θa := by
  rw [centralDeterminant, abs_pos]
  have hinj : LinearMap.ker (centralQuotientMap θa) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [centralQuotientMap_mk, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hq
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    exact sub_apply_eq_zero_of_pow_eq_one hn hθ hq
  have hunit : IsUnit (centralQuotientMap θa) :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mpr hinj
  exact (LinearMap.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero

end CentralDeterminant

end Langlands.TraceFormula.TwistedDiscrete
