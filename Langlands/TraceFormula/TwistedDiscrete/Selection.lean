import Langlands.TraceFormula.TwistedDiscrete.IsotypicDecompositionProof
import Langlands.TraceFormula.TwistedDiscrete.TransportProof
import Langlands.Representation.Archimedean.ManifoldSmoothVectorEnvelopingAction
import Langlands.Analysis.HilbertSumTransport

/-! # Selection of discrete summands by infinitesimal and spherical characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
printed pp. 1205–1206: the part `π_{disc,ν}(c^V)` of the discrete spectrum is the sum of the
subrepresentations that have nonzero `K^V`-invariant vectors, on which the centre of the
enveloping algebra acts by the infinitesimal character `ν` and the spherical Hecke algebra of
`K^V` acts on the `K^V`-invariant vectors by the character `c^V`.

This module states this selection for a norm-preserving representation `ρ` of a group `G` (the
adelic points) on a Hilbert space, together with a Lie group `L` (the archimedean points) and a
homomorphism `ι : L →* G`. The Hecke algebra of `K^V` acts on `K^V`-fixed vectors through the
double coset sums `∑_{x ∈ K g K / K} ρ(x)` (the action of `1_{K g K}` for the Haar measure of
total mass one on `K^V`), and the enveloping algebra acts on the smooth vectors of `ρ ∘ ι`
through `SmoothVectorManifold.envelopingAction`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct

universe uG uH uH' uA uM uL

section Hecke

variable {G : Type uG} [Group G]

/-- `s` is a set of representatives of the left cosets `x K` contained in the double coset
`K g K`: every element of `s` lies in `K g K`, and every element `y` of `K g K` lies in `x K`
for exactly one `x ∈ s`. -/
def IsDoubleCosetTransversal (K : Subgroup G) (g : G) (s : Finset G) : Prop :=
  (∀ x ∈ s, ∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * g * k₂) ∧
    ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∃! x, x ∈ s ∧ x⁻¹ * (k₁ * g * k₂) ∈ K

/-- An automorphism with `θ K = K` carries transversals of `K g K / K` to transversals of
`K θ(g) K / K`. -/
theorem IsDoubleCosetTransversal.map {K : Subgroup G} {g : G} {s : Finset G}
    (h : IsDoubleCosetTransversal K g s) (θ : G ≃* G) (hθK : ∀ x, θ x ∈ K ↔ x ∈ K) :
    IsDoubleCosetTransversal K (θ g) (s.map θ.toEquiv.toEmbedding) := by
  have hsK : ∀ x, θ.symm x ∈ K ↔ x ∈ K := fun x => by
    rw [← hθK, MulEquiv.apply_symm_apply]
  refine ⟨fun x hx => ?_, fun k₁ hk₁ k₂ hk₂ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := h.1 y hy
    exact ⟨θ a, (hθK a).2 ha, θ b, (hθK b).2 hb, by simp [map_mul]⟩
  · obtain ⟨x, ⟨hx, hxK⟩, huniq⟩ := h.2 (θ.symm k₁) ((hsK k₁).2 hk₁) (θ.symm k₂) ((hsK k₂).2 hk₂)
    refine ⟨θ x, ⟨Finset.mem_map_of_mem _ hx, ?_⟩, ?_⟩
    · have := (hθK _).2 hxK
      simpa [map_mul, map_inv] using this
    · rintro y ⟨hy, hyK⟩
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
      have hy'K : y'⁻¹ * (θ.symm k₁ * g * θ.symm k₂) ∈ K := by
        rw [← hθK]
        simpa [map_mul, map_inv] using hyK
      have := huniq y' ⟨hy', hy'K⟩
      simp [this]

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The spherical character condition.** For every `g ∈ GV` (the points away from the
finite set `V` of places) the double coset sums `∑_{x ∈ K g K / K} ρ(x)` act on the
`K`-fixed vectors of `V` by the scalar `c g`. For `K` compact open in `GV` and the Haar
measure of `GV` giving `K` mass one, this sum is the action of the characteristic function of
`K g K` on `K`-fixed vectors, and these characteristic functions span the Hecke algebra of
`K`-bi-invariant functions; so this says that the Hecke algebra acts on the `K`-fixed
vectors by the character `c`. -/
def HasSphericalCharacter (ρ : Representation ℂ G H) (K GV : Subgroup G) (c : G → ℂ)
    (V : Submodule ℂ H) : Prop :=
  ∀ g ∈ GV, ∀ s : Finset G, IsDoubleCosetTransversal K g s →
    ∀ v ∈ V, (∀ k ∈ K, ρ k v = v) → ∑ x ∈ s, ρ x v = c g • v

end Hecke

section Intertwining

variable {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {HM : Type uM} [TopologicalSpace HM] (I : ModelWithCorners ℝ A HM)
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type uH'} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

omit [TopologicalSpace L] [ChartedSpace HM L] in
theorem orbitMap_of_twistedIntertwining (π : L →* (H →L[ℂ] H)) (π' : L →* (H' →L[ℂ] H'))
    (σ : L ≃* L) (T : H →L[ℂ] H') (hT : ∀ g x, T (π g x) = π' (σ g) (T x)) (x : H) :
    Archimedean.orbitMap π' (T x) = (T ∘ Archimedean.orbitMap π x) ∘ σ.symm := by
  funext g
  simp only [orbitMap, Function.comp_apply, hT, MulEquiv.apply_symm_apply]

/-- The differential at the identity of the inverse `σ⁻¹` of an automorphism, as an endomorphism
of the Lie algebra. -/
def inverseDifferential (σ : L ≃* L) : GroupLieAlgebra I L →L[ℝ] GroupLieAlgebra I L :=
  mfderiv I I σ.symm 1

theorem inverseDifferential_refl (X : GroupLieAlgebra I L) :
    inverseDifferential I (MulEquiv.refl L) X = X := by
  unfold inverseDifferential
  rw [MulEquiv.refl_symm, MulEquiv.coe_refl, mfderiv_id]
  rfl

/-- A bounded operator `T` with `T π(g) = π'(σ g) T`, for an automorphism `σ` with smooth
inverse, carries smooth vectors to smooth vectors. -/
theorem isSmoothVector_of_twistedIntertwining (π : L →* (H →L[ℂ] H))
    (π' : L →* (H' →L[ℂ] H')) (σ : L ≃* L) (hσ : ContMDiff I I ∞ σ.symm) (T : H →L[ℂ] H')
    (hT : ∀ g x, T (π g x) = π' (σ g) (T x)) {x : H} (hx : Archimedean.IsSmoothVector I π x) :
    Archimedean.IsSmoothVector I π' (T x) := by
  change ContMDiff I 𝓘(ℝ, H') ∞ (Archimedean.orbitMap π' (T x))
  rw [orbitMap_of_twistedIntertwining π π' σ T hT x]
  exact ((T.restrictScalars ℝ).contDiff.contMDiff.comp hx).comp hσ

/-- Under `T π(g) = π'(σ g) T`, the derivative of `π'` in the direction `X` at `T x` is `T`
applied to the derivative of `π` in the direction `dσ⁻¹(X)` at `x`. -/
theorem lieDerivative_of_twistedIntertwining [LieGroup I ∞ L] (π : L →* (H →L[ℂ] H))
    (π' : L →* (H' →L[ℂ] H')) (σ : L ≃* L) (hσ : ContMDiff I I ∞ σ.symm) (T : H →L[ℂ] H')
    (hT : ∀ g x, T (π g x) = π' (σ g) (T x)) {x : H} (hx : Archimedean.IsSmoothVector I π x)
    (X : GroupLieAlgebra I L) :
    Archimedean.lieDerivative I π' X (T x) = T (Archimedean.lieDerivative I π (inverseDifferential I σ X) x) := by
  have h1 : σ.symm 1 = 1 := map_one σ.symm
  let l : H →L[ℝ] H' := T.restrictScalars ℝ
  have hf : MDifferentiableAt I 𝓘(ℝ, H) (Archimedean.orbitMap π x) 1 :=
    hx.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt I I σ.symm 1 := hσ.mdifferentiableAt (by simp)
  have hg : HasMFDerivAt I 𝓘(ℝ, H') (l ∘ Archimedean.orbitMap π x) 1
      (l.comp (mfderiv I 𝓘(ℝ, H) (Archimedean.orbitMap π x) 1)) :=
    HasMFDerivAt.comp 1 l.hasMFDerivAt hf.hasMFDerivAt
  have hg' : HasMFDerivAt I 𝓘(ℝ, H') (l ∘ Archimedean.orbitMap π x) (σ.symm 1)
      (l.comp (mfderiv I 𝓘(ℝ, H) (Archimedean.orbitMap π x) 1)) := by
    rw [h1]
    exact hg
  have hall := (HasMFDerivAt.comp 1 hg' hs.hasMFDerivAt).mfderiv
  unfold Archimedean.lieDerivative inverseDifferential
  rw [orbitMap_of_twistedIntertwining π π' σ T hT x]
  change mfderiv I 𝓘(ℝ, H') ((l ∘ Archimedean.orbitMap π x) ∘ σ.symm) 1 X =
    l (mfderiv I 𝓘(ℝ, H) (Archimedean.orbitMap π x) 1 (mfderiv I I σ.symm 1 X))
  rw [hall]
  rfl

/-- The restriction of a twisted intertwiner to the smooth vectors. -/
def twistedSmoothMap (π : L →* (H →L[ℂ] H)) (π' : L →* (H' →L[ℂ] H')) (σ : L ≃* L)
    (hσ : ContMDiff I I ∞ σ.symm) (T : H →L[ℂ] H') (hT : ∀ g x, T (π g x) = π' (σ g) (T x)) :
    Archimedean.smoothVectors I π →ₗ[ℂ] Archimedean.smoothVectors I π' where
  toFun v := ⟨T (v : H), isSmoothVector_of_twistedIntertwining I π π' σ hσ T hT v.2⟩
  map_add' v w := Subtype.ext (map_add T (v : H) w)
  map_smul' c v := Subtype.ext (map_smul T c (v : H))

@[simp]
theorem coe_twistedSmoothMap (π : L →* (H →L[ℂ] H)) (π' : L →* (H' →L[ℂ] H')) (σ : L ≃* L)
    (hσ : ContMDiff I I ∞ σ.symm) (T : H →L[ℂ] H') (hT : ∀ g x, T (π g x) = π' (σ g) (T x))
    (v : Archimedean.smoothVectors I π) :
    (twistedSmoothMap I π π' σ hσ T hT v : H') = T (v : H) :=
  rfl

variable [CompleteSpace A] [I.Boundaryless] [LieGroup I ∞ L] [LieGroup I (minSmoothness ℝ 3) L]

/-- **Enveloping algebra and twisted intertwiners.** If `T π(g) = π'(σ g) T` and `φ` is the
algebra endomorphism of the complexified enveloping algebra induced by `dσ⁻¹` on generators,
then `z ⋅ T v = T (φ(z) ⋅ v)` on smooth vectors. For `σ = id` and `φ = id` this says that a
bounded intertwiner commutes with the enveloping algebra action. -/
theorem envelopingAction_twistedSmoothMap (π : L →* (H →L[ℂ] H))
    (π' : L →* (H' →L[ℂ] H')) (σ : L ≃* L) (hσ : ContMDiff I I ∞ σ.symm) (T : H →L[ℂ] H')
    (hT : ∀ g x, T (π g x) = π' (σ g) (T x))
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (c : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] inverseDifferential I σ X))
    (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) (v : Archimedean.smoothVectors I π) :
    SmoothVectorManifold.envelopingAction I π' z (twistedSmoothMap I π π' σ hσ T hT v) =
      twistedSmoothMap I π π' σ hσ T hT (SmoothVectorManifold.envelopingAction I π (φ z) v) := by
  induction z using Langlands.Archimedean.InfinitesimalCharacter.envInduction generalizing v with
  | algebraMap c =>
    rw [φ.commutes, AlgHom.commutes, AlgHom.commutes]
    apply Subtype.ext
    simp only [Module.algebraMap_end_apply, coe_twistedSmoothMap, SetLike.val_smul, map_smul]
  | «ι» Z =>
    revert v
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      intro v
      apply Subtype.ext
      rw [hφ, coe_twistedSmoothMap, SmoothVectorManifold.envelopingAction_ι_tmul,
        SmoothVectorManifold.envelopingAction_ι_tmul, map_smul, coe_twistedSmoothMap,
        lieDerivative_of_twistedIntertwining I π π' σ hσ T hT v.2]
    | add Z W hZ hW =>
      intro v
      simp only [map_add, LinearMap.add_apply, hZ, hW]
  | mul Z W hZ hW =>
    simp only [map_mul, Module.End.mul_apply, hW, hZ]
  | add Z W hZ hW =>
    simp only [map_add, LinearMap.add_apply, hZ, hW]

end Intertwining


section Selection

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] (I : ModelWithCorners ℝ A HM) [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {H' : Type uH'} [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

/-- The archimedean action `g ↦ ρ(ι g)` of `L` by bounded operators. -/
def archimedeanAction (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G) :
    L →* (H →L[ℂ] H) :=
  (boundedAction ρ hρ).comp ι

omit [TopologicalSpace L] in
@[simp]
theorem archimedeanAction_apply (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G) (g : L) (x : H) : archimedeanAction ρ hρ ι g x = ρ (ι g) x :=
  boundedAction_apply ρ hρ (ι g) x

/-- **The infinitesimal character condition.** The centre of the complexified enveloping
algebra of the Lie algebra of `L` acts on the smooth vectors (for `ρ ∘ ι`) lying in `V` by the
character `ν`. -/
def HasInfinitesimalCharacter (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (V : Submodule ℂ H) : Prop :=
  ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
    ∀ v : Archimedean.smoothVectors I (archimedeanAction ρ hρ ι), (v : H) ∈ V →
    (SmoothVectorManifold.envelopingAction I (archimedeanAction ρ hρ ι)
      (z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) v : H) = ν z • (v : H)

/-- **A selected irreducible subrepresentation** (Mœglin–Waldspurger X.5.1, p. 1205): `V` is
an irreducible closed invariant subspace with a nonzero `K`-fixed smooth vector, the centre of
the enveloping algebra acts on its smooth vectors by `ν`, and the Hecke algebra of `K` acts on
its `K`-fixed vectors by `c`. -/
def IsSelectedIrreducible (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) (V : Submodule ℂ H) : Prop :=
  IsIrreducibleSubrepresentation ρ V ∧
    (∃ v ∈ V, v ≠ 0 ∧ (∀ k ∈ K, ρ k v = v) ∧
      Archimedean.IsSmoothVector I (archimedeanAction ρ hρ ι) v) ∧
    HasInfinitesimalCharacter I ρ hρ ι ν V ∧ HasSphericalCharacter ρ K GV c V

/-- **The selected isotypic parts**: the isotypic parts of the selected irreducible
subrepresentations. -/
def selectedParts (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) : Set (isotypicParts ρ hρ) :=
  {E | ∃ V, IsSelectedIrreducible I ρ hρ ι ν K GV c V ∧ isotypicPart ρ hρ V = E}

/-- **The selected closed subspace**: the closure of the sum of the selected isotypic parts,
the subspace on which `DiscreteTermSeparation` compresses for `S = selectedParts`. -/
def selectedSubspace (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) : Submodule ℂ H :=
  (⨆ E : selectedParts I ρ hρ ι ν K GV c, (E.1 : Submodule ℂ H)).topologicalClosure

variable {I}

/-- **Transfer along intertwiners.** If bounded intertwiners `T : H → H'` and `T' : H' → H`
restrict to mutually inverse maps between `V` and `V'`, and `V'` is irreducible, then `V'` is
selected whenever `V` is. -/
theorem IsSelectedIrreducible.of_intertwining {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ρ' : Representation ℂ G H'} {hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖}
    {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {V : Submodule ℂ H} {V' : Submodule ℂ H'}
    (T : H →L[ℂ] H') (T' : H' →L[ℂ] H) (hT : ∀ g x, T (ρ g x) = ρ' g (T x))
    (hT' : ∀ g y, T' (ρ' g y) = ρ g (T' y)) (hTV : ∀ x ∈ V, T x ∈ V')
    (hT'V : ∀ y ∈ V', T' y ∈ V) (hTT' : ∀ y ∈ V', T (T' y) = y)
    (hT'T : ∀ x ∈ V, T' (T x) = x) (hV' : IsIrreducibleSubrepresentation ρ' V')
    (h : IsSelectedIrreducible I ρ hρ ι ν K GV c V) :
    IsSelectedIrreducible I ρ' hρ' ι ν K GV c V' := by
  obtain ⟨-, ⟨v, hvV, hv0, hvK, hvs⟩, hinf, hsph⟩ := h
  have hπ : ∀ g x, T (archimedeanAction ρ hρ ι g x) =
      archimedeanAction ρ' hρ' ι (MulEquiv.refl L g) (T x) := fun g x => by
    simp only [archimedeanAction_apply, MulEquiv.refl_apply, hT]
  have hπ' : ∀ g y, T' (archimedeanAction ρ' hρ' ι g y) =
      archimedeanAction ρ hρ ι (MulEquiv.refl L g) (T' y) := fun g y => by
    simp only [archimedeanAction_apply, MulEquiv.refl_apply, hT']
  have hid : ContMDiff I I ∞ (MulEquiv.refl L).symm := by
    rw [MulEquiv.refl_symm, MulEquiv.coe_refl]
    exact contMDiff_id
  have hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
          (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I (MulEquiv.refl L) X) := by
    intro a X
    rw [inverseDifferential_refl, AlgHom.id_apply]
  refine ⟨hV', ⟨T v, hTV v hvV, fun h0 => hv0 ?_, fun k hk => ?_,
    isSmoothVector_of_twistedIntertwining I _ _ _ hid T hπ hvs⟩, ?_, ?_⟩
  · rw [← hT'T v hvV, h0, map_zero]
  · rw [← hT, hvK k hk]
  · intro z w hw
    have hx : Archimedean.IsSmoothVector I (archimedeanAction ρ hρ ι) (T' w) :=
      isSmoothVector_of_twistedIntertwining I _ _ _ hid T' hπ' w.2
    have hw' : twistedSmoothMap I _ _ _ hid T hπ ⟨T' w, hx⟩ = w := Subtype.ext (hTT' w hw)
    conv_lhs => rw [← hw']
    rw [envelopingAction_twistedSmoothMap I _ _ _ hid T hπ _ hφ, AlgHom.id_apply,
      coe_twistedSmoothMap, hinf z ⟨T' w, hx⟩ (hT'V w hw), map_smul, hTT' w hw]
  · intro g hg s hs y hy hyK
    have hxK : ∀ k ∈ K, ρ k (T' y) = T' y := fun k hk => by rw [← hT', hyK k hk]
    have hsum := hsph g hg s hs (T' y) (hT'V y hy) hxK
    calc ∑ x ∈ s, ρ' x y = T (∑ x ∈ s, ρ x (T' y)) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun x _ => by rw [hT, hTT' y hy]
      _ = c g • y := by rw [hsum, map_smul, hTT' y hy]

/-- **Twist stability of the selection** (Mœglin–Waldspurger X.5.1: `θ(ν) = ν` and `c^V` is
`ω,θ̂`-invariant; the character `ω` of the source is written `χ` here). Let `U` be a twisted
unitary with `ρ(θ g) U = χ(g) U ρ(g)`, where `θ` preserves `K` and `GV`, `χ` is trivial on `K`
and on the image of `L`, and `c(θ g) = χ(g) c(g)` on `GV`. Let `θL` be a diffeomorphic automorphism of `L` lifting `θ`, and `φ` the algebra
endomorphism of the enveloping algebra induced by `dθL⁻¹`, preserving the centre and fixing `ν`.
Then the twist `U V` of a selected irreducible `V` is selected. -/
theorem IsSelectedIrreducible.map_twist {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {θ : G ≃* G} {χ : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
    (hU : TwistCovariant ρ θ χ U) (hθK : ∀ g, θ g ∈ K ↔ g ∈ K)
    (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV) (hχK : ∀ k ∈ K, χ k = 1)
    (hc : ∀ g ∈ GV, c (θ g) = χ g * c g) (θL : L ≃* L) (hθL : ContMDiff I I ∞ θL)
    (hθL' : ContMDiff I I ∞ θL.symm) (hι : ∀ g, ι (θL g) = θ (ι g)) (hχι : ∀ g, χ (ι g) = 1)
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I θL X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (hν : ∀ z (hz : z ∈ Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))),
      ν ⟨φ z, hφc z hz⟩ = ν ⟨z, hz⟩)
    {V : Submodule ℂ H} (h : IsSelectedIrreducible I ρ hρ ι ν K GV c V) :
    IsSelectedIrreducible I ρ hρ ι ν K GV c (twistImage U V) := by
  obtain ⟨hVirr, ⟨v, hvV, hv0, hvK, hvs⟩, hinf, hsph⟩ := h
  have hsK : ∀ x, θ.symm x ∈ K ↔ x ∈ K := fun x => by rw [← hθK, MulEquiv.apply_symm_apply]
  have hsGV : ∀ x, θ.symm x ∈ GV ↔ x ∈ GV := fun x => by
    rw [← hθGV, MulEquiv.apply_symm_apply]
  have key : ∀ g x, ρ g (U x) = (χ (θ.symm g) : ℂ) • U (ρ (θ.symm g) x) := fun g x => by
    rw [← hU (θ.symm g) x, MulEquiv.apply_symm_apply]
  have hfixK : ∀ x, (∀ k ∈ K, ρ k (U x) = U x) → ∀ k ∈ K, ρ k x = x := by
    intro x hx k hk
    have h1 := hU k x
    rw [hx (θ k) ((hθK k).2 hk), hχK k hk, Circle.coe_one, one_smul] at h1
    exact (U.injective h1).symm
  let Uc : H →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Uc' : H →L[ℂ] H := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUπ : ∀ g x, Uc (archimedeanAction ρ hρ ι g x) =
      archimedeanAction ρ hρ ι (θL g) (Uc x) := fun g x => by
    change U (ρ (ι g) x) = ρ (ι (θL g)) (U x)
    rw [hι, hU, hχι, Circle.coe_one, one_smul]
  have hUπ' : ∀ g y, Uc' (archimedeanAction ρ hρ ι g y) =
      archimedeanAction ρ hρ ι (θL.symm g) (Uc' y) := fun g y => by
    have h1 := hUπ (θL.symm g) (Uc' y)
    rw [MulEquiv.apply_symm_apply] at h1
    change U.symm (archimedeanAction ρ hρ ι g y) = archimedeanAction ρ hρ ι (θL.symm g) (U.symm y)
    change U (archimedeanAction ρ hρ ι (θL.symm g) (U.symm y)) =
      archimedeanAction ρ hρ ι g (U (U.symm y)) at h1
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [← h1, LinearIsometryEquiv.symm_apply_apply]
  have hθL'' : ContMDiff I I ∞ θL.symm.symm := by rw [MulEquiv.symm_symm]; exact hθL
  refine ⟨hU.irreducible_twistImage hVirr, ⟨U v, Submodule.mem_map_of_mem hvV,
    fun h0 => hv0 (by simpa using congrArg U.symm h0), fun k hk => ?_,
    isSmoothVector_of_twistedIntertwining I _ _ θL hθL' Uc hUπ hvs⟩, ?_, ?_⟩
  · rw [key, hvK _ ((hsK k).2 hk), hχK _ ((hsK k).2 hk), Circle.coe_one, one_smul]
  · intro z w hw
    obtain ⟨x, hx, hxw⟩ := hw
    have hxs : Archimedean.IsSmoothVector I (archimedeanAction ρ hρ ι) (Uc' w) :=
      isSmoothVector_of_twistedIntertwining I _ _ θL.symm hθL'' Uc' hUπ' w.2
    have hxe : Uc' w = x := by
      change U.symm w = x
      rw [← hxw]
      exact U.symm_apply_apply x
    have hw' : twistedSmoothMap I _ _ θL hθL' Uc hUπ ⟨Uc' w, hxs⟩ = w :=
      Subtype.ext (U.apply_symm_apply (w : H))
    conv_lhs => rw [← hw']
    rw [envelopingAction_twistedSmoothMap I _ _ θL hθL' Uc hUπ φ hφ, coe_twistedSmoothMap]
    have hz := hinf ⟨φ z, hφc _ z.2⟩ ⟨Uc' w, hxs⟩ (by show Uc' (w : H) ∈ V; rw [hxe]; exact hx)
    change Uc ((SmoothVectorManifold.envelopingAction I (archimedeanAction ρ hρ ι) (φ z)
      ⟨Uc' w, hxs⟩ : H)) = _
    rw [hz, hν z z.2, map_smul]
    change ν z • U (U.symm w) = ν z • (w : H)
    rw [U.apply_symm_apply]
  · intro g hg s hs y hy hyK
    obtain ⟨x, hx, rfl⟩ := hy
    have hxK := hfixK x hyK
    have hs' := hs.map θ.symm hsK
    have hgs : θ.symm g ∈ GV := (hsGV g).2 hg
    have hsum := hsph (θ.symm g) hgs _ hs' x hx hxK
    rw [Finset.sum_map] at hsum
    have hχs : ∀ y ∈ s, (χ (θ.symm y) : ℂ) = χ (θ.symm g) := by
      intro y hy
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hs.1 y hy
      simp only [map_mul, hχK _ ((hsK k₁).2 hk₁), hχK _ ((hsK k₂).2 hk₂), one_mul, mul_one]
    have hcg : c g = χ (θ.symm g) * c (θ.symm g) := by
      rw [← hc _ hgs, MulEquiv.apply_symm_apply]
    change ∑ y ∈ s, ρ y (U x) = c g • U x
    calc ∑ y ∈ s, ρ y (U x) = ∑ y ∈ s, (χ (θ.symm g) : ℂ) • U (ρ (θ.symm y) x) :=
          Finset.sum_congr rfl fun y hy => by rw [key, hχs y hy]
      _ = (χ (θ.symm g) : ℂ) • U (∑ y ∈ s, ρ (θ.symm.toEquiv.toEmbedding y) x) := by
          rw [← Finset.smul_sum, map_sum]
          rfl
      _ = c g • U x := by rw [hsum, map_smul, smul_smul, hcg]

/-- **Independence of the representative.** Selection depends only on the unitary
equivalence class: an irreducible subrepresentation unitarily equivalent to a selected one is
selected. -/
theorem IsSelectedIrreducible.of_mem_equivalentIrreducibles [CompleteSpace H]
    {ρ : Representation ℂ G H} {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {V W : Submodule ℂ H}
    (h : IsSelectedIrreducible I ρ hρ ι ν K GV c V)
    (hW : W ∈ equivalentIrreducibles (boundedAction ρ hρ) V) :
    IsSelectedIrreducible I ρ hρ ι ν K GV c W := by
  obtain ⟨hWi, e, he⟩ := hW
  have hWirr := (isIrreducibleInvariantSubspace_boundedAction_iff hρ).1 hWi
  have hVi : ∀ g, ∀ x ∈ V, ρ g x ∈ V := h.1.2.2.1
  have hWv : ∀ g, ∀ x ∈ W, ρ g x ∈ W := hWirr.2.2.1
  have : CompleteSpace V := h.1.1.completeSpace_coe
  have : CompleteSpace W := hWirr.1.completeSpace_coe
  have he' : ∀ g (x : W), (e ⟨ρ g x, hWv g x x.2⟩ : H) = ρ g (e x) := fun g x => he g x
  have hes : ∀ g (y : V), (e.symm ⟨ρ g y, hVi g y y.2⟩ : H) = ρ g (e.symm y) := by
    intro g y
    have h1 := he' g (e.symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    have h2 : e ⟨ρ g (e.symm y), hWv g _ (e.symm y).2⟩ = ⟨ρ g y, hVi g y y.2⟩ := Subtype.ext h1
    rw [← h2, LinearIsometryEquiv.symm_apply_apply]
  have hP : ∀ (Q : Submodule ℂ H) [Q.HasOrthogonalProjection]
      (hQ : ∀ g, ∀ x ∈ Q, ρ g x ∈ Q) (g : G) (x : H),
      Q.orthogonalProjectionOnto (ρ g x) =
        ⟨ρ g (Q.orthogonalProjectionOnto x), hQ g _ (Q.orthogonalProjectionOnto x).2⟩ := by
    intro Q _ hQ g x
    exact Subtype.ext (starProjection_map_comm ρ hρ hQ g x)
  have hPself : ∀ (Q : Submodule ℂ H) [Q.HasOrthogonalProjection] (y : H) (hy : y ∈ Q),
      Q.orthogonalProjectionOnto y = ⟨y, hy⟩ := fun Q _ y hy =>
    Subtype.ext ((Submodule.starProjection_eq_self_iff (K := Q)).2 hy)
  let T : H →L[ℂ] H := W.subtypeL ∘L
    ((e.symm.toContinuousLinearEquiv : V →L[ℂ] W) ∘L V.orthogonalProjectionOnto)
  let T' : H →L[ℂ] H := V.subtypeL ∘L
    ((e.toContinuousLinearEquiv : W →L[ℂ] V) ∘L W.orthogonalProjectionOnto)
  have hTa : ∀ x, T x = e.symm (V.orthogonalProjectionOnto x) := fun x => rfl
  have hT'a : ∀ y, T' y = e (W.orthogonalProjectionOnto y) := fun y => rfl
  refine h.of_intertwining T T' (fun g x => ?_) (fun g y => ?_) (fun x _ => ?_) (fun y _ => ?_)
    (fun y hy => ?_) (fun x hx => ?_) hWirr
  · rw [hTa, hTa, hP V hVi g x, hes]
  · rw [hT'a, hT'a, hP W hWv g y, he']
  · rw [hTa]; exact (e.symm _).2
  · rw [hT'a]; exact (e _).2
  · rw [hTa, hT'a, hPself W y hy, hPself V _ (e ⟨y, hy⟩).2]
    simp
  · rw [hT'a, hTa, hPself V x hx, hPself W _ (e.symm ⟨x, hx⟩).2]
    simp

variable (I) in
/-- The selected irreducible subrepresentations. -/
def selectedIrreducibles (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) : Set (Submodule ℂ H) :=
  {V | IsSelectedIrreducible I ρ hρ ι ν K GV c V}

/-- **The selected closed subspace is the closure of the sum of the selected irreducible
subrepresentations**: the full isotypic parts of the selected classes, and not only the chosen
representatives, are already spanned by selected irreducibles. -/
theorem selectedSubspace_eq [CompleteSpace H] (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) :
    selectedSubspace I ρ hρ ι ν K GV c =
      (sSup (selectedIrreducibles I ρ hρ ι ν K GV c)).topologicalClosure := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun E => ?_)
      (Submodule.isClosed_topologicalClosure _)
    obtain ⟨V, hV, hE⟩ := E.2
    rw [← hE]
    exact Submodule.topologicalClosure_mono
      (sSup_le_sSup fun W hW => hV.of_mem_equivalentIrreducibles hW)
  · refine Submodule.topologicalClosure_mono (sSup_le fun V hV => ?_)
    have hmem : (⟨isotypicPart ρ hρ V, V, hV.1, rfl⟩ : isotypicParts ρ hρ) ∈
        selectedParts I ρ hρ ι ν K GV c := ⟨V, hV, rfl⟩
    exact (le_isotypicPart hρ hV.1).trans
      (le_iSup (fun E : selectedParts I ρ hρ ι ν K GV c => (E.1 : Submodule ℂ H)) ⟨_, hmem⟩)

/-- The selected subspace lies in the discrete part: it retains every selected discrete
summand, cuspidal or residual, and nothing of the continuous spectrum. -/
theorem selectedSubspace_le_discretePart (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) :
    selectedSubspace I ρ hρ ι ν K GV c ≤ discretePart ρ := by
  refine Submodule.topologicalClosure_minimal _ (iSup_le fun E => ?_)
    (Submodule.isClosed_topologicalClosure _)
  obtain ⟨V, -, hE⟩ := E.2
  rw [← hE]
  exact Submodule.topologicalClosure_mono
    (sSup_le_sSup fun W hW => (isIrreducibleInvariantSubspace_boundedAction_iff hρ).1 hW.1)

/-- The selected subspace is invariant. -/
theorem selectedSubspace_invariant [CompleteSpace H] (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) :
    ∀ g, ∀ x ∈ selectedSubspace I ρ hρ ι ν K GV c,
      ρ g x ∈ selectedSubspace I ρ hρ ι ν K GV c := by
  rw [selectedSubspace_eq]
  exact topologicalClosure_sSup_invariant ρ hρ _ fun V hV => hV.1.2.2.1

/-- **Independence of representatives, at the level of isotypic parts.** The isotypic part of
an irreducible `W` is selected exactly when `W` itself is selected; this uses that two
irreducibles have the same isotypic part only when they are unitarily equivalent
(`isotypicPart_eq_iff`). -/
theorem isotypicPart_mem_selectedParts_iff [CompleteSpace H] {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {W : Submodule ℂ H}
    (hW : IsIrreducibleSubrepresentation ρ W) :
    (⟨isotypicPart ρ hρ W, W, hW, rfl⟩ : isotypicParts ρ hρ) ∈
        selectedParts I ρ hρ ι ν K GV c ↔ IsSelectedIrreducible I ρ hρ ι ν K GV c W := by
  constructor
  · rintro ⟨V, hV, hE⟩
    have hVW : isotypicPart ρ hρ V = isotypicPart ρ hρ W := hE
    exact hV.of_mem_equivalentIrreducibles ((isotypicPart_eq_iff hρ hV.1 hW).1 hVW)
  · exact fun h => ⟨W, h, rfl⟩

omit [CompleteSpace A] [I.Boundaryless] [LieGroup I ∞ L] [LieGroup I (minSmoothness ℝ 3) L] in
theorem map_topologicalClosure_sSup_le {f : H →ₗ[ℂ] H'} (hf : Continuous f)
    {S : Set (Submodule ℂ H)} {S' : Set (Submodule ℂ H')} (hSS' : ∀ V ∈ S, V.map f ∈ S') :
    (sSup S).topologicalClosure.map f ≤ (sSup S').topologicalClosure := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.topologicalClosure_minimal _ (sSup_le fun V hV => ?_)
    ((Submodule.isClosed_topologicalClosure _).preimage hf)
  intro x hx
  exact Submodule.le_topologicalClosure _ (le_sSup (hSS' V hV) (Submodule.mem_map_of_mem hx))

/-- **Transport along a unitary equivalence.** A unitary intertwiner `W : H ≃ H'` carries
selected irreducibles of `ρ` to selected irreducibles of `ρ'`. -/
theorem IsSelectedIrreducible.map_linearIsometryEquiv {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ρ' : Representation ℂ G H'} {hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖}
    {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} (W : H ≃ₗᵢ[ℂ] H') (hW : ∀ g x, W (ρ g x) = ρ' g (W x))
    {V : Submodule ℂ H} (h : IsSelectedIrreducible I ρ hρ ι ν K GV c V) :
    IsSelectedIrreducible I ρ' hρ' ι ν K GV c (V.map W.toLinearEquiv.toLinearMap) := by
  have hW' : ∀ g y, W.symm (ρ' g y) = ρ g (W.symm y) := fun g y => by
    rw [← W.apply_symm_apply (ρ' g y), ← W.apply_symm_apply y, ← hW,
      W.symm_apply_apply, W.symm_apply_apply, W.apply_symm_apply]
  refine h.of_intertwining W.toContinuousLinearEquiv.toContinuousLinearMap
    W.symm.toContinuousLinearEquiv.toContinuousLinearMap hW hW' (fun x hx => ?_)
    (fun y hy => ?_) (fun y _ => W.apply_symm_apply y) (fun x _ => W.symm_apply_apply x)
    (h.1.map_linearIsometryEquiv W hW)
  · exact Submodule.mem_map_of_mem hx
  · obtain ⟨x, hx, rfl⟩ := hy
    change W.symm (W x) ∈ V
    rwa [W.symm_apply_apply]

/-- **Transport of the selected subspace** along a unitary equivalence. -/
theorem selectedSubspace_map_linearIsometryEquiv [CompleteSpace H] [CompleteSpace H']
    (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (ρ' : Representation ℂ G H')
    (hρ' : ∀ g x, ‖ρ' g x‖ = ‖x‖) (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) (W : H ≃ₗᵢ[ℂ] H') (hW : ∀ g x, W (ρ g x) = ρ' g (W x)) :
    (selectedSubspace I ρ hρ ι ν K GV c).map W.toLinearEquiv.toLinearMap =
      selectedSubspace I ρ' hρ' ι ν K GV c := by
  have hW' : ∀ g y, W.symm (ρ' g y) = ρ g (W.symm y) := fun g y => by
    rw [← W.apply_symm_apply (ρ' g y), ← W.apply_symm_apply y, ← hW,
      W.symm_apply_apply, W.symm_apply_apply, W.apply_symm_apply]
  rw [selectedSubspace_eq, selectedSubspace_eq]
  apply le_antisymm
  · exact map_topologicalClosure_sSup_le W.continuous fun V hV => hV.map_linearIsometryEquiv W hW
  · intro y hy
    have h2 := map_topologicalClosure_sSup_le (f := W.symm.toLinearEquiv.toLinearMap)
      (S' := selectedIrreducibles I ρ hρ ι ν K GV c) W.symm.continuous (fun V hV =>
        IsSelectedIrreducible.map_linearIsometryEquiv (hρ' := hρ) W.symm hW' hV)
      (Submodule.mem_map_of_mem hy)
    refine ⟨W.symm y, h2, ?_⟩
    exact W.apply_symm_apply y

/-- **Twist stability of the selected subspace**: under the hypotheses of
`IsSelectedIrreducible.map_twist`, the twisted unitary carries the selected subspace into
itself. -/
theorem selectedSubspace_map_twist_le [CompleteSpace H] {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {θ : G ≃* G} {χ : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
    (hU : TwistCovariant ρ θ χ U) (hθK : ∀ g, θ g ∈ K ↔ g ∈ K)
    (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV) (hχK : ∀ k ∈ K, χ k = 1)
    (hc : ∀ g ∈ GV, c (θ g) = χ g * c g) (θL : L ≃* L) (hθL : ContMDiff I I ∞ θL)
    (hθL' : ContMDiff I I ∞ θL.symm) (hι : ∀ g, ι (θL g) = θ (ι g)) (hχι : ∀ g, χ (ι g) = 1)
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I θL X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (hν : ∀ z (hz : z ∈ Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))),
      ν ⟨φ z, hφc z hz⟩ = ν ⟨z, hz⟩) :
    (selectedSubspace I ρ hρ ι ν K GV c).map U.toLinearEquiv.toLinearMap ≤
      selectedSubspace I ρ hρ ι ν K GV c := by
  rw [selectedSubspace_eq]
  exact map_topologicalClosure_sSup_le U.continuous fun V hV =>
    IsSelectedIrreducible.map_twist hU hθK hθGV hχK hc θL hθL hθL' hι hχι φ hφ hφc hν hV

/-- **The twist maps selected isotypic parts to selected isotypic parts**: under the hypotheses
of `IsSelectedIrreducible.map_twist`, the twist `U E` of a selected isotypic part `E` (an
isotypic part by `TwistCovariant.mem_isotypicParts_iff`) is selected. -/
theorem twistImage_mem_selectedParts {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {θ : G ≃* G} {χ : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
    (hU : TwistCovariant ρ θ χ U) (hθK : ∀ g, θ g ∈ K ↔ g ∈ K)
    (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV) (hχK : ∀ k ∈ K, χ k = 1)
    (hc : ∀ g ∈ GV, c (θ g) = χ g * c g) (θL : L ≃* L) (hθL : ContMDiff I I ∞ θL)
    (hθL' : ContMDiff I I ∞ θL.symm) (hι : ∀ g, ι (θL g) = θ (ι g)) (hχι : ∀ g, χ (ι g) = 1)
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I θL X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (hν : ∀ z (hz : z ∈ Subalgebra.center ℂ
      (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))),
      ν ⟨φ z, hφc z hz⟩ = ν ⟨z, hz⟩)
    {E : isotypicParts ρ hρ} (hE : E ∈ selectedParts I ρ hρ ι ν K GV c) :
    (⟨twistImage U E.1, (hU.mem_isotypicParts_iff hρ E.1).1 E.2⟩ : isotypicParts ρ hρ) ∈
      selectedParts I ρ hρ ι ν K GV c := by
  obtain ⟨V, hV, hVE⟩ := hE
  refine ⟨twistImage U V,
    IsSelectedIrreducible.map_twist hU hθK hθGV hχK hc θL hθL hθL' hι hχι φ hφ hφc hν hV, ?_⟩
  change isotypicPart ρ hρ (twistImage U V) = twistImage U E.1
  rw [← hU.twistImage_isotypicPart hρ V, hVE]

end Selection

end Langlands.TraceFormula.TwistedDiscrete
