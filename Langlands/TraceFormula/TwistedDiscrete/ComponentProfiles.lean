import Langlands.TraceFormula.TwistedDiscrete.FiniteLengthProfiles
import Langlands.TraceFormula.TwistedDiscrete.CharacterTransport
import Langlands.TraceFormula.TwistedDiscrete.ComponentTangent
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.PolarFactors

/-! # Finite compact profiles on the identity component -/

noncomputable section

open Module Matrix Langlands.Archimedean Langlands.RealReductive
open Langlands.RealReductive.RealReductiveGroup
open scoped ContDiff Manifold TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

attribute [local instance 100] LieRing.ofAssociativeRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Admissibility

private def evaluations {K V : Type*} [AddCommGroup V] [Module ℂ V] (t : K → V) :
    Module.Dual ℂ V →ₗ[ℂ] (K → ℂ) :=
  LinearMap.pi fun k => Module.Dual.eval ℂ V (t k)

omit [IsTopologicalGroup G] in
/-- If every finite-dimensional space of allowed compact profiles cuts out a
finite-dimensional subspace inside `W`, the representation is admissible and
all compact-finite vectors belong to `W`. -/
theorem admissible_of_profiles (π : HilbertRepresentation G) (K : Subgroup G)
    (W : Submodule ℂ π.Space)
    (h : ∀ E : Submodule ℂ (K → ℂ), FiniteDimensional ℂ E →
      ∃ X : Submodule ℂ π.Space, FiniteDimensional ℂ X ∧ X ≤ W ∧
        ∀ x : π.Space, (∀ ℓ : π.Space →L[ℂ] ℂ, (fun k : K => ℓ (π.action k.val x)) ∈ E) → x ∈ X) :
    IsAdmissibleLC π.action K ∧ kFiniteVectors (linearRepresentation π.action) K ≤ W := by
  constructor
  · intro d τ _
    change FiniteDimensional ℂ (intertwiners π.action K d τ)
    let E := LinearMap.range (evaluations (fun k : K => τ k))
    obtain ⟨X,hX,_,hmem⟩ := h E (by unfold E; infer_instance)
    let T := intertwiners π.action K d τ
    have him (f : T) (v : Fin d → ℂ) : f.val v ∈ X := by
      apply hmem
      intro ℓ
      refine ⟨(ℓ.toLinearMap.comp f.val).comp ((Matrix.mulVecBilin ℂ ℂ).flip v),?_⟩
      funext k
      change ℓ (f.val (τ k *ᵥ v)) = ℓ (π.action k.val (f.val v))
      rw [f.property k v]
    let e : T →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] X) :=
      { toFun := fun f => f.val.codRestrict X (him f)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective e fun f g he => Subtype.ext
      (LinearMap.ext fun v => congrArg (fun b => (b v : X).val) he)
  · intro x hx
    let S := Submodule.span ℂ (Set.range fun k : K => π.action k.val x)
    have : FiniteDimensional ℂ S := hx
    let a : K → S := fun k => ⟨π.action k.val x, Submodule.subset_span ⟨k,rfl⟩⟩
    obtain ⟨X,_,hX,hmem⟩ := h (LinearMap.range (evaluations a)) (by infer_instance)
    exact hX (hmem x fun ℓ => ⟨ℓ.toLinearMap.comp S.subtype,rfl⟩)

end Admissibility

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] (R : RealReductiveGroup 𝔸 G)
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : G →* H →L[ℂ] H)

local notation "G₀" => Subgroup.connectedComponentOfOne G
local notation "K" => R.maximalCompact
local notation "K₀" => R.identityComponent.maximalCompact

private theorem compactComponent (g : G₀) : g ∈ K₀ ↔ g.val ∈ K := by
  rw [mem_maximalCompact_iff_dagger_mul_self, mem_maximalCompact_iff_dagger_mul_self]
  rfl

private theorem lift_profiles (E : Submodule ℂ (K₀ → ℂ)) [FiniteDimensional ℂ E] :
    ∃ F : Submodule ℂ (K → ℂ), FiniteDimensional ℂ F ∧ ∀ x : H,
      (∀ ℓ : H →L[ℂ] ℂ, (fun k : K₀ => ℓ (σ k.val.val x)) ∈ E) →
      ∀ ℓ : H →L[ℂ] ℂ, (fun k : K => ℓ (σ k.val x)) ∈ F := by
  classical
  let U : K → Set G := fun k => (fun g => k.val⁻¹ * g) ⁻¹' (G₀ : Set G)
  obtain ⟨t,ht⟩ := R.isCompact_maximalCompact.elim_finite_subcover U
    (fun k => R.isOpen_connectedComponentOfOne.preimage (continuous_const.mul continuous_id))
    (fun g hg => Set.mem_iUnion.mpr ⟨⟨g,hg⟩, show g⁻¹ * g ∈ G₀ by simp⟩)
  have hd (k : K) : ∃ i : t, ∃ u : K₀, k.val = i.val.val * u.val.val := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (ht k.property)
    obtain ⟨hit,hki⟩ := Set.mem_iUnion.mp hi
    let u : G₀ := ⟨i.val⁻¹ * k.val,hki⟩
    refine ⟨⟨i,hit⟩,⟨u,(compactComponent R u).mpr ((K).mul_mem ((K).inv_mem i.property) k.property)⟩,?_⟩
    exact (mul_inv_cancel_left i.val k.val).symm
  choose i u hu using hd
  let f : (t → E) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun b k => (b (i k)).val (u k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearMap.range f,by infer_instance,fun x hx ℓ => ?_⟩
  refine ⟨fun a => ⟨_,hx (ℓ.comp (σ a.val.val))⟩,?_⟩
  funext k
  change ℓ (σ (i k).val.val (σ (u k).val.val x)) = ℓ (σ k.val x)
  rw [hu k, map_mul]
  rfl

variable [CompleteSpace H] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [CompleteSpace P] [FiniteDimensional ℝ P] [ChartedSpace P G] [LieGroup 𝓘(ℝ,P) ∞ G]
  [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) G] [T2Space G] [LocallyCompactSpace G]

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.identityComponent.lieAlgebra G₀ := R.identityComponent.expChartedSpace
private local instance : LieGroup 𝓘(ℝ,R.identityComponent.lieAlgebra) ∞ G₀ := R.identityComponent.lieGroup ∞

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
  (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ,P) G))

/-- For a closed invariant subspace, finite-dimensionality and a common smooth
character at each finite profile imply a uniform linear bound on all profiles. -/
theorem linear_profile_bound
    (hj : ContMDiff 𝓘(ℝ,R.identityComponent.lieAlgebra) 𝓘(ℝ,P) ∞ (Subgroup.subtype G₀))
    (hc : IsContinuousRepresentation σ) (hu : ∀ g x y, inner ℂ (σ g x) (σ g y) = inner ℂ x y)
    (S : Submodule ℂ H) (hS : IsClosed (S : Set H)) (hs : ∀ g, ∀ x ∈ S, σ g x ∈ S)
    (ν : Z →ₐ[ℂ] ℂ)
    (hcut : ∀ E : Submodule ℂ (K → ℂ), FiniteDimensional ℂ E →
      ∃ W : Submodule ℂ H, FiniteDimensional ℂ W ∧ W ≤ smoothCharacterSpace P σ ν ∧
        ∀ x ∈ S, (∀ ℓ : H →L[ℂ] ℂ, (fun k : K => ℓ (σ k.val x)) ∈ E) → x ∈ W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ E : Submodule ℂ (K → ℂ), FiniteDimensional ℂ E →
      ∀ X : Submodule ℂ H, X ≤ S →
        (∀ x ∈ X, ∀ ℓ : H →L[ℂ] ℂ, (fun k : K => ℓ (σ k.val x)) ∈ E) →
        FiniteDimensional ℂ X ∧ (finrank ℂ X : ℝ) ≤ C * finrank ℂ E := by
  let V : HilbertRepresentation G₀ :=
    { Space := H
      action := σ.comp (Subgroup.subtype G₀)
      continuous_action := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) }
  let π := V.restrictSub S hS (fun g => hs g.val)
  let L : π.Space →L[ℂ] H := S.subtypeL
  have hinj : Function.Injective L := Subtype.val_injective
  have ha : IsAdmissibleLC π.action K₀ ∧ kFiniteVectors (linearRepresentation π.action) K₀ ≤
      (smoothCharacterSpace P σ ν).comap L.toLinearMap := by
    refine admissible_of_profiles π K₀ _ fun E hE => ?_
    obtain ⟨F,hF,hl⟩ := lift_profiles R σ E
    obtain ⟨W,hW,hchar,hw⟩ := hcut F hF
    let X := W.comap L.toLinearMap
    let f : X →ₗ[ℂ] W := (L.toLinearMap.comp X.subtype).codRestrict W fun x => x.property
    refine ⟨X,FiniteDimensional.of_injective f (fun x y h => Subtype.ext (hinj
      (congrArg (fun w : W => w.val) h))),fun _ h => hchar h,fun x hx => ?_⟩
    exact hw (L x) x.property (hl (L x) fun ℓ => hx (ℓ.comp L))
  let : ConnectedSpace G₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have hπ : π.IsUnitary := fun g x y => hu g.val (L x) (L y)
  obtain ⟨C,hC,hb⟩ := finiteLength_profile_bound R.identityComponent π
    R.identityComponent.isInnerType_of_connectedSpace hπ ha.1 (fun ρ dπ hHC =>
      character_of_embedding R.identityComponent π σ (Subgroup.subtype G₀) hj L (fun _ _ => rfl)
        (MatrixRealization.component_tangent_bijective R hj) hinj ν (fun x => ha.2 x.property.1)
        ρ dπ hHC)
  refine ⟨C,hC,fun E hE X hXS hx => ?_⟩
  let r : E →ₗ[ℂ] (K₀ → ℂ) :=
    { toFun := fun f k => f.val ⟨k.val.val,(compactComponent R k.val).mp k.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : CompleteSpace S := hS.completeSpace_coe
  let i : X →ₗ[ℂ] π.Space := Submodule.inclusion hXS
  have hi : Function.Injective i := Submodule.inclusion_injective hXS
  obtain ⟨hf,hle⟩ := hb (LinearMap.range r) (by infer_instance) (LinearMap.range i) (by
    rintro _ ⟨x,rfl⟩ ℓ
    refine ⟨⟨_,hx x.val x.property (ℓ.comp S.orthogonalProjectionOnto)⟩,?_⟩
    funext k
    change ℓ (S.orthogonalProjectionOnto (L (π.action k.val (i x)))) = _
    exact congrArg ℓ (S.orthogonalProjectionOnto_mem_subspace_eq_self (π.action k.val (i x))))
  rw [(LinearEquiv.ofInjective i hi).symm.finrank_eq] at hle
  exact ⟨LinearEquiv.finiteDimensional (LinearEquiv.ofInjective i hi).symm,
    hle.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r.finrank_range_le) hC)⟩

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
