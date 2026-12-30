import Langlands.Stabilization.TwistedElliptic.CompactInertiaFiniteness
import Langlands.Stabilization.Ordinary.UnramifiedOpenSubgroupsProof
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Langlands.Galois.Local.ResidueProjectionInertia
import Langlands.Global.FiniteCompletionIntegers
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.IndexNormal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # From compact adelic tests to unramified normal cores -/

noncomputable section

open scoped TensorProduct NumberField NumberField.AdeleRing Topology ValuativeRel
open Langlands.Global Langlands.Galois IsLocalRing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Stabilization.TwistedElliptic

universe u

namespace CompactInertia

/-- The overgroups of an open normal subgroup are pulled back from a finite quotient. -/
private theorem finite_overgroups {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (H : Subgroup G)
    (ho : IsOpen (H : Set G)) (hn : H.Normal) : (Set.Ici H).Finite := by
  have : Finite (G ⧸ H) := H.quotient_finite_of_isOpen ho
  have : Finite (Subgroup (G ⧸ H)) :=
    Finite.of_injective (fun J : Subgroup (G ⧸ H) => (J : Set (G ⧸ H))) SetLike.coe_injective
  let q := QuotientGroup.mk' H
  refine (Set.finite_range (fun J : Subgroup (G ⧸ H) => J.comap q)).subset ?_
  intro U hU
  refine ⟨U.map q, Subgroup.comap_map_eq_self ?_⟩
  exact (QuotientGroup.ker_mk' H).le.trans hU

private theorem open_core {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (U : Subgroup G)
    (ho : IsOpen (U : Set G)) : IsOpen (U.normalCore : Set G) := by
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen ho
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact U.normalCore.isOpen_of_isClosed_of_finiteIndex
    (U.normalCore_isClosed (U.isClosed_of_isOpen ho))

variable {F : Type u} [Field F]

/-- Choose one distinguishing element for each nonidentity embedding of a finite
subextension. If the element and the inverse difference are integral, an inertia
automorphism cannot induce that embedding. -/
private theorem neighborhood_coefficients {W : Set (Gal F)} (hW : W ∈ 𝓝 1) :
    ∃ B : Set (AlgebraicClosure F), B.Finite ∧
      ∀ (σ : Gal F) {E : Type u} [Field E] [Algebra F E]
        (i : AlgebraicClosure F →ₐ[F] E) (V : ValuationSubring E),
        (∀ k ∈ B, i k ∈ V) →
        (∀ k, i k ∈ V → ∃ y : V, (y : E) = i (σ k - k) ∧ y ∈ maximalIdeal V) → σ ∈ W := by
  classical
  obtain ⟨L, hL, hfix⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) W).mp hW
  have hsep (t : L →ₐ[F] AlgebraicClosure F) : ∃ x : L, t x = L.val x → t = L.val := by
    by_cases h : t = L.val
    · exact ⟨0, fun _ => h⟩
    obtain ⟨x, hx⟩ := not_forall.mp (fun e : ∀ x, t x = L.val x => h (AlgHom.ext e))
    exact ⟨x, fun e => (hx e).elim⟩
  choose x hx using hsep
  let a (t : L →ₐ[F] AlgebraicClosure F) := L.val (x t)
  let b (t : L →ₐ[F] AlgebraicClosure F) := (t (x t) - a t)⁻¹
  refine ⟨Set.range a ∪ Set.range b, (Set.finite_range a).union (Set.finite_range b), ?_⟩
  intro σ E _ _ i V hint hres
  let t := σ.toAlgHom.comp L.val
  have ht : t = L.val := by
    apply hx t
    by_contra hne
    obtain ⟨y, hy, hm⟩ := hres (a t) (hint _ (.inl ⟨t, rfl⟩))
    have hb : i (b t) ∈ V := hint _ (.inr ⟨t, rfl⟩)
    refine (notMem_maximalIdeal.mpr (show IsUnit y from ?_)) hm
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hb⟩, Subtype.ext ?_⟩
    change (y : E) * i (b t) = 1
    rw [hy, ← map_mul]
    change i ((t (x t) - L.val (x t)) * (t (x t) - L.val (x t))⁻¹) = 1
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
  refine hfix ((IntermediateField.mem_fixingSubgroup_iff L σ).mpr ?_)
  exact fun k hk => DFunLike.congr_fun ht (⟨k, hk⟩ : L)

variable [NumberField F]

/-- A single scalar suffices to make a finite set integral under every embedding
into a field with a valuation ring containing the image of that scalar. -/
private theorem coefficient_denominator {D : Set (AlgebraicClosure F)} (hD : D.Finite) :
    ∃ r : F, ∀ {E : Type u} [Field E] [Algebra F E]
      (i : AlgebraicClosure F →ₐ[F] E) (V : ValuationSubring E),
      algebraMap F E r ∈ V → ∀ k ∈ D, i k ∈ V := by
  classical
  have : Algebra.IsAlgebraic ℤ (AlgebraicClosure F) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (Algebra.IsAlgebraic.trans ℚ F (AlgebraicClosure F))
  obtain ⟨d, hd, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ hD.toFinset
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd
  refine ⟨(d : F)⁻¹, ?_⟩
  intro E _ _ i V hr k hk
  have hi : IsIntegral ℤ (i (d • k)) :=
    map_isIntegral_int i (hint k (hD.mem_toFinset.mpr hk))
  have hmem : i (d • k) ∈ V := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.tower_top (A := V))
    rw [← hy]
    exact y.property
  have heq : d • k = algebraMap F (AlgebraicClosure F) (d : F) * k := by
    rw [zsmul_eq_mul, map_intCast]
  have h := V.mul_mem _ _ hr hmem
  rw [heq, map_mul, i.commutes, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdF, map_one, one_mul] at h
  exact h

/-- The restricted product condition holds uniformly on a compact set. -/
private theorem integral_outside {C : Set 𝔸[F]} (hC : IsCompact C) :
    ∃ S : Finset (FinitePlace F), ∀ v ∉ S, ∀ a ∈ C, finiteProjection F v a ∈
      v.adicCompletionIntegers F := by
  classical
  let U (S : Finset (FinitePlace F)) : Set 𝔸[F] :=
    {a | ∀ v ∉ S, a.2 v ∈ v.adicCompletionIntegers F}
  have hopen (S : Finset (FinitePlace F)) : IsOpen (U S) := by
    have ho : IsOpen {a : FiniteAdeles F | ∀ v ∉ S, a v ∈ v.adicCompletionIntegers F} :=
      RestrictedProduct.isOpen_forall_imp_mem (fun v => Valued.isOpen_valuationSubring _)
    exact ho.preimage (continuous_snd : Continuous fun a : 𝔸[F] => a.2)
  have hcov : C ⊆ ⋃ S, U S := by
    intro a _
    have h := Filter.eventually_cofinite.mp a.2.cofinite_mem_adicCompletionIntegers
    refine Set.mem_iUnion.mpr ⟨h.toFinset, fun v hv => ?_⟩
    exact not_not.mp fun hn => hv (h.mem_toFinset.mpr hn)
  have hmono : Monotone U := fun _ _ h _ ha v hv => ha v (fun h' => hv (h h'))
  obtain ⟨S, hS⟩ := hC.elim_directed_cover U hopen hcov hmono.directed_le
  exact ⟨S, fun v hv a ha => hS ha v hv⟩

private theorem difference_in_maximalIdeal {E : Type u} [Field E] {V : ValuationSubring E}
    {x y : V} (h : residue V y = residue V x) :
    ∃ z : V, (z : E) = (y : E) - x ∧ z ∈ maximalIdeal V := by
  refine ⟨y - x, rfl, ?_⟩
  rw [← residue_eq_zero_iff, map_sub, h, sub_self]

set_option maxHeartbeats 800000 in
/-- The valuation on the local algebraic closure extends the adic one, and local
inertia satisfies the residue test on its whole valuation ring. -/
private theorem local_ring (v : FinitePlace F)
    (τ : AlgebraicClosure (FiniteCompletion F v) ≃ₐ[FiniteCompletion F v]
      AlgebraicClosure (FiniteCompletion F v)) (hτ : τ ∈ Ordinary.finitePlaceInertia v) :
    ∃ V : ValuationSubring (AlgebraicClosure (FiniteCompletion F v)),
      (∀ a : FiniteCompletion F v, a ∈ v.adicCompletionIntegers F →
        algebraMap (FiniteCompletion F v) (AlgebraicClosure (FiniteCompletion F v)) a ∈ V) ∧
      (∀ x : V, ∃ y : V, (y : AlgebraicClosure (FiniteCompletion F v)) = τ x - x ∧
        y ∈ maximalIdeal V) := by
  let K := FiniteCompletion F v
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let : ValuativeRel K := FiniteCompletion.valuativeRel v
  have : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
  refine ⟨LocalGalois.closureIntegers K, ?_, ?_⟩
  · intro a ha
    let b : 𝒪[K] := ⟨a, (FiniteCompletion.mem_canonicalIntegers_iff v a).mpr ha⟩
    exact (LocalGalois.localIntegerMap K b).property
  · intro x
    have hr := (LocalGalois.SepClosed.mem_absoluteInertia_iff K (AlgebraicClosure K) τ).mp hτ x
    exact difference_in_maximalIdeal (V := LocalGalois.closureIntegers K) hr

/-- Evaluate the adelic factor and use the given embedding on the geometric factor. -/
private theorem evaluation (v : FinitePlace F)
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure (FiniteCompletion F v))
    (τ : AlgebraicClosure (FiniteCompletion F v) ≃ₐ[FiniteCompletion F v]
      AlgebraicClosure (FiniteCompletion F v)) :
    ∃ e : GeomAdeles F →ₐ[F] AlgebraicClosure (FiniteCompletion F v),
      (∀ z, τ (e z) = e (Adelic.sigma (decompositionMonoidHom (FiniteCompletion F v) i τ) z)) ∧
      (∀ a, e (1 ⊗ₜ[F] a) = algebraMap (FiniteCompletion F v)
        (AlgebraicClosure (FiniteCompletion F v)) (finiteProjection F v a)) ∧
      (∀ k, e (k ⊗ₜ[F] 1) = i k) := by
  let K := FiniteCompletion F v
  let p : 𝔸[F] →ₐ[F] K := { finiteProjection F v with commutes' := fun _ => rfl }
  let j := (IsScalarTower.toAlgHom F K (AlgebraicClosure K)).comp p
  let e := Algebra.TensorProduct.lift i j (fun _ _ => Commute.all _ _)
  have he (k : AlgebraicClosure F) (a : 𝔸[F]) :
      e (k ⊗ₜ[F] a) = i k * algebraMap K (AlgebraicClosure K) (finiteProjection F v a) := rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul k a =>
      change τ (i k * algebraMap K (AlgebraicClosure K) (finiteProjection F v a)) =
        i (decompositionMonoidHom K i τ k) *
          algebraMap K (AlgebraicClosure K) (finiteProjection F v a)
      rw [map_mul, τ.commutes, decompositionMonoidHom_apply]
    | add z w hz hw => simp only [map_add, hz, hw]
  · intro a
    rw [he, map_one, one_mul]
  · intro k
    rw [he, map_one, map_one, mul_one]

end CompactInertia

open CompactInertia

set_option maxHeartbeats 1200000 in
/-- Compact adelic inertia tests give finiteness even for nonnormal subgroups. -/
theorem compactInertiaFiniteness : CompactInertiaFinitenessStatement.{u} := by
  classical
  intro F _ _ N W C D hW hC hD
  obtain ⟨B, hB, hfix⟩ := neighborhood_coefficients hW
  obtain ⟨r, hr⟩ := coefficient_denominator (hB.union hD)
  obtain ⟨S, hS⟩ := integral_outside (hC.insert (diagonal F r))
  let b (v : FinitePlace F) : AlgebraicClosure F →ₐ[F] AlgebraicClosure (FiniteCompletion F v) :=
    standardEmbedding
  have hfin : {H : Subgroup (Gal F) | IsOpen (H : Set (Gal F)) ∧ H.Normal ∧
      H.index ≤ N.factorial ∧ ∀ v ∉ S, (Ordinary.finitePlaceInertia v).map
        (decompositionMonoidHom (FiniteCompletion F v) (b v)) ≤ H}.Finite :=
    Ordinary.finite_unramified_subgroups F b S S.finite_toSet N.factorial
  refine (hfin.biUnion (t := fun H => Set.Ici H)
    (fun H hH => finite_overgroups H hH.1 hH.2.1)).subset ?_
  rintro U ⟨ho, hn, htest⟩
  refine Set.mem_iUnion₂.mpr ⟨U.normalCore, ⟨open_core U ho, inferInstance,
    U.index_normalCore_le_factorial_index.trans (Nat.factorial_le hn), ?_⟩, U.normalCore_le⟩
  intro v hv
  let K := FiniteCompletion F v
  have hlocal (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
      (τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (hτ : τ ∈ Ordinary.finitePlaceInertia v) :
      decompositionMonoidHom K i τ ∈ U := by
    obtain ⟨V, hV, hres⟩ := local_ring v τ hτ
    have hcoeff : ∀ k ∈ B ∪ D, i k ∈ V := by
      have hd := hS v hv (diagonal F r) (Set.mem_insert _ _)
      rw [finiteProjection_diagonal] at hd
      refine hr i V ?_
      rw [IsScalarTower.algebraMap_apply F K (AlgebraicClosure K)]
      exact hV (algebraMap F K r) hd
    have hw : decompositionMonoidHom K i τ ∈ W := by
      refine hfix _ i V (fun k hk => hcoeff k (.inl hk)) ?_
      intro k hk
      rw [map_sub, decompositionMonoidHom_apply]
      exact hres ⟨i k, hk⟩
    obtain ⟨e, he, ha, hk⟩ := evaluation v i τ
    refine htest _ hw (AlgebraicClosure K) e (τ.restrictScalars F) V he hres ?_ ?_
    · intro a hac
      rw [ha]
      exact hV _ (hS v hv a (Set.mem_insert_of_mem _ hac))
    · intro k hkd
      rw [hk]
      exact hcoeff k (.inr hkd)
  rintro _ ⟨τ, hτ, rfl⟩ g
  have hg := hlocal ((b v).comp (g⁻¹).toAlgHom) τ hτ
  change decompositionHom K ((b v).comp (g⁻¹).toAlgHom) τ ∈ U at hg
  rw [decompositionHom_comp, inv_inv] at hg
  exact hg

end Langlands.Stabilization.TwistedElliptic
