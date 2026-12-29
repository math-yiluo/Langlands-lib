import Langlands.TraceFormula.Ordinary.InducingProfiles
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Analysis.FiniteDimensionalInterpolation

/-! # Compact profiles under conjugation and restriction to a Levi -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry NumberField Langlands.Analysis
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open scoped Classical CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

open private projection_compact from Langlands.TraceFormula.Ordinary.FiniteProfiles

namespace TestCompacts

/-- Interpolate in the last factor of the left translation variable. This
controls conjugation even if the original bound is not translation invariant. -/
private theorem conjugate_coeff {K H U : Type} [Group K] [Group H] (l : K →* H)
    (i : U → K) (E : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ E] (f : H → ℂ)
    (hf : ∀ y, (fun k => f ((l k)⁻¹ * y)) ∈ E) :
    ∃ B : Submodule ℂ (U → ℂ), FiniteDimensional ℂ B ∧
      ∀ a : K, ∀ y, (fun k => f ((l (a⁻¹ * i k * a))⁻¹ * y)) ∈ B := by
  obtain ⟨m, p, c, _, hc⟩ := exists_interpolation E
  let T : (Fin m → E) →ₗ[ℂ] (U → ℂ) :=
    { toFun := fun r k => ∑ j, (r j).val (i k * p j)
      map_add' := by intros; ext; simp [Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum] }
  refine ⟨T.range, inferInstance, fun a y => ?_⟩
  let q : E := ⟨_, hf (l a * y)⟩
  refine ⟨fun j => c j a • q, funext fun k => ?_⟩
  change ∑ j, c j a * f ((l (i k * p j))⁻¹ * (l a * y)) = _
  have h := hc _ (hf ((l (i k))⁻¹ * (l a * y))) a
  simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc] at h ⊢
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans h.symm

/-- An open subgroup in the source that lands in a fixed level after
conjugation by any member of the ambient compact. -/
private theorem common_level {U H : Type} [Group U] [Group H] [TopologicalSpace U]
    [TopologicalSpace H] [IsTopologicalGroup U] [IsTopologicalGroup H] (j : U →ₜ* H)
    (K : Set H) (hK : IsCompact K) (V : OpenSubgroup H) :
    ∃ W : OpenSubgroup U, ∀ k ∈ W, ∀ a ∈ K, a⁻¹ * j k * a ∈ V := by
  let W : Subgroup U :=
    { carrier := {k | ∀ a ∈ K, a⁻¹ * j k * a ∈ V}
      one_mem' := by intro a _; simp
      mul_mem' := by
        intro k k' hk hk' a ha
        simpa [mul_assoc] using V.mul_mem (hk a ha) (hk' a ha)
      inv_mem' := by
        intro k hk a ha
        simpa [mul_assoc] using V.inv_mem (hk a ha) }
  refine ⟨⟨W, ?_⟩, fun _ hk => hk⟩
  let act : H × U → H := fun p => p.1⁻¹ * j p.2 * p.1
  have ha : Continuous act := (continuous_fst.inv.mul (j.continuous.comp continuous_snd)).mul
    continuous_fst
  have hs : K ×ˢ ({1} : Set U) ⊆ act ⁻¹' (V : Set H) := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    change y = 1 at hy
    subst y
    change x⁻¹ * j 1 * x ∈ V
    simp
  obtain ⟨A, B, _, hB, hA, h1, hAB⟩ := generalized_tube_lemma hK isCompact_singleton
    (V.isOpen.preimage ha) hs
  apply W.isOpen_of_mem_nhds (g := 1)
  exact Filter.mem_of_superset (hB.mem_nhds (h1 (Set.mem_singleton _))) fun k hk x hx =>
    hAB (a := (x, k)) ⟨hA hx, hk⟩

variable {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    (C : TestCompacts F G)

/-- The two compact factors, viewed on the norm-one group. -/
def compactPoints : Set ↥(normOneSubgroup F G) :=
  {x | infinite F G x.val ∈ C.K ∧ finite F G x.val ∈ C.Kf}

variable (D : TestCompacts F M) (j : M ⟶ G)

/-- Compatibility of the archimedean compacts with the given inclusion. -/
def CompatibleAtInfinity : Prop := ∀ k ∈ D.K,
  M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) k ∈ C.K

private def finiteMap : FiniteAdelicGroupPoints F M →ₜ* FiniteAdelicGroupPoints F G :=
  (finite F G).comp ((map F M G j).comp (ofFinite F M))

private theorem conjugate_finite (x : AdelicGroupPoints F G) (k : FiniteAdelicGroupPoints F M) :
    x⁻¹ * map F M G j (ofFinite F M k) * x =
      ofFinite F G ((finite F G x)⁻¹ * finiteMap j k * finite F G x) := by
  apply (split F G).injective
  rw [split_apply, split_apply]
  simp only [map_mul, map_inv, infinite_map', infinite_ofFinite, map_one,
    inv_one, mul_one, inv_mul_cancel, finite_ofFinite, finiteMap, ContinuousMonoidHom.coe_comp,
    Function.comp_apply]

private theorem conjugate_infinite (x : AdelicGroupPoints F G)
    (k : InfiniteAdelicGroupPoints F M) :
    x⁻¹ * map F M G j (ofInfinite F M k) * x =
      ofInfinite F G ((infinite F G x)⁻¹ *
        M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) k * infinite F G x) := by
  apply (split F G).injective
  rw [split_apply, split_apply]
  simp only [map_mul, map_inv, infinite_map', infinite_ofInfinite, finite_map,
    finite_ofInfinite, map_one, inv_one, mul_one, inv_mul_cancel]

variable [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  (R : DiscreteComponent F M)

/-- A single test bound on the inducing group for all evaluation points
in the ambient compact and all translated arguments of the test. -/
theorem exists_profileBound (h : C.CompatibleAtInfinity R.A.D j) (g : C.normOne) :
    ∃ b, InducingSections.ProfileBound R (mapNormOne F M G j).toMonoidHom C.compactPoints g.val b := by
  obtain ⟨f,hf⟩ := g.property
  obtain ⟨b,hb⟩ := f.property.2.2.2
  let l := (ofInfinite F G).toMonoidHom.comp C.K.subtype
  let i : R.A.D.K → C.K := fun k =>
    ⟨M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) k.val, h k.val k.property⟩
  obtain ⟨B,hB,hc⟩ := @conjugate_coeff _ _ _ _ _ l i b.coeff b.finite f.val hb.1
  obtain ⟨V,hV⟩ := common_level (finiteMap j) _ C.compact_finite b.level
  refine ⟨⟨B,hB,R.A.D.Kf ⊓ V,inf_le_left⟩, ?_⟩
  have hm (z : normOneSubgroup F M) :
      ((mapNormOne F M G j).toMonoidHom z).val = map F M G j z.val := rfl
  rw [← hf]
  intro x hx
  constructor
  · intro k hk y
    have he := projection_compact R.data.induction.hG (ofFinite F M)
      R.A.D.Kf.toSubgroup R.A.D.compact_finite hk.1
    simp only [restrict_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      hm, he, conjugate_finite, ← map_inv]
    exact hb.2.2.1 _ (b.level.inv_mem (hV k hk.2 _ hx.2)) y.val
  · intro y
    have he (k : R.A.D.K) := projection_compact R.data.induction.hG (ofInfinite F M)
      R.A.D.K R.A.D.compact k.property
    simp only [restrict_apply, Subgroup.coe_mul, Subgroup.coe_inv,
      hm, he, conjugate_infinite]
    exact hc ⟨_,hx.1⟩ y.val

end TestCompacts
end Langlands.TraceFormula.Ordinary
