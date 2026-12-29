import Langlands.Global.AdelicCompactEnvelopingIntegral
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.Global.AdelicGroupPolish
import Langlands.Automorphic.GroupSchemeInvariantForms

/-! # Adelic smoothness of compact families of two-sided translates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField IsDedekindDomain Set
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  (ν : Measure X) [IsFiniteMeasure ν] (j : M ⟶ G)
  (l r : C(X, AdelicGroupPoints F G)) {f : AdelicGroupPoints F G → ℂ}
  {d e : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hM : SmoothOfRelativeDimension e M.X.hom)

local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "M∞" => InfiniteAdelicGroupPoints F M
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Rf" => CommAlgCat.of F (FiniteAdeleRing (𝓞 F) F)
local notation "J" => AdelicGroupPoints.map F M G j

set_option maxHeartbeats 1200000 in
include hG hM in
private theorem translate_slice (hf : IsAdelicSmoothFunction F G f)
    (b : FiniteAdelicGroupPoints F M) :
    functionInfiniteSlice F M (fun m => ∫ x, f (l x * J m * r x) ∂ν) b ∈
      InfinitePlotSmoothFunctions F M := by
  classical
  let := fun v : Langlands.Global.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F G hG
  let : IsManifold 𝓘(ℝ, smoothModel F d) ∞ G∞ := smoothIsManifold F G hG
  let : IsManifold 𝓘(ℝ, smoothModel F e) ∞ M∞ := smoothIsManifold F M hM
  let : ChartedSpace (smoothModel F d × smoothModel F d) (G∞ × G∞) :=
    prodChartedSpace (smoothModel F d) G∞ (smoothModel F d) G∞
  let : IsManifold 𝓘(ℝ, smoothModel F d × smoothModel F d) ∞ (G∞ × G∞) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I := 𝓘(ℝ, smoothModel F d)) (I' := 𝓘(ℝ, smoothModel F d)) G∞ G∞
  apply (isPlotSmooth_iff_contMDiff F M hM _).mpr
  let i : M∞ → G∞ := M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F))
  have hi : ContMDiff 𝓘(ℝ, smoothModel F e) 𝓘(ℝ, smoothModel F d) ∞ i := by
    apply (contMDiff_iff_coordinateSmooth F G 𝓘(ℝ, smoothModel F e) hG _).mpr
    exact ((contMDiff_iff_coordinateSmooth F M 𝓘(ℝ, smoothModel F e) hM id).mp
      contMDiff_id).postcomp j.hom.hom
  obtain ⟨L, hLo, hL⟩ := hf.2.2
  let : DiscreteTopology (Af ⧸ L) := QuotientGroup.discreteTopology hLo
  let z : X → Af := fun x => finite F G (l x) * M.affinePointsTarget j Rf b * finite F G (r x)
  let q : X → Af ⧸ L := fun x => QuotientGroup.mk (z x)
  have hq : Continuous q := QuotientGroup.continuous_mk.comp (show Continuous z from
    (((finite F G).continuous.comp l.continuous).mul continuous_const).mul
      ((finite F G).continuous.comp r.continuous))
  let S := ((isCompact_range hq).finite_of_discrete).toFinset
  let w (c : Af ⧸ L) : C(X, ℂ) := ⟨fun x => if q x = c then 1 else 0,
    (continuous_of_discreteTopology (f := fun y : Af ⧸ L => if y = c then (1 : ℂ) else 0)).comp hq⟩
  let p : C(X, G∞ × G∞) := ⟨fun x => (infinite F G (l x), infinite F G (r x)),
    ((infinite F G).continuous.comp l.continuous).prodMk
      ((infinite F G).continuous.comp r.continuous)⟩
  let H (c : Af ⧸ L) (t : M∞ × (G∞ × G∞)) : ℂ :=
    f (pair F G (t.2.1 * i t.1 * t.2.2) c.out)
  have hh (c : Af ⧸ L) :
      ContMDiff (𝓘(ℝ, smoothModel F e).prod 𝓘(ℝ, smoothModel F d × smoothModel F d))
        𝓘(ℝ, ℂ) ∞ (H c) := by
    rw [modelWithCornersSelf_prod]
    exact ((isPlotSmooth_iff_contMDiff F G hG (functionInfiniteSlice F G f c.out)).mp
      (hf.2.1 c.out)).comp (((contMDiff_fst.comp contMDiff_snd).mul
        (hi.comp contMDiff_fst)).mul (contMDiff_snd.comp contMDiff_snd))
  have hpt (a : M∞) (x : X) : f (l x * J (pair F M a b) * r x) =
      ∑ c ∈ S, w c x * H c (a,p x) := by
    have hx : q x ∈ S := by simp only [S, Set.Finite.mem_toFinset, Set.mem_range_self]
    simp only [w, ContinuousMap.coe_mk, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      ite_eq_left hx]
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul L (z x)
    change _ = f (pair F G (infinite F G (l x) * i a * infinite F G (r x))
      (Quotient.out (QuotientGroup.mk (z x) : Af ⧸ L)))
    rw [hu, map_pair]
    conv_lhs => rw [← pair_projections F G (l x), AdelicGroupPoints.pair_mul, pair_mul_right]
    have hh' := hL _ u.property
      (pair F G (infinite F G (l x) * i a * infinite F G (r x)) (z x))
    rw [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one] at hh'
    exact hh'.symm
  have he : functionInfiniteSlice F M (fun m => ∫ x, f (l x * J m * r x) ∂ν) b =
      fun a => ∑ c ∈ S, ∫ x, w c x * H c (a,p x) ∂ν := by
    funext a
    change (∫ x, f (l x * J (pair F M a b) * r x) ∂ν) = _
    simp_rw [hpt]
    exact integral_finsetSum _ fun c _ =>
      (BoundedContinuousFunction.mkOfCompact ⟨_, (w c).continuous.mul
        ((hh c).continuous.comp (continuous_const.prodMk p.continuous))⟩).integrable ν
  rw [he]
  apply contMDiff_finsetSum
  intro c _
  simpa only [smul_eq_mul] using
    Langlands.Analysis.CompactManifoldVectorIntegral.contMDiff_weightedIntegral ν (w c) p (hh c)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem common_level {A B : Type} [Group A] [Group B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (i : A →ₜ* B) (p : C(X, B)) (L : Subgroup B) (ho : IsOpen (L : Set B)) :
    ∃ D : Subgroup A, IsOpen (D : Set A) ∧
      ∀ u ∈ D, ∀ x, (p x)⁻¹ * i u * p x ∈ L := by
  let D := ⨅ x : X, L.comap ((MulAut.conj (p x)⁻¹).toMonoidHom.comp i.toMonoidHom)
  have hd (u : A) : u ∈ D ↔ ∀ x, (p x)⁻¹ * i u * p x ∈ L := by
    simp only [D, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    rfl
  refine ⟨D, ?_, fun u hu => (hd u).mp hu⟩
  let U : Set (A × X) := {t | (p t.2)⁻¹ * i t.1 * p t.2 ∈ L}
  have hU : IsOpen U := ho.preimage (((p.continuous.comp continuous_snd).inv.mul
    (i.continuous.comp continuous_fst)).mul (p.continuous.comp continuous_snd))
  have h1 : ({1} : Set A) ×ˢ (univ : Set X) ⊆ U := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    change (p x)⁻¹ * i a * p x ∈ L
    rw [show a = 1 from ha, map_one, mul_one, inv_mul_cancel]
    exact L.one_mem
  obtain ⟨V,W,hV,_,hv,hw,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hU h1
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  exact Filter.mem_of_superset (hV.mem_nhds (hv (Set.mem_singleton 1)))
    fun u hu => (hd u).mpr fun x => hsub (a := (u,x)) ⟨hu,hw (mem_univ _)⟩

include hG hM in
/-- A compact average of two-sided translates along an algebraic homomorphism
preserves adelic smoothness. The translation parameters need only be continuous. -/
theorem smooth_average (hf : IsAdelicSmoothFunction F G f) :
    IsAdelicSmoothFunction F M (fun m => ∫ x, f (l x * J m * r x) ∂ν) := by
  refine ⟨?_, translate_slice ν j l r hG hM hf, ?_⟩
  · have hc : Continuous (fun t : AdelicGroupPoints F M × X =>
        f (l t.2 * J t.1 * r t.2)) :=
      hf.1.comp (((l.continuous.comp continuous_snd).mul
        ((J).continuous.comp continuous_fst)).mul (r.continuous.comp continuous_snd))
    apply continuousOn_univ.mp
    exact continuousOn_integral_of_compact_support («μ» := ν) isCompact_univ
      hc.continuousOn (by simp)
  obtain ⟨L,ho,hL⟩ := hf.2.2
  let i := (finite F G).comp ((J).comp (ofFinite F M))
  let p : C(X, Af) := ⟨_, (finite F G).continuous.comp r.continuous⟩
  obtain ⟨D,hD,hd⟩ := common_level i p L ho
  refine ⟨D,hD,fun u hu m => integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)⟩
  have hi : J (ofFinite F M u) = ofFinite F G (i u) := by
    change _ = ofFinite F G (finite F G (J (ofFinite F M u)))
    rw [ofFinite_eq_pair, map_pair, map_one, finite_pair, ofFinite_eq_pair]
  have hx := hL _ (hd u hu x) (l x * J m * r x)
  change f (_ * ofFinite F G ((finite F G (r x))⁻¹ * i u * finite F G (r x))) = _ at hx
  rw [← finite_conjugation, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right] at hx
  simpa only [map_mul, hi, mul_assoc] using hx

end Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel
