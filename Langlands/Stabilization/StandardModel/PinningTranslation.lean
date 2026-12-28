import Langlands.Stabilization.StandardModel.PinningVectors

/-! # A finite order translate with the required simple roots -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.Pinning

open Endoscopy.Parameter Coefficient CentralQuotientReduction SigmaRecursion WeylCoordinates
  MatrixTangentLie TangentExp MatrixRootLine RegularSlice CommutingPair
open WeylDisplacement (point)
open RootOrientations (Lattice)
open ChartWeyl (Data)

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {s u : ComplexGL n}
  (Q : BasedTorus G) (U : Data Q)

theorem correct (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (F : Change Q.chart Q.chart s)
    (σ : Equiv.Perm U.base.support) (he : ∀ i, F.lattice (simple Q U i) = simple Q U (σ i)) :
    ∃ t ∈ Q.T, IsOfFinOrder (s*t) ∧ ∃ X : U.base.support → Mat n, ∀ i, X i ≠ 0 ∧
      X i ∈ weight hr.1.neutral Q.chart (simple Q U i) ∧ adj (s*t) (X i) = X (σ i) := by
  obtain ⟨X,hX⟩ := vectors Q F U hm hw hr hs hf σ he
  choose c hc using fun i => (hX i).2.2
  have hi : LinearIndependent ℤ (simple Q U) := U.base.linearIndepOn_root.linearIndependent
  obtain ⟨z,hz,he'⟩ := prescribe hi (fun i => (c i)⁻¹)
  have ht : point Q z ∈ Q.T := (Q.chart.coord z).property
  refine ⟨_,ht,torsion_mul Q hn hf ht ((point Q).isOfFinOrder hz),X,fun i =>
    ⟨(hX i).1,(hX i).2.1,?_⟩⟩
  have e : adj (point Q z) (X i) = torusCharacter (simple Q U i) z • X i :=
    WeylRestriction.adj_weight Q (hX i).2.1.2 z
  rw [adj_mul,e,SliceSpectrum.adj_smul,← hc,he',smul_smul]
  have h : ((c i)⁻¹).val.val * (c i).val.val = 1 := by
    exact congrArg (fun x : Roots => x.val.val) (inv_mul_cancel (c i))
  rw [h,one_smul]

variable (P : BasedTorus (cent G s)) (hl : P.T ≤ Q.T)

theorem restricted (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hz : neutral G ⊓ Subgroup.centralizer (P.T : Set _) = Q.T)
    (σ : Equiv.Perm U.base.support)
    (he : ∀ i, restriction P Q hl (simple Q U (σ i)) = restriction P Q hl (simple Q U i))
    (X : U.base.support → Mat n) (hX : ∀ i, X i ≠ 0 ∧
      X i ∈ weight hr.1.neutral Q.chart (simple Q U i) ∧ adj u (X i) = X (σ i))
    (i : U.base.support) :
    IsRoot (neutral (cent G u)) P.chart (restriction P Q hl (simple Q U i)) := by
  let _ := Fintype.ofFinite U.base.support
  let α := simple Q U
  let r := restriction P Q hl
  let S := Finset.univ.filter (fun j => r (α j) = r (α i))
  let Y := ∑ j ∈ S, X j
  have hr' : IsRoot (neutral G) Q.chart (α i) := (U.roots _).mp (Set.mem_range_self _)
  have hi : Function.Injective α := fun _ _ h => Subtype.ext (U.Φ.root.injective h)
  have hind := (MatrixRootLine.decomposition hm hw (TorusCentralizer.neutral_reductive hr)
    (neutral_idem G) Q.chart Q.le).1.comp hi
  have hy : Y ≠ 0 := fun h => (hX i).1 ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    hind S X (fun j _ => (hX j).2.1) h i (by simp [S]))
  have ht : Y ∈ weight hr.1.neutral P.chart (r (α i)) := by
    apply Submodule.sum_mem
    intro j hj
    rw [← (Finset.mem_filter.mp hj).2]
    exact restrict_weight P Q hl hr.1 (α j) (hX j).2.1
  have he' : adj u Y = Y := by
    change SliceSpectrum.conjugation u (∑ j ∈ S, X j) = ∑ j ∈ S, X j
    rw [map_sum]
    refine Finset.sum_bij (fun j _ => σ j) (fun j hj => ?_)
      (fun _ _ _ _ e => σ.injective e) (fun j hj => ?_) (fun j _ => (hX j).2.2)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he j).trans (Finset.mem_filter.mp hj).2⟩
    · obtain ⟨b,rfl⟩ := σ.surjective j
      exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he b).symm.trans (Finset.mem_filter.mp hj).2⟩,rfl⟩
  refine ⟨(restrict_root P Q hl hr hz hr').1,Y,hy,?_,ht.2⟩
  rw [← ComponentCentralizer.cent_neutral]
  exact CentralizerReductive.tangent hr.1.neutral (neutral_idem G) ht.1 he'

theorem translate (hm : MatrixSchemeStatement) (hw : MatrixRootSchemeStatement)
    (hr : Reductive G) (hs : s ∈ G) (hf : IsOfFinOrder s)
    (hz : neutral G ⊓ Subgroup.centralizer (P.T : Set _) = Q.T)
    (hn : s ∈ Subgroup.normalizer (Q.T : Set _)) (ho : Ordered P Q hl) :
    ∃ t ∈ Q.T, IsOfFinOrder (s*t) ∧ ∀ i : U.base.support,
      IsRoot (neutral (cent G (s*t))) P.chart (restriction P Q hl (simple Q U i)) := by
  obtain ⟨F⟩ := change_exists Q.chart Q.chart (Subgroup.mem_normalizer_iff.mp hn)
  have hc : P.T ≤ Subgroup.centralizer {s} := fun _ h => (neutral_le_self _ (P.le h)).2
  obtain ⟨ρ,hρ,_,hp⟩ := U.based hs hn F (fixed_positive P Q hl hs hc ho F)
  let σ : Equiv.Perm U.base.support := ρ.subtypePerm hp
  have he (i) : F.lattice (simple Q U i) = simple Q U (σ i) := hρ i
  obtain ⟨t,ht,hf',X,hX⟩ := correct Q U hm hw hr hs hf hn F σ he
  refine ⟨t,ht,hf',restricted Q U P hl hm hw hr hz σ (fun i => ?_) X hX⟩
  rw [← he,restrict_fixed P Q hl hc F]

end Langlands.Stabilization.StandardModel.Pinning
