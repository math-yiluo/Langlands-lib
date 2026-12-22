import Langlands.TraceFormula.GeometricKernel.ClassFinitenessLevi
import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.ArthurTruncationRadicalInvariance

/-!
# Proof of the class-finiteness theorem

This module proves `Langlands.TraceFormula.GeometricKernel.Adelic.ClassFinitenessStatement`
as the theorem `classFiniteness`, from the three hypotheses of the statement (the Jordan
decomposition statement, class stability and Siegel support), using the Levi-level finiteness
of `Langlands.TraceFormula.GeometricKernel.ClassFinitenessLevi`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open Langlands Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces AdelicSiegelFactors

open TwistedParabolic

/-- A point of the image of `P(F)` in `G(𝔸)` lies in the rational parabolic subgroup. -/
theorem mem_parabolic_of_mem_parabolicRationalImage {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
    {S : Set (characterLattice T)} {π : AdelicGroupPoints F G}
    (hπ : π ∈ parabolicRationalImage (Standard.parabolicHom i ν S)) : π ∈ parabolic i ν S := by
  obtain ⟨⟨π', hπ'⟩, hmem, rfl⟩ := Subgroup.mem_map.mp hπ
  exact Subgroup.mem_subgroupOf.mp hmem

/-- **Finiteness of the classes meeting compact parabolic support.** -/
theorem classFiniteness : ClassFinitenessStatement := by
  intro hJor hCS hSS F _ _ G _ _ _ hG T i _ hi ν hν θ hθ b hb Ω hΩ
  classical
  obtain ⟨K, hK, -⟩ := arthurSiegelSets F G T i ν hG hi hν
  have hρ : Function.Bijective (restrictToTorus F i ν ∅) :=
    bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨C, T₁, hC, hcov⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  let r : ℝ := ∑ β ∈ simpleFinset ν hG hi, |eval T β T₁|
  obtain ⟨c, hc0, hc⟩ := hSS F G hG T i hi ν hν θ hθ b hb K hK hρ C hC Ω hΩ r
  have hfin : (simpleRelativeRoots i ν).Finite :=
    (ArthurRelative.finite_relativeRoots hG hi).subset
      (simpleRelativeRoots_subset_relativeRoots i ν)
  have : Finite (simpleRelativeRoots i ν) := hfin.to_subtype
  let : Fintype (Index b.perm) := indices hG hi b.perm
  let SR : Index b.perm → Finset (characterLattice T) := fun I' =>
    (hfin.subset (roots_subset b.perm I')).toFinset
  have hSR : ∀ I', (SR I' : Set (characterLattice T)) = roots b.perm I' := fun I' =>
    Set.Finite.coe_toFinset _
  have hlev : ∀ I' : Index b.perm, ∃ S : Set (AdelicGroupPoints F G), S.Finite ∧
      ∀ y ∈ siegelSet hi hK hρ C (SR I') T₁,
        (∀ β ∈ SR I', eval T β (height hi hK hρ y) ≤ c + (orderOf b.perm : ℝ) * c) →
      ∀ m ∈ levi i ν (roots b.perm I'), ∀ v ∈ unipotent i ν (roots b.perm I'),
      ∀ z ∈ RestrictionSplitCentre.canonicalSubgroup F G,
        z * (y⁻¹ * m * v * adelicPointsIso F θ y) ∈ Ω → m ∈ S := by
    intro I'
    obtain ⟨-, hL, hU⟩ := hb (roots b.perm I') (roots_subset b.perm I')
    rw [Adelic.image_roots] at hL hU
    exact exists_finite_leviSupport hG hi hν hK hρ C hC θ (roots_subset b.perm I') hL hU
      (SR I') (hSR I') T₁ hΩ _
  choose Sm hSm hSmP using hlev
  obtain ⟨-, hJu, hJc⟩ := hJor F G hG θ
  refine ⟨⋃ m ∈ ⋃ I', Sm I', {o : Classes θ | m ∈ o.val},
    (Set.finite_iUnion hSm).biUnion fun m _ => Set.Subsingleton.finite fun o₁ h₁ o₂ h₂ =>
      (hJu m ((hJc o₁).2.1 h₁)).unique h₁ h₂, ?_⟩
  intro I
  dsimp only
  intro x d hd n hn z hz hxΩ o hdo
  have hJΔ : roots b.perm I ⊆ simpleRelativeRoots i ν := roots_subset b.perm I
  obtain ⟨hPθ, -, -⟩ := hb (roots b.perm I) hJΔ
  rw [Adelic.image_roots] at hPθ
  -- the central and norm-one factors of `x`, and a Siegel representative
  obtain ⟨w, hw₀, x₁, hx₁, hxw⟩ : ∃ w ∈ RestrictionSplitCentre.canonicalSubgroup F G,
      ∃ x₁ ∈ normOneSubgroup F G, x = w * x₁ := by
    obtain ⟨z₀, hx₀⟩ := RestrictionSplitCentre.exists_canonicalSubgroup_mul_projection hG x
    exact ⟨z₀.val, z₀.2, _, (RestrictionSplitCentre.canonicalNormOneProjection hG x).2, hx₀⟩
  have hSJpow : SR I ∈ (simpleFinset ν hG hi).powerset :=
    Finset.mem_powerset.mpr fun β hβ => (mem_simpleFinset hG hi).mpr
      (hJΔ (by rw [← hSR I]; exact hβ))
  have hx₁mem := Set.eq_univ_iff_forall.mp (hcov (SR I) hSJpow) x₁
  obtain ⟨π, hπ, y, hy, hπy⟩ := Set.mem_mul.mp hx₁mem
  have hπP : π ∈ parabolic i ν (roots b.perm I) := by
    have h := mem_parabolic_of_mem_parabolicRationalImage hπ
    rwa [hSR I] at h
  have hπΓ : π ∈ rationalSubgroup F G := parabolic_le_rational i ν _ hπP
  have hy1 : y ∈ normOneSubgroup F G := by
    have hyx : y = π⁻¹ * x₁ := by rw [← hπy]; group
    rw [hyx]
    exact mul_mem (inv_mem (rationalSubgroup_le_normOneSubgroup F G hπΓ)) hx₁
  have hxe : x = w * (π * y) := by rw [hπy]; exact hxw
  -- the conjugated summand
  obtain ⟨d', hd'def⟩ : ∃ d', d' = π⁻¹ * d * adelicPointsIso F θ π := ⟨_, rfl⟩
  obtain ⟨n', hn'def⟩ : ∃ n', n' = π⁻¹ * n * π := ⟨_, rfl⟩
  have hd' : d' ∈ parabolic i ν (roots b.perm I) := by
    rw [hd'def]
    exact mul_mem (mul_mem (inv_mem hπP) hd)
      ((adelicPointsIso_mem_parabolic i ν _ θ hPθ π).mpr hπP)
  have hn' : n' ∈ unipotent i ν (roots b.perm I) := by
    have h := parabolic_conj_mem_unipotent i ν _ (inv_mem hπP) hn
    rwa [inv_inv, ← hn'def] at h
  have hdΓ : d ∈ rationalSubgroup F G := parabolic_le_rational i ν _ hd
  have hd'o : d' ∈ o.val := by
    rw [hd'def]
    exact ((hJc o).2.2 π hπΓ d hdΓ).mpr hdo
  have hθw : adelicPointsIso F θ w ∈ RestrictionSplitCentre.canonicalSubgroup F G :=
    (Endoscopy.Truncation.adelicPointsIso_mem_canonicalSubgroup_iff θ w).mpr hw₀
  have hz'' : z * w⁻¹ * adelicPointsIso F θ w ∈ RestrictionSplitCentre.canonicalSubgroup F G :=
    mul_mem (mul_mem hz (inv_mem hw₀)) hθw
  have hwc : ∀ g : AdelicGroupPoints F G, g * w⁻¹ = w⁻¹ * g := fun g =>
    (show Commute g w from Subgroup.mem_center_iff.mp
      (RestrictionSplitCentre.canonicalSubgroup_le_center F G hw₀) g).inv_right.eq
  have hθwc : ∀ g : AdelicGroupPoints F G,
      g * adelicPointsIso F θ w = adelicPointsIso F θ w * g :=
    Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F G hθw)
  have hkey : z * (x⁻¹ * d * adelicPointsIso F θ (n * x)) =
      (z * w⁻¹ * adelicPointsIso F θ w) * (y⁻¹ * d' * adelicPointsIso F θ (n' * y)) := by
    calc z * (x⁻¹ * d * adelicPointsIso F θ (n * x))
        = z * (y⁻¹ * π⁻¹ * (w⁻¹ * (d * adelicPointsIso F θ n * adelicPointsIso F θ w)) *
            adelicPointsIso F θ π * adelicPointsIso F θ y) := by
          rw [hxe]; simp only [map_mul]; group
      _ = z * (y⁻¹ * π⁻¹ * (w⁻¹ * (adelicPointsIso F θ w * (d * adelicPointsIso F θ n))) *
            adelicPointsIso F θ π * adelicPointsIso F θ y) := by
          rw [hθwc (d * adelicPointsIso F θ n)]
      _ = z * ((y⁻¹ * π⁻¹) * w⁻¹ * adelicPointsIso F θ w * (d * adelicPointsIso F θ n) *
            adelicPointsIso F θ π * adelicPointsIso F θ y) := by group
      _ = z * (w⁻¹ * (y⁻¹ * π⁻¹) * adelicPointsIso F θ w * (d * adelicPointsIso F θ n) *
            adelicPointsIso F θ π * adelicPointsIso F θ y) := by rw [hwc (y⁻¹ * π⁻¹)]
      _ = z * (w⁻¹ * ((y⁻¹ * π⁻¹) * adelicPointsIso F θ w) * (d * adelicPointsIso F θ n) *
            adelicPointsIso F θ π * adelicPointsIso F θ y) := by group
      _ = z * (w⁻¹ * (adelicPointsIso F θ w * (y⁻¹ * π⁻¹)) * (d * adelicPointsIso F θ n) *
            adelicPointsIso F θ π * adelicPointsIso F θ y) := by rw [hθwc (y⁻¹ * π⁻¹)]
      _ = (z * w⁻¹ * adelicPointsIso F θ w) * (y⁻¹ * d' * adelicPointsIso F θ (n' * y)) := by
          rw [hd'def, hn'def]; simp only [map_mul, map_inv]; group
  have hΩ'' : (z * w⁻¹ * adelicPointsIso F θ w) * (y⁻¹ * d' * adelicPointsIso F θ (n' * y)) ∈
      Ω := by
    rw [← hkey]; exact hxΩ
  -- the Siegel support bounds
  obtain ⟨n₀, -, m₀, -, a₀, ha₀, k₀, -, -, hheight⟩ :=
    exists_height_eq_of_mem_siegelSet hG hi hν hK hρ C hC hy
  have hlow : ∀ α ∈ SR I, eval T α T₁ < eval T α (height hi hK hρ y) := by
    intro α hα
    have h := ha₀ α hα
    rw [map_sub, ← hheight] at h
    linarith
  have hyE : y ∈ siegelSet hi hK hρ C ∅ 0 := by
    have h := hy
    rw [mem_siegelSet_iff] at h ⊢
    obtain ⟨n₁, hn₁, m₁, hm₁, a₁, -, k₁, hk₁, he⟩ := h
    exact ⟨n₁, hn₁, m₁, hm₁, a₁, fun β hβ => absurd hβ (Finset.notMem_empty β), k₁, hk₁, he⟩
  have hr : ∀ α ∈ roots b.perm I, -r ≤ eval T α (height hi hK hρ y) := by
    intro α hα
    have hαS : α ∈ SR I := by
      rw [← Finset.mem_coe, hSR I]; exact hα
    have h1 := hlow α hαS
    have h2 : |eval T α T₁| ≤ r := Finset.single_le_sum (f := fun β => |eval T β T₁|)
      (fun β _ => abs_nonneg _) ((mem_simpleFinset hG hi).mpr (hJΔ hα))
    have h3 := neg_abs_le (eval T α T₁)
    linarith
  obtain ⟨hcyc, hpar⟩ := hc I y hyE hy1 hr d' hd' n' hn' _ hz'' hΩ''
  -- the Levi index: orbits in `I` meeting a simple root of bounded height
  let I' : Index b.perm := {o' | o' ∈ I ∧ ∃ a : simpleRelativeRoots i ν, orbit b.perm a = o' ∧
    eval T a.val (height hi hK hρ y) ≤ c}
  have hR'J : roots b.perm I' ⊆ roots b.perm I := fun α hα => by
    obtain ⟨hαΔ, hαI', -⟩ := hα
    exact ⟨hαΔ, hαI'⟩
  have hR'Δ : roots b.perm I' ⊆ simpleRelativeRoots i ν := roots_subset b.perm I'
  have hdR : d' ∈ parabolic i ν (roots b.perm I') := hpar _ hR'J fun α hα => by
    obtain ⟨⟨hαΔ, hαI⟩, hαR⟩ := hα
    exact not_le.mp fun h => hαR ⟨hαΔ, hαI, ⟨α, hαΔ⟩, rfl, h⟩
  obtain ⟨-, -, hUR⟩ := hb (roots b.perm I') hR'Δ
  rw [Adelic.image_roots] at hUR
  have : Mono (Standard.parabolicHom i ν (roots b.perm I')).hom.hom :=
    (Standard.isRepresentedBy_parabolicHom i ν _).1
  have := (Standard.parabolicStructure i ν hG hi hν _ hR'Δ).2.2.2
  obtain ⟨e, he⟩ := exists_leviLatticeEquiv i ν (roots b.perm I')
  obtain ⟨⟨m, r'⟩, hmr⟩ := e.surjective ⟨d', hdR⟩
  have hd'eq : d' = m.val * r'.val.val := by rw [← he m r', hmr]
  obtain ⟨a, ha, hlat⟩ := exists_unipotentAut i ν (roots b.perm I') θ hUR ⟨1, one_mem _⟩
  obtain ⟨r₀, hr₀⟩ := a.surjective r'.val
  have hr₀lat : r₀ ∈ lattice i ν (roots b.perm I') := (hlat r₀).mpr (by rw [hr₀]; exact r'.2)
  have hθr₀ : adelicPointsIso F θ r₀.val = r'.val.val := by
    rw [← hr₀, ha r₀]; simp
  -- class stability: the class of `d'` is that of its Levi component
  have hmo : m.val ∈ o.val := by
    have h := hCS hJor F G hG T i hi ν hν θ hθ b hb I' o m.val
      (levi_le_parabolic i ν _ m.2) ⟨r₀, hr₀lat⟩
    have h' : m.val * adelicPointsIso F θ r₀.val ∈ o.val := by
      rw [hθr₀, ← hd'eq]; exact hd'o
    exact h.mp h'
  -- the Levi finiteness for `I'`
  have hsub : SR I' ⊆ SR I := fun β hβ => by
    have hβ' : β ∈ roots b.perm I' := by rw [← hSR I']; exact hβ
    have h : β ∈ (SR I : Set (characterLattice T)) := by rw [hSR I]; exact hR'J hβ'
    exact h
  have hyR : y ∈ siegelSet hi hK hρ C (SR I') T₁ := siegelSet_mono hi hK hρ C hsub T₁ hy
  have hstep : ∀ (k : ℕ) (a : simpleRelativeRoots i ν),
      eval T ((b.perm ^ k) a).val (height hi hK hρ y) ≤
        eval T a.val (height hi hK hρ y) + k * c := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have h1 := (abs_le.mp (hcyc ((b.perm ^ k) a))).1
      have h2 := ih a
      rw [pow_succ', Equiv.Perm.mul_apply, Nat.cast_succ]
      linarith
  have hyL : ∀ β ∈ SR I', eval T β (height hi hK hρ y) ≤ c + (orderOf b.perm : ℝ) * c := by
    intro β hβ
    have hβ' : β ∈ roots b.perm I' := by rw [← hSR I']; exact hβ
    obtain ⟨hβΔ, -, a, hao, hac⟩ := hβ'
    obtain ⟨k, hk, hke⟩ :=
      (Quotient.exact hao : b.perm.SameCycle a ⟨β, hβΔ⟩).exists_pow_eq'
    have h := hstep k a
    rw [hke] at h
    have hkc : (k : ℝ) * c ≤ (orderOf b.perm : ℝ) * c :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hc0.le
    linarith
  have hNle : ∀ {u : AdelicGroupPoints F G}, u ∈ unipotent i ν (roots b.perm I) →
      u ∈ unipotent i ν (roots b.perm I') := fun hu =>
    SubgroupFunctor.le_def.mp
      (ArthurTruncation.Idempotence.unipotentRange_le hG hi hν hR'J hJΔ) _ hu
  have hvU : adelicPointsIso F θ (r₀.val * n') ∈ unipotent i ν (roots b.perm I') :=
    (adelicPointsIso_mem_unipotent i ν _ θ hUR _).mpr (mul_mem r₀.2 (hNle hn'))
  have hΩm : (z * w⁻¹ * adelicPointsIso F θ w) * (y⁻¹ * m.val *
      adelicPointsIso F θ (r₀.val * n') * adelicPointsIso F θ y) ∈ Ω := by
    have he2 : y⁻¹ * m.val * adelicPointsIso F θ (r₀.val * n') * adelicPointsIso F θ y =
        y⁻¹ * d' * adelicPointsIso F θ (n' * y) := by
      rw [hd'eq, ← hθr₀, map_mul (adelicPointsIso F θ), map_mul (adelicPointsIso F θ)]
      group
    rw [he2]; exact hΩ''
  have hmS := hSmP I' y hyR hyL m.val m.2 _ hvU _ hz'' hΩm
  exact Set.mem_biUnion (Set.mem_iUnion.mpr ⟨I', hmS⟩) hmo

end Langlands.TraceFormula.GeometricKernel.Adelic
