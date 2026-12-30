import Langlands.Stabilization.TwistedElliptic.CompactLeviBound
import Langlands.TraceFormula.GeometricKernel.JordanProof
import Langlands.TraceFormula.GeometricKernel.LeviSemisimple
import Langlands.TraceFormula.GeometricKernel.SiegelSupportProof
import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.Global.ArthurSiegelSetsProof
import Langlands.Global.ArthurCuspidalRepresentativeBounds

/-! Rational semisimple twisted classes for an automorphism fixing a minimal pair. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise Classical

namespace Langlands.Stabilization.TwistedElliptic.CompactClasses

open GroupScheme Global Global.AdelicGroupPoints TraceFormula.TwistedParabolic
  TraceFormula.GeometricKernel GroupScheme.RealTorusSpace Global.ArthurTruncation
  Global.ArthurParabolicSpaces Global.AdelicSiegelFactors Endoscopy.SimultaneousTransfer

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Gₐ" => AdelicGroupPoints F G

omit [IsAffineHom G.X.hom] in
/-- Pass to conjugating points of norm one, at the cost of enlarging the compact set. -/
theorem reduce_centre (hG : IsConnectedReductive G) (θ : G ≅ G)
    {Ω : Set Gₐ} (hΩ : IsCompact Ω) :
    ∃ B : Set Gₐ, IsCompact B ∧ ∀ p : rationalPoints G, ∀ z ∈ positiveCentre G,
      ∀ x : Gₐ, z * (x⁻¹ * principal F G p * adelicPointsIso F θ x) ∈ Ω →
      ∃ y ∈ normOneSubgroup F G, y⁻¹ * principal F G p * adelicPointsIso F θ y ∈ B := by
  obtain ⟨B, hB, hrem⟩ := compact_remove hG hΩ
  obtain ⟨E, hE⟩ := exists_centre_equiv hG
  refine ⟨B, hB, ?_⟩
  intro p z hz x hx
  let w := E.symm (characterLogHom F G x)
  let y := w.val⁻¹ * x
  have hy : y ∈ normOneSubgroup F G := by
    rw [← characterLogHom_ker]
    change characterLogHom F G (w.val⁻¹ * x) = 1
    rw [map_mul, map_inv, ← hE w, show E w = characterLogHom F G x from E.apply_symm_apply _,
      inv_mul_cancel]
  have hθy : adelicPointsIso F θ y ∈ normOneSubgroup F G := by
    rw [adelicPointsIso_apply, ← characterLog_eq_zero_iff, characterLog_map,
      (characterLog_eq_zero_iff F G y).mpr hy, map_zero]
  have hp : principal F G p ∈ normOneSubgroup F G :=
    rationalSubgroup_le_normOneSubgroup F G (mem_rationalSubgroup_iff_principal.mpr ⟨p, rfl⟩)
  have hw : adelicPointsIso F θ w.val ∈ positiveCentre G := centre_map θ w.property
  refine ⟨y, hy, hrem _ (mul_mem (mul_mem (inv_mem hy) hp) hθy) (z * w.val⁻¹ * adelicPointsIso F θ w.val)
    (mul_mem (mul_mem hz (inv_mem w.property)) hw) ?_⟩
  have he : x = w.val * y := (mul_inv_cancel_left _ _).symm
  rw [he, map_mul, mul_inv_rev, centre_commutes (inv_mem w.property) y⁻¹] at hx
  convert hx using 1
  calc
    _ = z * (w.val⁻¹ * (adelicPointsIso F θ w.val * (y⁻¹ * principal F G p)) *
        adelicPointsIso F θ y) := by group
    _ = _ := by rw [← centre_commutes hw (y⁻¹ * principal F G p)]; group

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  [Mono i.hom.hom.left] {ν : cocharacterLattice T} {θ : G ≅ G}

local notation "Δ" => simpleRelativeRoots i ν

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- Retain every orbit meeting the low part of the chamber. Along an orbit,
the displacement estimate propagates an upper bound in at most `orderOf` steps. -/
theorem bounded_orbits (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (b : BasedAction i ν θ) (H : V T) {c : ℝ} (hc : 0 < c)
    (hcyc : ∀ a : Δ, |eval T a.val H - eval T (b.perm a).val H| ≤ c) :
    ∃ I : Index b.perm, (∀ α ∈ Δ \ roots b.perm I, c < eval T α H) ∧
      ∀ β ∈ roots b.perm I, eval T β H ≤ c + (orderOf b.perm : ℝ) * c := by
  have : Finite Δ := ((ArthurRelative.finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  let I : Index b.perm := {o | ∃ a : Δ, orbit b.perm a = o ∧ eval T a.val H ≤ c}
  refine ⟨I, ?_, ?_⟩
  · rintro α ⟨hα, hnot⟩
    exact not_le.mp fun h => hnot ⟨hα, ⟨α, hα⟩, rfl, h⟩
  have hstep : ∀ (k : ℕ) (a : Δ), eval T ((b.perm ^ k) a).val H ≤ eval T a.val H + k * c := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      have h1 := (abs_le.mp (hcyc ((b.perm ^ k) a))).1
      have h2 := ih a
      rw [pow_succ', Equiv.Perm.mul_apply, Nat.cast_succ]
      linarith
  rintro β ⟨hβ, a, hao, hac⟩
  obtain ⟨k, hk, hke⟩ := (Quotient.exact hao : b.perm.SameCycle a ⟨β, hβ⟩).exists_pow_eq'
  have h := hstep k a
  rw [hke] at h
  have hkc : (k : ℝ) * c ≤ (orderOf b.perm : ℝ) * c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hc.le
  exact h.trans (add_le_add hac hkc)

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
/-- The rational Levi factor and the radical factor, via the cocharacter limit. -/
theorem rational_factors (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (b : BasedAction i ν θ) (I : Index b.perm)
    {d : rationalPoints G} (hd : d ∈ standardParabolicPoints i ν (roots b.perm I)) :
    ∃ m ∈ standardLeviPoints i ν (roots b.perm I),
      ∃ n ∈ standardUnipotentPoints i ν (roots b.perm I), d = m * n := by
  obtain ⟨χ, hP, hM, hN, -⟩ := b.exists_dynamic_of_index hG hi hν I
  have hd' : d ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hP]
    exact hd
  set m : rationalPoints G := Dynamic.limit χ ⟨d, hd'⟩ with hm_def
  have hmZ : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) :=
    Dynamic.limit_mem_centralizer χ ⟨d, hd'⟩
  refine ⟨m, ?_, m⁻¹ * d, ?_, (mul_inv_cancel_left _ _).symm⟩
  · show m ∈ (standardLevi i ν (roots b.perm I)).carrier (Over.mk (𝟙 _))
    rw [hM]
    exact hmZ
  · show m⁻¹ * d ∈ (standardUnipotent i ν (roots b.perm I)).carrier (Over.mk (𝟙 _))
    rw [hN, Dynamic.mem_unipotent]
    have h := (Dynamic.hasLimit_of_mem_centralizer χ hmZ).inv χ |>.mul χ
      (Dynamic.hasLimit_limit χ ⟨d, hd'⟩)
    rwa [← hm_def, inv_mul_cancel] at h

set_option maxHeartbeats 800000 in
/-- Finite representatives for the semisimple points on the norm-one Siegel set. -/
theorem finite_siegel (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hθ : FixesPair i ν θ)
    {K : Subgroup Gₐ} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (C : CompactFactors F G (Standard.unipotentScheme i ν ∅) (Standard.leviScheme i ν ∅))
    (hC : C.compactSubgroup = K) (T₁ : V T) {Ω : Set Gₐ} (hΩ : IsCompact Ω) :
    ∃ S : Set (rationalPoints G), S.Finite ∧ ∀ d : rationalPoints G, TwistedSemisimple θ d →
      ∀ y ∈ siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁, y ∈ normOneSubgroup F G →
      y⁻¹ * principal F G d * adelicPointsIso F θ y ∈ Ω →
      ∃ s ∈ S, ∃ r : rationalPoints G, d = r⁻¹ * s * rationalPoints.mapEquiv θ r := by
  obtain ⟨⟨b⟩, hb⟩ := based F G hG T i hi ν hν θ hθ
  obtain ⟨E, hE⟩ := exists_centre_equiv hG
  let r : ℝ := ∑ β ∈ simpleFinset ν hG hi, |eval T β T₁|
  obtain ⟨c, hc0, hc⟩ := TraceFormula.GeometricKernel.Adelic.siegelSupport_rational
    hG hi hν hθ b E hE hK hρ C hC hΩ r
  let : Fintype (Index b.perm) := indices hG hi b.perm
  let D := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
  have hlev (I : Index b.perm) : ∃ S : Set (rationalPoints G), S.Finite ∧
      ∀ y ∈ siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁,
      (∀ β ∈ roots b.perm I, eval T β (height hi hK hρ y) ≤ c + (orderOf b.perm : ℝ) * c) →
      ∀ m ∈ standardLeviPoints i ν (roots b.perm I),
      ∀ n ∈ standardUnipotentPoints i ν (roots b.perm I),
        y⁻¹ * principal F G (m * n) * adelicPointsIso F θ y ∈ Ω → m ∈ S := by
    obtain ⟨hP, hL, -⟩ := hb b (roots b.perm I) (roots_subset b.perm I)
    rw [ProjectionProof.image_roots] at hP hL
    exact finite_siegel_levi D ⟨roots b.perm I, roots_subset b.perm I⟩ hK hρ C hC θ hP hL T₁ hΩ _
  choose Sm hSm hSmP using hlev
  have huniq := existsUnique_semisimplePart F G hG θ
  choose s hs using fun m => (huniq m).exists
  refine ⟨_, (Set.finite_iUnion hSm).image s, ?_⟩
  intro d hd y hy hy1 hyΩ
  obtain ⟨_, -, _, -, _, ha, _, -, -, hheight⟩ :=
    exists_height_eq_of_mem_siegelSet hG hi hν hK hρ C hC hy
  have hr : ∀ α ∈ Δ, -r ≤ eval T α (height hi hK hρ y) := by
    intro α hα
    have hαS := (mem_simpleFinset hG hi).mpr hα
    have h1 := ha α hαS
    rw [map_sub, ← hheight] at h1
    have h2 : |eval T α T₁| ≤ r := Finset.single_le_sum (f := fun β => |eval T β T₁|)
      (fun β _ => abs_nonneg _) hαS
    have h3 := neg_abs_le (eval T α T₁)
    linarith
  have hyE : y ∈ siegelSet hi hK hρ C ∅ 0 := by
    rw [mem_siegelSet_iff] at hy ⊢
    obtain ⟨n, hn, m, hm, a, -, k, hk, he⟩ := hy
    exact ⟨n, hn, m, hm, a, fun β hβ => absurd hβ (Finset.notMem_empty β), k, hk, he⟩
  have hdP : d ∈ standardParabolicPoints i ν Δ := by
    change d ∈ (standardParabolic i ν Δ).carrier (Over.mk (𝟙 _))
    rw [(standardParabolicEndpoints F G hG T i hi ν hν).2.2.1]
    exact Subgroup.mem_top _
  obtain ⟨hcyc, hpar⟩ := hc Δ subset_rfl y hyE hy1 hr d hdP 1
    ⟨1, by simp⟩ ⟨1, by simp⟩ 1 (one_mem _) (by simp only [one_mul]; exact hyΩ)
  obtain ⟨I, hhigh, hlow⟩ := bounded_orbits hG hi b _ hc0 hcyc
  obtain ⟨m, hm, n, hn, hmn⟩ := rational_factors hG hi hν b I
    (hpar _ (roots_subset b.perm I) hhigh)
  rw [hmn] at hd hyΩ ⊢
  have hmS := hSmP I y hy hlow m hm n hn hyΩ
  obtain ⟨q, -, hq⟩ := leviSemisimpleConjugacy_of_unique hG hi hν b I huniq
    m hm n hn (s m) (m * n) (hs m) (IsSemisimplePart.self hd)
  exact ⟨s m, ⟨m, Set.mem_iUnion.mpr ⟨I, hmS⟩, rfl⟩, q, hq⟩

set_option maxHeartbeats 800000 in
/-- The Siegel covering and the rational translation back to the original point. -/
theorem finite_based (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hθ : FixesPair i ν θ)
    {Ω : Set Gₐ} (hΩ : IsCompact Ω) :
    ∃ S : Set (rationalPoints G), S.Finite ∧ ∀ p : rationalPoints G, TwistedSemisimple θ p →
      ∀ z ∈ positiveCentre G, ∀ x : Gₐ, z * (x⁻¹ * principal F G p * adelicPointsIso F θ x) ∈ Ω →
      ∃ s ∈ S, ∃ r : rationalPoints G, p = r⁻¹ * s * rationalPoints.mapEquiv θ r := by
  obtain ⟨K, hK, -⟩ := arthurSiegelSets F G T i ν hG hi hν
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨C, T₁, hC, hcov⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  obtain ⟨B, hB, hred⟩ := reduce_centre hG θ hΩ
  obtain ⟨S, hS, hmain⟩ := finite_siegel hG hi hν hθ hK hρ C hC T₁ hB
  refine ⟨S, hS, ?_⟩
  intro p hp z hz x hx
  obtain ⟨x₁, hx₁, hB₁⟩ := hred p z hz x hx
  have hmem := Set.eq_univ_iff_forall.mp
    (hcov (simpleFinset ν hG hi) (Finset.mem_powerset.mpr (Finset.Subset.refl _))) x₁
  obtain ⟨a, ha, y, hy, hay⟩ := Set.mem_mul.mp hmem
  have haΓ : a ∈ rationalSubgroup F G := by
    obtain ⟨a', -, rfl⟩ := Subgroup.mem_map.mp ha
    exact a'.property
  have hy1 : y ∈ normOneSubgroup F G := by
    have h : y = a⁻¹ * x₁ := by rw [← hay, inv_mul_cancel_left]
    rw [h]
    exact mul_mem (inv_mem (rationalSubgroup_le_normOneSubgroup F G haΓ)) hx₁
  obtain ⟨g, rfl⟩ := mem_rationalSubgroup_iff_principal.mp haΓ
  have hyB : y⁻¹ * principal F G (g⁻¹ * p * rationalPoints.mapEquiv θ g) * adelicPointsIso F θ y ∈ B := by
    rw [← hay] at hB₁
    simpa only [map_mul, map_inv, mul_inv_rev, adelicPointsIso_principal, mul_assoc] using hB₁
  obtain ⟨s, hs, q, hq⟩ := hmain _ (TwistedSemisimple.conj hp g) y hy hy1 hyB
  refine ⟨s, hs, q * g⁻¹, ?_⟩
  rw [map_mul, map_inv, mul_inv_rev, inv_inv]
  calc
    p = g * (g⁻¹ * p * rationalPoints.mapEquiv θ g) * (rationalPoints.mapEquiv θ g)⁻¹ := by group
    _ = _ := by rw [hq]; group

end Langlands.Stabilization.TwistedElliptic.CompactClasses
