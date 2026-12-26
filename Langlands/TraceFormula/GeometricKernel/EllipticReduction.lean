import Langlands.TraceFormula.GeometricKernel.Elliptic
import Langlands.TraceFormula.GeometricKernel.ClassFinitenessProof
import Langlands.TraceFormula.GeometricKernel.SiegelSupportProof
import Langlands.TraceFormula.GeometricKernel.OrbitPairingProof
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.TraceFormula.TwistedClassRepresentatives

/-! # Compact reduction of the elliptic rational sum -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  ArthurParabolicSpaces AdelicSiegelFactors TwistedParabolic.OrbitCones

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G

namespace GeometricKernel.Adelic

/-- A common compact set of norm-one representatives and a finite set of
rational indices for all active pairs over a support bound. -/
structure EllipticReduction (θ : G ≅ G) (s Ω : Set A) where
  region : Set A
  compact : IsCompact region
  indices : Finset Γ
  reduce : ∀ x ∈ H, ∀ d ∈ Γ, d ∈ s → ∀ z ∈ Z,
    z * (x⁻¹ * d * adelicPointsIso F θ x) ∈ Ω →
    ∃ p : Γ, p.val⁻¹ * x ∈ region ∧ ∃ e ∈ indices, e.val ∈ s ∧
      p.val⁻¹ * d * adelicPointsIso F θ p.val = e.val

/-- Rational twisted classes of a selection which meet a support bound
after a norm-one conjugation and a split central translation. -/
structure OrbitRepresentatives (θ : G ≅ G) (s Ω : Set A) where
  size : ℕ
  rep : Fin size → Γ
  selected : ∀ j, (rep j).val ∈ s
  active : ∀ j, ∃ x ∈ H, ∃ z ∈ Z, z * (x⁻¹ * (rep j).val * adelicPointsIso F θ x) ∈ Ω
  unique : ∀ j k, IsTwistedConjugate Γ (adelicPointsIso F θ) (rep j).val (rep k).val → j = k
  cover : ∀ d ∈ Γ, d ∈ s → ∀ x ∈ H, ∀ z ∈ Z, z * (x⁻¹ * d * adelicPointsIso F θ x) ∈ Ω →
    ∃ j, IsTwistedConjugate Γ (adelicPointsIso F θ) (rep j).val d

omit [IsAffineHom G.X.hom] in
theorem EllipticReduction.representatives {θ : G ≅ G} {s Ω : Set A}
    (E : EllipticReduction θ s Ω) : Nonempty (OrbitRepresentatives θ s Ω) := by
  let S : Set Γ := {e | e ∈ E.indices ∧ e.val ∈ s ∧
    ∃ x ∈ H, ∃ z ∈ Z, z * (x⁻¹ * e.val * adelicPointsIso F θ x) ∈ Ω}
  obtain ⟨m,r,hr,hu,hc⟩ := exists_twistedClass_representatives Γ (adelicPointsIso F θ)
    S id (E.indices : Set Γ) E.indices.finite_toSet (fun _ h => h.1) (by
      intro q _ q' _ h
      change q = q' at h
      exact ⟨1,one_mem _,by simp [h]⟩)
  refine ⟨⟨m,r,fun j => (hr j).2.1,fun j => (hr j).2.2,hu,?_⟩⟩
  intro d hd hds x hx z hz hΩ
  obtain ⟨p,_,e,he,hes,hpe⟩ := E.reduce x hx d hd hds z hz hΩ
  have heS : e ∈ S := by
    refine ⟨he,hes,p.val⁻¹ * x,mul_mem (inv_mem (rationalSubgroup_le_normOneSubgroup F G
      p.property)) hx,z,hz,?_⟩
    rw [← hpe,map_mul,map_inv]
    convert hΩ using 2
    group
  obtain ⟨j,g,hg,hge⟩ := hc e heS
  refine ⟨j,g * p.val⁻¹,mul_mem hg (inv_mem p.property),?_⟩
  calc
    _ = p.val * (g⁻¹ * (r j).val * adelicPointsIso F θ g) * (adelicPointsIso F θ p.val)⁻¹ := by
      rw [map_mul,map_inv]
      group
    _ = d := by rw [hge, ← hpe]; group

end GeometricKernel.Adelic

namespace Ordinary.Truncation.Data

variable (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports)
  {s : Set (AdelicGroupPoints F G)}
  (he : D.IsEllipticSelection b s)

attribute [local instance] Data.mono

local notation "Δ" => simpleRelativeRoots D.i D.ν
local notation "Π" => simpleFinset D.ν D.reductive D.maximal
local notation "ht₀" => height D.maximal D.iwasawa D.restriction

include he in
omit [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] in
private theorem elliptic_height_bound {d : A} (hd : d ∈ s) (X : V D.torus)
    {c : ℝ} (hc : 0 < c)
    (hcyc : ∀ a : Δ, |eval D.torus a.val X - eval D.torus (b.perm a).val X| ≤ c)
    (hpar : ∀ R ⊆ Δ, (∀ α ∈ (Δ) \ R, c < eval D.torus α X) → d ∈ parabolic D.i D.ν R) :
    ∀ β ∈ Π, eval D.torus β X ≤ c + (orderOf b.perm : ℝ) * c := by
  let I : Index b.perm := {o | ∃ a : Δ, orbit b.perm a = o ∧ eval D.torus a.val X ≤ c}
  have hmem : d ∈ parabolic D.i D.ν (roots b.perm I) := by
    apply hpar _ (roots_subset b.perm I)
    rintro α ⟨hα,hαI⟩
    exact not_le.mp fun h => hαI ⟨hα, ⟨α,hα⟩, rfl, h⟩
  have hI : I = Set.univ := by_contra fun h => Set.disjoint_left.mp (he I h) hd hmem
  have : Finite (Δ) := ((ArthurRelative.finite_relativeRoots D.reductive D.maximal).subset
    (simpleRelativeRoots_subset_relativeRoots D.i D.ν)).to_subtype
  intro β hβ
  let a : Δ := ⟨β, (mem_simpleFinset D.reductive D.maximal).mp hβ⟩
  obtain ⟨a',ha',hc'⟩ : orbit b.perm a ∈ I := by rw [hI]; trivial
  have h := OrbitPairingProof.abs_sub_le_of_sameCycle b.perm
    (fun α => eval D.torus α.val X) hc.le hcyc (show b.perm.SameCycle a' a from Quotient.exact ha')
  change eval D.torus a.val X ≤ _
  linarith [(abs_le.mp h).1]

include hθ hb he in
set_option maxHeartbeats 1300000 in
/-- Uniform elliptic reduction over a compact support bound. -/
theorem ellipticReduction
    (hs : ∀ p ∈ Γ, ∀ d ∈ Γ, p⁻¹ * d * adelicPointsIso F θ p ∈ s ↔ d ∈ s)
    {Ω : Set A} (hΩ : IsCompact Ω) : Nonempty (EllipticReduction θ s Ω) := by
  obtain ⟨C, T₁, hC, hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive D.maximal
    D.generic D.K D.iwasawa D.restriction
  let r : ℝ := ∑ β ∈ Π, |eval D.torus β T₁|
  obtain ⟨c,hc,hbound⟩ := siegelSupport F G D.reductive D.torus D.i D.maximal D.ν D.generic
    θ hθ b hb D.K D.iwasawa D.restriction C hC Ω hΩ r
  obtain ⟨Y,hY,hYmem⟩ := exists_isCompact_siegel_normOne_bounded D.reductive D.maximal
    D.generic D.iwasawa D.restriction C hC T₁ (c + (orderOf b.perm : ℝ) * c)
  obtain ⟨S,hS⟩ := CentralAverageProof.finite_indices D.reductive hΩ (adelicPointsIso F θ)
    Y Y hY hY
  refine ⟨⟨Y,hY,S,?_⟩⟩
  intro x hx d hd hds z hz hΩx
  have hm := Set.eq_univ_iff_forall.mp (hcov (Π) (Finset.mem_powerset.mpr (Finset.Subset.refl _))) x
  obtain ⟨p,hp,y,hy,hpy⟩ := Set.mem_mul.mp hm
  have hpΓ : p ∈ Γ := parabolic_le_rational _ _ _ (mem_parabolic_of_mem_parabolicRationalImage hp)
  have hyx : p⁻¹ * x = y := by rw [← hpy]; group
  have hy1 : y ∈ H := hyx ▸ mul_mem (inv_mem (rationalSubgroup_le_normOneSubgroup F G hpΓ)) hx
  let e := p⁻¹ * d * adelicPointsIso F θ p
  have hes : e ∈ s := (hs p hpΓ d hd).mpr hds
  have hP : parabolic D.i D.ν (roots b.perm Set.univ) = Γ := by
    rw [roots_top, parabolic_full D.reductive D.maximal D.generic]
  have heΓ : e ∈ Γ := by
    have hfix := (hb _ (roots_subset b.perm Set.univ)).1
    rw [Adelic.image_roots] at hfix
    have h := adelicPointsIso_mem_parabolic D.i D.ν _ θ hfix p
    rw [hP] at h
    exact mul_mem (mul_mem (inv_mem hpΓ) hd) (h.mpr hpΓ)
  have hΩy : z * (y⁻¹ * e * adelicPointsIso F θ y) ∈ Ω := by
    rw [← hpy, map_mul, mul_inv_rev] at hΩx
    simpa only [e, mul_assoc] using hΩx
  obtain ⟨_, _, _, _, a, ha, _, _, _, hheight⟩ := exists_height_eq_of_mem_siegelSet
    D.reductive D.maximal D.generic D.iwasawa D.restriction C hC hy
  have hyE : y ∈ siegelSet D.maximal D.iwasawa D.restriction C ∅ 0 := by
    rw [mem_siegelSet_iff] at hy ⊢
    obtain ⟨n,hn,m,hmm,t,_,k,hk,heq⟩ := hy
    exact ⟨n,hn,m,hmm,t,fun β hβ => absurd hβ (Finset.notMem_empty β),k,hk,heq⟩
  have hr (α) (hα : α ∈ Δ) : -r ≤ eval D.torus α (ht₀ y) := by
    have hαfin := (mem_simpleFinset D.reductive D.maximal).mpr hα
    have hl := ha α hαfin
    rw [map_sub, ← hheight] at hl
    have hu : |eval D.torus α T₁| ≤ r := Finset.single_le_sum
      (f := fun β => |eval D.torus β T₁|) (fun β _ => abs_nonneg _) hαfin
    linarith [neg_abs_le (eval D.torus α T₁)]
  have htop := hbound Set.univ y hyE hy1
  dsimp only at htop
  rw [roots_top, parabolic_full D.reductive D.maximal D.generic] at htop
  obtain ⟨hcyc,hpar⟩ := htop hr e heΓ 1 (one_mem _) z hz (by rwa [one_mul])
  have hyY := hYmem y hy hy1 (D.elliptic_height_bound b he hes (ht₀ y) hc hcyc hpar)
  exact ⟨⟨p,hpΓ⟩, hyx.symm ▸ hyY, ⟨e,heΓ⟩, hS y hyY y hyY ⟨e,heΓ⟩ ⟨z,hz⟩ hΩy, hes, rfl⟩

end Ordinary.Truncation.Data
end Langlands.TraceFormula
