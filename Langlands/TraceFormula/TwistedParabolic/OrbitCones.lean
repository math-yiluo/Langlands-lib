import Langlands.TraceFormula.TwistedParabolic.ConeMatrices
import Langlands.TraceFormula.TwistedParabolic.ProjectionProof
import Langlands.Global.ArthurTruncationGammaExpansion

/-! # Simple-root orbits and strict relative cone tests -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic.OrbitCones

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
  ProjectionProof ConeMatrices

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "πₐ" => levelProjection hG hi ν D
local notation "W" => orbitWeight hG hi D b.perm
local notation "P₀" => project hG hi D b.perm ∅

/-- Fixed representative modulo the split centre and the moving directions of the twist. -/
def fixedHeight : V T →ₗ[ℝ] V T :=
  let E := b.fixedRelative D (R ∅) Δ
  let e := LinearEquiv.ofBijective ((P₀).domRestrict E) (bijective_ker hG hi hν D b ∅).1
  E.subtype.comp (e.symm.toLinearMap.comp P₀)

local notation "fixH" => fixedHeight hG hi hν D b

theorem fixedHeight_mem (H : V T) : fixH H ∈ b.fixedRelative D (R ∅) Δ := by
  let e := LinearEquiv.ofBijective ((P₀).domRestrict _) (bijective_ker hG hi hν D b ∅).1
  exact (e.symm (P₀ H)).property

theorem project_fixedHeight (H : V T) : P₀ (fixH H) = P₀ H := by
  let e := LinearEquiv.ofBijective ((P₀).domRestrict _) (bijective_ker hG hi hν D b ∅).1
  exact e.apply_symm_apply (P₀ H)

/-- The root value at the lower endpoint of a parabolic interval. -/
def rootValue (H : V T) (I : Index b.perm) (o : Orbit b.perm) : ℝ :=
  eval T o.out.val (πₐ (R I) (fixH H))

/-- The fundamental weight value for the root subsystem at the upper endpoint. -/
def weightValue (H : V T) (J : Index b.perm) (o : Orbit b.perm) : ℝ :=
  W o (fixH H - πₐ (R J) (fixH H))

local notation "α₀" => rootValue hG hi hν D b
local notation "ω₀" => weightValue hG hi hν D b

theorem rootValue_orbit (H : V T) (I : Index b.perm) (a : Δ) :
    α₀ H I (orbit b.perm a) = eval T a.val (πₐ (R I) (fixH H)) := by
  have : Finite Δ := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  let x := πₐ (R I) (fixH H)
  have hx : x ∈ b.fixedTorus := fixed_level hG hi hν D b (roots_subset b.perm I)
    (image_roots b I) (fixedHeight_mem hG hi hν D b H).2
  have he (d : Δ) : eval T (b.perm d).val x = eval T d.val x := by
    rw [eval_eq_pair, eval_eq_pair, b.perm_val]
    nth_rw 1 [← (mem_fixed b x).mp hx]
    exact pair_congr b.torus (TensorProduct.tmul ℤ (1 : ℝ) d.val) x
  have hc : b.perm.SameCycle a (orbit b.perm a).out :=
    Quotient.exact (orbit_out b (orbit b.perm a)).symm
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  change eval T (orbit b.perm a).out.val x = eval T a.val x
  rw [← hn]
  clear hn
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, he, ih]

theorem weightValue_orbit (H : V T) (J : Index b.perm) (a : Δ) (ha : a.val ∈ R J) :
    ω₀ H J (orbit b.perm a) = weight hG hi ν D (R J) a.val (fixH H) := by
  let x := fixH H
  let y := πₐ (R J) x
  have hx : x ∈ b.fixedTorus := (fixedHeight_mem hG hi hν D b H).2
  have hy : y ∈ b.fixedTorus := fixed_level hG hi hν D b (roots_subset b.perm J)
    (image_roots b J) hx
  have hxy : x - y ∈ corootSubspace D (R J) := sub_levelProjection_mem_span hG hi D (R J) x
  have hxy' : x - y ∈ corootSubspace D Δ := by
    apply Submodule.span_mono _ hxy
    rintro _ ⟨β,hβ,rfl⟩
    exact ⟨β, roots_subset b.perm J hβ, rfl⟩
  change W _ (x - y) = weight hG hi ν D (R J) a.val x
  rw [← weight_fixed hG hi hν D b hxy' (b.fixedTorus.sub_mem hx hy) a,
    ← weight_eq_of_mem_corootSubspace hG hi D hν (roots_subset b.perm J) Set.Subset.rfl ha hxy,
    map_sub, weight_eq_zero_of_mem_rootAnnihilator hG hi ν D (R J) a.val
      (levelProjection_mem_rootAnnihilator hG hi D hν (roots_subset b.perm J) x), sub_zero]

omit [Mono i.hom.hom.left] in
theorem roots_top : R Set.univ = Δ := by
  exact Set.Subset.antisymm (roots_subset _ _) fun a ha => ⟨ha, Set.mem_univ _⟩

theorem weightValue_top (H : V T) (o : Orbit b.perm) : ω₀ H Set.univ o = W o H := by
  have hx := fixedHeight_mem hG hi hν D b H
  have he := weightValue_orbit hG hi hν D b H Set.univ o.out (by rw [roots_top]; exact o.out.2)
  rw [roots_top, weight_fixed hG hi hν D b hx.1.2 hx.2, orbit_out] at he
  exact he.trans (congrFun (project_fixedHeight hG hi hν D b H) ⟨o, by simp⟩)

/-- Strict root test on each orbit. -/
def rootTest (H : V T) (I : Index b.perm) (o : Orbit b.perm) : ℤ :=
  if 0 < α₀ H I o then 1 else 0

/-- Strict dual test on each orbit. -/
def weightTest (H : V T) (J : Index b.perm) (o : Orbit b.perm) : ℤ :=
  if 0 < ω₀ H J o then 1 else 0

local notation "r" => rootTest hG hi hν D b
local notation "w" => weightTest hG hi hν D b

/-- Finite set of ordinary simple roots in the Levi. -/
def rootFinset (I : Index b.perm) : Finset (characterLattice T) :=
  (((finite_relativeRoots hG hi).subset (simpleRelativeRoots_subset_relativeRoots i ν)).subset
    (roots_subset b.perm I)).toFinset

local notation "S" => rootFinset hG hi b

@[simp] theorem coe_rootFinset (I : Index b.perm) : (S I : Set (characterLattice T)) = R I :=
  Set.Finite.coe_toFinset _

theorem rootFinset_subset (I : Index b.perm) : (S I : Set (characterLattice T)) ⊆ Δ := by
  rw [coe_rootFinset]
  exact roots_subset _ _

variable {I J : Index b.perm}

theorem rootFinset_mono (h : I ⊆ J) : S I ⊆ S J := by
  rw [← Finset.coe_subset, coe_rootFinset, coe_rootFinset]
  rintro a ⟨ha, ha'⟩
  exact ⟨ha, h ha'⟩

/-- The orbit product and the ordinary product at fixed heights have the same
nonvanishing locus. Their signs can differ. -/
theorem ordinary_ne_zero_iff (h : I ⊆ J) (H X : V T) :
    gammaPrime hG hi ν D (S I) (S J) (fixH H) (fixH X) ≠ 0 ↔
      ∀ o ∈ J \ I, r H I o ≠ w (H - X) J o := by
  rw [gammaPrime_eq_prod hG hi D (rootFinset_mono hG hi b h) (rootFinset_subset hG hi b J),
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_sdiff, sub_ne_zero, ← map_sub]
  simp only [← Finset.mem_coe, coe_rootFinset]
  constructor
  · intro hn o ho
    have ha : o.out.val ∈ R J := (mem_roots _ _ _).mpr (by rw [orbit_out]; exact ho.1)
    have hi' : o.out.val ∉ R I := by rw [mem_roots, orbit_out]; exact ho.2
    have he := hn o.out.val ⟨ha,hi'⟩
    rw [← rootValue_orbit hG hi hν D b H I o.out,
      ← weightValue_orbit hG hi hν D b (H - X) J o.out ha, orbit_out] at he
    exact he
  · intro hn a ha
    let d : Δ := ⟨a, roots_subset _ _ ha.1⟩
    have he := hn (orbit b.perm d) ⟨(mem_roots _ _ d).mp ha.1, mt (mem_roots _ _ d).mpr ha.2⟩
    rw [rootTest, weightTest, rootValue_orbit, weightValue_orbit _ _ _ _ _ _ _ _ ha.1] at he
    exact he

include hν in
private theorem ordinary_zero (h : I ⊂ J) (H : V T) :
    gammaPrime hG hi ν D (S I) (S J) H 0 = 0 := by
  let := finite_indivisibleRoots hG hi
  let idx (K : Index b.perm) := standardIndex hG hi ν (S K)
  have hIJ : idx I ⊆ idx J := standardIndex_mono hG hi ν
    (Finset.coe_subset.mpr (rootFinset_mono hG hi b h.1))
  have hne : idx I ≠ idx J := by
    intro he
    apply h.2
    intro o ho
    let a : RelativeRoot.indivisibleRoots i :=
      ⟨o.out.val, simpleRelativeRoots_subset_indivisibleRoots hG hi ν o.out.2⟩
    have ha : a ∈ idx J := by
      unfold idx
      rw [mem_standardIndex, coe_rootFinset]
      exact ⟨o.out.2, (mem_roots _ _ o.out).mpr (by rw [orbit_out]; exact ho)⟩
    rw [← he] at ha
    have hi' : o.out.val ∈ R I := by
      simpa only [coe_rootFinset] using (mem_standardIndex hG hi ν).mp ha |>.2
    rwa [mem_roots, orbit_out] at hi'
  have hs := standardIndex_subset_support hG hi D hν (S J)
  rw [gammaPrime_eq_rootPairing hG hi D (rootFinset_mono hG hi b h.1)
    (rootFinset_subset hG hi b J), map_zero, ArthurCombinatorics.gammaPrime, sub_zero,
    ArthurCombinatorics.tauTauHat_sum_eq_sigma,
    ArthurCombinatorics.sigma_self_eq_zero (b := base hG hi hν D) hIJ hs hne, mul_zero]

theorem agreement (H : V T) : Agreement (r H) (w H) := by
  intro I J h
  by_contra! hn
  have hne := (ordinary_ne_zero_iff hG hi hν D b h.1 H 0).mpr (by simpa using hn)
  rw [map_zero, ordinary_zero hG hi hν D b h] at hne
  exact hne rfl

/-- Finiteness of the simple-root orbit set. -/
@[instance_reducible] def orbitFintype : Fintype (Orbit b.perm) := by
  let : Finite Δ := ((finite_relativeRoots hG hi).subset
    (simpleRelativeRoots_subset_relativeRoots i ν)).to_subtype
  exact Fintype.ofFinite _

/-- Signed relative dual cutoffs, with one sign per orbit. -/
def dual (H : V T) : Matrix (Index b.perm) (Index b.perm) ℤ :=
  let := orbitFintype hG hi b
  signedDual (w H)

/-- Relative Gamma function, with displacement `X` subtracted from the weight argument. -/
def gamma (H X : V T) : Matrix (Index b.perm) (Index b.perm) ℤ :=
  let := orbitFintype hG hi b
  transition (r H) (w (H - X))

local notation "B" => dual hG hi hν D b
local notation "Γ" => gamma hG hi hν D b

theorem dual_top (H : V T) (I : Index b.perm) :
    B H I Set.univ = (-1 : ℤ) ^ exponent b.perm I *
      TwistedParabolic.tauHat hG hi D b.perm I H := by
  let := orbitFintype hG hi b
  rw [dual, signedDual_apply _ (Set.subset_univ I)]
  have he : Set.univ \ I = Iᶜ := by ext; simp
  simp only [he, weightTest, weightValue_top, Finset.prod_boole, Set.mem_toFinset, exponent]
  congr 1
  unfold TwistedParabolic.tauHat strict
  split_ifs with h h' h'
  · rfl
  · exact (h' fun o => h _ o.2).elim
  · exact (h fun o ho => h' ⟨o,ho⟩).elim
  · rfl

theorem gamma_ne_zero_iff (h : I ⊆ J) (H X : V T) :
    Γ H X I J ≠ 0 ↔ gammaPrime hG hi ν D (S I) (S J) (fixH H) (fixH X) ≠ 0 := by
  let := orbitFintype hG hi b
  rw [gamma, transition_ne_zero_iff _ _ h, ordinary_ne_zero_iff hG hi hν D b h]

theorem gamma_support (h : I ⊆ J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H X : V T, Γ H X I J ≠ 0 →
      ∀ o ∈ J \ I, |α₀ H I o| ≤ C * ∑ a ∈ S J \ S I,
        |weight hG hi ν D (R J) a (fixH X)| := by
  obtain ⟨C, hC, hc⟩ := exists_abs_eval_le_of_gammaPrime_ne_zero hG hi hν D
    (rootFinset_mono hG hi b h) (rootFinset_subset hG hi b J)
  refine ⟨C, hC, ?_⟩
  intro H X hn o ho
  have ha : o.out.val ∈ S J \ S I := by
    rw [Finset.mem_sdiff, ← Finset.mem_coe, ← Finset.mem_coe (s := S I),
      coe_rootFinset, coe_rootFinset, mem_roots, orbit_out, mem_roots, orbit_out]
    exact ho
  have hb := hc _ _ ((gamma_ne_zero_iff hG hi hν D b h H X).mp hn) _ ha
  rw [coe_rootFinset, coe_rootFinset] at hb
  exact hb

theorem gamma_zero (H : V T) : Γ H 0 = 1 := by
  let := orbitFintype hG hi b
  rw [gamma, sub_zero, transition_eq_one _ _ (agreement hG hi hν D b H)]

theorem gamma_diag (H X : V T) (I : Index b.perm) : Γ H X I I = 1 := by
  let := orbitFintype hG hi b
  exact transition_diag _ _ _

theorem gamma_not_subset (h : ¬ I ⊆ J) (H X : V T) : Γ H X I J = 0 := by
  let := orbitFintype hG hi b
  exact transition_of_not_subset _ _ h

theorem dual_mul_gamma (H X : V T) :
    let := indices hG hi b.perm
    B H * Γ H X = B (H - X) := by
  let := orbitFintype hG hi b
  have he := inversion _ _ (agreement hG hi hν D b H) (w (H - X))
  have hi' : indices hG hi b.perm = (inferInstance : Fintype (Index b.perm)) :=
    Subsingleton.elim _ _
  dsimp only
  rw [hi']
  exact he

theorem gamma_add (H X Y : V T) :
    let := indices hG hi b.perm
    Γ H X * Γ (H - X) Y = Γ H (X + Y) := by
  let := orbitFintype hG hi b
  have he := composition (r H) (agreement hG hi hν D b (H - X)) (w (H - X - Y))
  have hi' : indices hG hi b.perm = (inferInstance : Fintype (Index b.perm)) :=
    Subsingleton.elim _ _
  dsimp only
  rw [hi']
  unfold gamma
  rw [sub_add_eq_sub_sub]
  exact he

/-- Cutoff inversion in the original height space. -/
theorem tauHat_sub (H X : V T) (I : Index b.perm) :
    let := indices hG hi b.perm
    (-1 : ℤ) ^ exponent b.perm I * TwistedParabolic.tauHat hG hi D b.perm I (H - X) =
      ∑ J, B H I J * Γ H X J Set.univ := by
  let := indices hG hi b.perm
  rw [← dual_top hG hi hν D b, ← dual_mul_gamma hG hi hν D b H X, Matrix.mul_apply]

end Langlands.TraceFormula.TwistedParabolic.OrbitCones
