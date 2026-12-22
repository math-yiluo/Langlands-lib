import Langlands.TraceFormula.GeometricKernel.IntermediateDiagonal
import Langlands.TraceFormula.TwistedParabolic.ConeDescent
import Langlands.Global.ArthurRightCosetTower
import Langlands.TraceFormula.GeometricKernel.CentralProof
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.TraceFormula.GeometricKernel.DescentProof
import Langlands.TraceFormula.GeometricKernel.ClassStability

/-! # Relative geometric diagonal and regrouping of rational cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

/-- Regroup a product with finite support on the smaller cosets. The outer
factor can be pulled outside the inner sum without a separate finiteness
hypothesis on the unweighted inner function. -/
theorem regroup_cosets {A : Type*} [Group A] {L M : Subgroup A} (h : L ≤ M)
    (u v : A → ℂ) (hu : ∀ a ∈ L, ∀ x, u (a * x) = u x)
    (hv : ∀ a ∈ M, ∀ x, v (a * x) = v x)
    (hf : (Function.support fun c : LeftCosetSpace L => u c.out * v c.out).Finite) :
    (∑' c : LeftCosetSpace L, u c.out * v c.out) =
      ∑' c : LeftCosetSpace M, (∑' d : NestedCosets L M, u (d.out.val * c.out)) * v c.out := by
  let f (c : LeftCosetSpace L) := u c.out * v c.out
  let e := rightCosetTower h
  have hs : Summable (f ∘ e) := e.summable_iff.mpr (summable_of_hasFiniteSupport hf)
  refine (e.tsum_eq f).symm.trans ((hs.tsum_prod' (fun c => hs.prod_factor c)).trans ?_)
  refine tsum_congr fun c => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun d => ?_
  let a := d.out.val * c.out
  have he : (e (c,d)).out * a⁻¹ ∈ L :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq (e (c,d))).symm)
  have hu' := hu _ he a
  have hv' := hv _ (h he) a
  simp only [inv_mul_cancel_right] at hu' hv'
  change u (e (c,d)).out * v (e (c,d)).out = u a * v c.out
  rw [hu', hv', show v a = v c.out from hv _ d.out.property c.out]

namespace Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "R" => roots b.perm
local notation "ht" => height hi hK hρ
local notation "P₀" => fun I => parabolicRationalSubgroup F (Standard.parabolicHom i ν (R I))
local notation "B₀" => OrbitCones.dual hG hi hν D b
local notation "g₀" => OrbitCones.shiftGamma hG hi hν D b hK hρ
local notation "k₀" => fun I => kernel i ν hG (R I) θ

/-- Inner kernel summed with the signed dual cutoff from `I` to `J`. -/
def relativePiece (I J : Index b.perm) (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (x : A) : ℂ :=
  (B₀ (ht x - t) I J : ℂ) * k₀ I ω f s x x

local notation "p₀" => relativePiece hG hi hν D b hK hρ

/-- Relative diagonal on the intermediate parabolic, before the outer Gamma factor. -/
def relativeDiagonal (J : Index b.perm) (t : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    (x : A) : ℂ :=
  let := indices hG hi b.perm
  ∑ I, ∑' d : NestedCosets (P₀ I) (P₀ J), p₀ I J t ω f s (d.out.val.val * x)

local notation "D₀" => relativeDiagonal hG hi hν D b hK hρ

variable {ω : AdelicGroupPoints F G →* Circle} {f : AdelicGroupPoints F G → ℂ}
  {s : Set (AdelicGroupPoints F G)}
  (hk : ∀ I : Index b.perm, ∀ a ∈ parabolic i ν (roots b.perm I), ∀ x : AdelicGroupPoints F G,
    kernel i ν hG (roots b.perm I) θ ω f s (a * x) (a * x) =
      kernel i ν hG (roots b.perm I) θ ω f s x x)

include hk in
theorem relativePiece_mul (I J : Index b.perm) (t : V T) {a : Γ} (ha : a ∈ P₀ I) (x : A) :
    p₀ I J t ω f s (a.val * x) = p₀ I J t ω f s x := by
  unfold relativePiece
  rw [OrbitCones.dual_mul hG hi hν D b hK hρ I J ha]
  exact congrArg (_ * ·) (hk I a.val ha x)

include hk in
theorem relativeDiagonal_mul (J : Index b.perm) (t : V T) {a : Γ} (ha : a ∈ P₀ J) (x : A) :
    D₀ J t ω f s (a.val * x) = D₀ J t ω f s x := by
  unfold relativeDiagonal
  refine Finset.sum_congr rfl fun I _ => ?_
  have hu (b' : Γ) (hb' : b' ∈ P₀ I) (y : Γ) :
      p₀ I J t ω f s ((b' * y).val * x) = p₀ I J t ω f s (y.val * x) := by
    rw [Subgroup.coe_mul, mul_assoc, relativePiece_mul hG hi hν D b hK hρ hk I J t hb']
  simpa only [Subgroup.coe_mul, mul_assoc] using tsum_nestedCosets_mul_right (P₀ I) (P₀ J)
    ⟨a,ha⟩ (fun y => p₀ I J t ω f s (y.val * x)) hu

include hk in
private theorem regroup_piece (hcut : CutoffBoundsStatement) (I J : Index b.perm) (t : V T)
    (z x : A) :
    parabolicDiagonal Γ (parabolic i ν (R I))
      (fun y => (OrbitCones.translatedTerm hG hi hν D b hK hρ I J t y z : ℂ)) (k₀ I ω f s) x =
    ∑' c : Cosets b.perm J,
      (∑' d : NestedCosets (P₀ I) (P₀ J), p₀ I J t ω f s (d.out.val.val * (c.out.val * x))) *
        (g₀ J t (c.out.val * x) z : ℂ) := by
  by_cases hIJ : I ⊆ J
  · have hle : P₀ I ≤ P₀ J := by
      apply parabolicRationalSubgroup_mono hG hi hν _ (roots_subset b.perm J)
      rintro _ ⟨hα,ho⟩
      exact ⟨hα,hIJ ho⟩
    let u (a : Γ) := p₀ I J t ω f s (a.val * x)
    let v (a : Γ) := (g₀ J t (a.val * x) z : ℂ)
    have hu : ∀ a ∈ P₀ I, ∀ y, u (a * y) = u y := by
      intro a ha y
      simp only [u, Subgroup.coe_mul, mul_assoc, relativePiece_mul hG hi hν D b hK hρ hk I J t ha]
    have hv : ∀ a ∈ P₀ J, ∀ y, v (a * y) = v y := by
      intro a ha y
      simp only [v, Subgroup.coe_mul, mul_assoc, OrbitCones.shiftGamma_mul hG hi hν D b hK hρ J ha]
    have he (a : Γ) : u a * v a =
        (OrbitCones.translatedTerm hG hi hν D b hK hρ I J t (a.val * x) z : ℂ) *
          k₀ I ω f s (a.val * x) (a.val * x) := by
      simp only [u, v, relativePiece, OrbitCones.translatedTerm, OrbitCones.shiftGamma, Int.cast_mul]
      exact mul_right_comm _ _ _
    have hf : (Function.support fun c : Cosets b.perm I => u c.out * v c.out).Finite := by
      apply (OrbitCones.finite_translatedTerm hG hi hν D b hK hρ hcut I J t
        (Ω := {x}) (U := {z}) isCompact_singleton isCompact_singleton).subset
      intro c hc
      refine ⟨x,rfl,z,rfl, fun h0 => hc ?_⟩
      exact (he _).trans (by rw [h0, Int.cast_zero, zero_mul])
    refine (tsum_congr fun c : Cosets b.perm I => (he c.out).symm).trans ?_
    refine (regroup_cosets hle u v hu hv hf).trans ?_
    simp only [u, v, Subgroup.coe_mul, mul_assoc]
  · have hz (y : V T) : B₀ y I J = 0 := by
      let := OrbitCones.orbitFintype hG hi b
      exact ConeMatrices.transition_of_not_subset _ _ hIJ
    simp only [parabolicDiagonal, OrbitCones.translatedTerm, relativePiece, hz, zero_mul,
      Int.cast_zero, tsum_zero]

include hk in
theorem intermediateDiagonal_eq_tsum (hcut : CutoffBoundsStatement) (J : Index b.perm)
    (t : V T) (z x : A) :
    intermediateDiagonal hG hi hν D b hK hρ J t ω f s z x =
      ∑' c : Cosets b.perm J, D₀ J t ω f s (c.out.val * x) * (g₀ J t (c.out.val * x) z : ℂ) := by
  let := indices hG hi b.perm
  let a (I : Index b.perm) (c : Cosets b.perm J) :=
    (∑' d : NestedCosets (P₀ I) (P₀ J), p₀ I J t ω f s (d.out.val.val * (c.out.val * x))) *
      (g₀ J t (c.out.val * x) z : ℂ)
  have ha : ∀ I ∈ Finset.univ, Summable (a I) := by
    intro I _
    apply summable_of_hasFiniteSupport
    apply (OrbitCones.finite_shiftGamma hG hi hν D b hK hρ hcut J t
      (Ω := {x}) (U := {z}) isCompact_singleton isCompact_singleton).subset
    intro c hc
    refine ⟨x,rfl,z,rfl,fun h0 => hc ?_⟩
    simp only [a, h0, Int.cast_zero, mul_zero]
  calc
    _ = ∑ I, ∑' c, a I c := Finset.sum_congr rfl fun I _ =>
      regroup_piece hG hi hν D b hK hρ hk hcut I J t z x
    _ = ∑' c, ∑ I, a I c := (Summable.tsum_finsetSum ha).symm
    _ = _ := by
      refine tsum_congr fun c => ?_
      dsimp only [a, relativeDiagonal]
      rw [Finset.sum_mul]

include hi hν in
/-- The diagonal invariance required for regrouping, obtained by descent of
the unipotent quotient integral with its central average. -/
theorem parabolic_kernel_invariance (hb : b.Transports)
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hr : ∀ I : Index b.perm, ∀ p ∈ parabolic i ν (R I), ∀ r : lattice i ν (R I),
      p * adelicPointsIso F θ r.val.val ∈ s ↔ p ∈ s)
    (hs : ∀ a ∈ Γ, ∀ p ∈ Γ, a⁻¹ * p * adelicPointsIso F θ a ∈ s ↔ p ∈ s)
    (I : Index b.perm) (a : A) (ha : a ∈ parabolic i ν (R I)) (x : A) :
    k₀ I ω f s (a * x) (a * x) = k₀ I ω f s x x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨hsm,hconn,hu,hP,hΛ,hn,hl,hθ,hZ,_⟩ := kernelStructure F G hG T i hi ν hν θ b hb I
  have htest : Endoscopy.Truncation.KernelTest 1 (average hG f) :=
    ((centralAverageStatement hG (tsupport f) hc).2.2 f hf (subset_tsupport f)).2.1
  have hd := parabolicDescent (Standard.unipotentHom i ν (R I)) hG hsm hconn hu
    (parabolic i ν (R I)) (adelicPointsIso F θ) ω (average hG f) s hP hΛ hn hl
    (fun p => (hθ p).mpr) (fun p => (hZ p).mpr) hω hωΓ hωZ htest (hr I)
  exact hd.2.2.2.2.2 a ha a ha (fun p hp => hs a (hP ha) p (hP hp)) x x

theorem regroup_full (hcut : CutoffBoundsStatement) (hb : b.Transports)
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (J : Index b.perm)
    (t : V T) (z x : A) :
    intermediateDiagonal hG hi hν D b hK hρ J t ω f Set.univ z x =
      ∑' c : Cosets b.perm J, D₀ J t ω f Set.univ (c.out.val * x) *
        (g₀ J t (c.out.val * x) z : ℂ) := by
  apply intermediateDiagonal_eq_tsum hG hi hν D b hK hρ _ hcut
  exact parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf hc (by simp) (by simp)

theorem regroup_class (hcut : CutoffBoundsStatement) (hj : JordanStatement)
    (hst : ClassStabilityStatement) (hθ : FixesPair i ν θ) (hb : b.Transports)
    (hω : Continuous ω) (hωΓ : ∀ a ∈ Γ, ω a = 1)
    (hωZ : ∀ a ∈ canonicalSubgroup F G, ω a = 1)
    (hf : Continuous f) (hc : HasCompactSupport f) (o : Classes θ) (J : Index b.perm)
    (t : V T) (z x : A) :
    intermediateDiagonal hG hi hν D b hK hρ J t ω f o.val z x =
      ∑' c : Cosets b.perm J, D₀ J t ω f o.val (c.out.val * x) *
        (g₀ J t (c.out.val * x) z : ℂ) := by
  apply intermediateDiagonal_eq_tsum hG hi hν D b hK hρ _ hcut
  exact parabolic_kernel_invariance hG hi hν b hb hω hωΓ hωZ hf hc
    (fun I => hst hj F G hG T i hi ν hν θ hθ b hb I o) ((hj F G hG θ).2.2 o).2.2

end Adelic

end Langlands.TraceFormula.GeometricKernel
