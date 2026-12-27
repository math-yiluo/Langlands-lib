import Langlands.TraceFormula.GeometricKernel.RationalRadicalRow
import Langlands.Global.AdelicConstantTermAverage

/-! # Equality of the conjugation and translation averages in a regular radical slice -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints TwistedParabolic Endoscopy.SimultaneousTransfer

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm)

local notation "J" => roots b.perm I
local notation "N" => standardUnipotentPoints i ν J
local notation "U" => unipotent i ν J
local notation "Λ" => lattice i ν J
local notation "τ" => adelicPointsIso F θ

/-- The summand in a parabolic kernel row with the radical acting on the right. -/
def translationSummand (m : rationalPoints G) (f : AdelicGroupPoints F G → ℂ)
    (x : U) (n : N) : ℂ :=
  f (principal F G (n.val * m) * τ x.val)

/-- The translation sum on a single rational Levi row. -/
def translationRow (m : rationalPoints G) (f : AdelicGroupPoints F G → ℂ)
    (q : LeftCosetSpace Λ) : ℂ :=
  ∑' n, translationSummand b I m f q.out n

variable (hG : IsConnectedReductive G)
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (hb : b.Transports) {m s : rationalPoints G} (hm : m ∈ standardLeviPoints i ν (roots b.perm I))

attribute [local instance] RadicalDecayProof.isClosed_radical

local notation "a" => principal F G m
local notation "V" => radical i ν J
local notation "dn" => AdelicSubgroupPoints.normalizedHaarMeasure F G V
local notation "dq" => AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G V

include hb hm in
omit [LocallyOfFiniteType G.X.hom] [Mono i.hom.hom.left] in
private theorem exists_rowAut :
    ∃ e : U ≃ₜ* U, (∀ x : U, (e x).val * a = a * τ x.val) ∧
      ∀ x, x ∈ Λ ↔ e x ∈ Λ := by
  obtain ⟨-, -, hU⟩ := hb _ (roots_subset b.perm I)
  rw [image_roots] at hU
  have ha : a ∈ levi i ν J :=
    (mem_levi_iff i ν J _).mpr
      ⟨basePointEquiv m, (standardLevi i ν J).comp_mem _ hm, rfl⟩
  obtain ⟨e,he,hΛ⟩ := exists_unipotentAut i ν J θ hU ⟨a,ha⟩
  exact ⟨e, fun x => by rw [he]; exact inv_mul_cancel_right _ _, hΛ⟩

include hG hi hν hb hm in
set_option maxHeartbeats 1200000 in
/-- The right translation formula only needs a rational Levi point. -/
theorem integral_translationRow (f : AdelicGroupPoints F G → ℂ)
    (hf : Integrable (fun n : U => f (n.val * a)) dn) :
    (∀ᵐ q ∂dq, ∀ x : U, LeftCosetSpace.mk Λ x = q → Summable (translationSummand b I m f x)) ∧
    Integrable (translationRow b I m f) dq ∧
    (∫ q, translationRow b I m f q ∂dq) = ∫ n : U, f (n.val * a) ∂dn := by
  have := RadicalDecayProof.compactSpace_radical i ν hG hi hν (roots_subset b.perm I)
  have : LocallyCompactSpace U := (RadicalDecayProof.isClosed_radical i ν J).locallyCompactSpace
  have : SecondCountableTopology U :=
    TopologicalSpace.Subtype.secondCountableTopology (U : Set (AdelicGroupPoints F G))
  have : BorelSpace (LeftCosetSpace Λ) := AdelicSubgroupPoints.rationalQuotientBorelSpace F G V
  have : (dn).IsHaarMeasure := AdelicSubgroupPoints.isHaarMeasure_normalizedHaarMeasure V
  have : (Measure.haar : Measure U).IsMulRightInvariant :=
    AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient F G V
  have hd := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G V
  have : Countable Λ := LeftCosetSpace.countable_of_isDiscrete Λ hd
  obtain ⟨e,he,hΛ⟩ := exists_rowAut b I hb hm
  have hmass := AdelicSubgroupPoints.normalizedHaarMeasure_fundamentalDomain V
  have hp : MeasurePreserving e dn dn :=
    ConstantTermAverage.measurePreserving_of_preserves_fundamentalDomain dn e Λ hΛ
      (LeftCosetSpace.measurableSet_fundamentalDomain Λ hd)
      (LeftCosetSpace.isFundamentalDomain Λ hd dn)
      (by rw [hmass]; exact one_ne_zero) (by rw [hmass]; exact ENNReal.one_ne_top)
  let g := (fun n : U => f (n.val * a)) ∘ e
  have hg := hp.integrable_comp_of_integrable hf
  have heq : (∫ n, g n ∂dn) = ∫ n : U, f (n.val * a) ∂dn :=
    hp.integral_comp e.toHomeomorph.measurableEmbedding (fun n : U => f (n.val * a))
  let d : Λ ≃ N := (e.toEquiv.subtypeEquiv hΛ).trans (latticeEquiv i ν J).symm
  have hd' (r : Λ) : principal F G (d r).val = (e r.val).val := by
    rw [← latticeEquiv_val i ν J]
    simp only [d, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hterm (x : U) (r : Λ) : g (r.val * x) = translationSummand b I m f x (d r) := by
    dsimp only [g, Function.comp_apply, translationSummand]
    rw [map_mul, Subgroup.coe_mul, mul_assoc, he, map_mul, hd', mul_assoc]
  have hr : translationRow b I m f = LeftCosetSpace.automorphize Λ g := by
    funext q
    unfold translationRow
    rw [← d.tsum_eq]
    conv_rhs => rw [← show LeftCosetSpace.mk Λ q.out = q from Quotient.out_eq q,
      LeftCosetSpace.automorphize_mk]
    exact tsum_congr fun r => (hterm q.out r).symm
  obtain ⟨hs,hi',hi''⟩ := integral_periodization Λ hd
    (AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure_isCompatible F G V) hg
  rw [hr]
  refine ⟨?_, hi', hi''.trans heq⟩
  filter_upwards [hs] with q hq x hx
  exact d.summable_iff.mp ((hq x hx).congr (hterm x))

include hG hi hν hb hm in
/-- The twisted conjugation average equals the parabolic kernel average on a
single Levi row with trivial rational radical centralizer. -/
theorem radical_average (hs : IsSemisimplePart θ m s) (hC : radicalCentralizer b I s = ⊥)
    (f : AdelicGroupPoints F G → ℂ) (hf : Integrable (fun n : U => f (n.val * a)) dn) :
    Integrable (rationalRadicalRow b I m f) dq ∧ Integrable (translationRow b I m f) dq ∧
    (∫ q, rationalRadicalRow b I m f q ∂dq) = ∫ q, translationRow b I m f q ∂dq := by
  obtain ⟨-,hj,hj'⟩ := integral_rationalRadicalRow b I hG hi hν hm hs hC f hf
  obtain ⟨-,hk,hk'⟩ := integral_translationRow b I hG hi hν hb hm f hf
  exact ⟨hj,hk,hj'.trans hk'.symm⟩

include hG hi hν hb hm in
theorem radical_average_regular (hreg : RegularModel θ m)
    (f : AdelicGroupPoints F G → ℂ) (hf : Integrable (fun n : U => f (n.val * a)) dn) :
    Integrable (rationalRadicalRow b I m f) dq ∧ Integrable (translationRow b I m f) dq ∧
    (∫ q, rationalRadicalRow b I m f q ∂dq) = ∫ q, translationRow b I m f q ∂dq := by
  have hs := IsSemisimplePart.self hreg.semisimple
  exact radical_average b I hG hi hν hb hm hs
    (radicalCentralizer_eq_bot b I hG hi hν hm hs hreg) f hf

end Langlands.TraceFormula.GeometricKernel.Adelic
