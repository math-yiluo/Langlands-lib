import Langlands.Stabilization.TwistedElliptic.QuasiSplitGaugeCell
import Langlands.Global.OpenCellUnfoldingProof
import Langlands.Global.TorusIdealSumProof
import Langlands.Global.ShellDeviation
import Langlands.Global.ShellIdealProfile
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Global.AdelicGroupRationalTopology
import Langlands.Global.AdelicGroupPolish

/-! # A criterion in terms of unipotent orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology NumberField Metric
open scoped CategoryTheory.MonObj ENNReal Classical Pointwise

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity Global.IdealCount
open EisensteinGenericInjectivity NumberField.mixedEmbedding

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G U V : GroupScheme (Spec (CommRingCat.of F))}

set_option maxHeartbeats 600000 in
/-- Rational factorization, translated orbital integrals, and the mass of the test
in the same torus coordinates. The local lower estimates only involve the zero and
first valuation vectors. -/
def HasGaugeOrbitalFormula (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (i : U ⟶ G) (j : V ⟶ G) (du : Measure (AdelicGroupPoints F U))
    (dv : Measure (AdelicGroupPoints F V)) (K : Set (AdelicGroupPoints F G)) (M : ℝ) : Prop :=
  ∃ (k : ℕ) (E : Fin k → Type u) (_ : ∀ l, Field (E l)) (_ : ∀ l, NumberField (E l))
    (r : Fin k → ℝ) (w : Fin k → ℕ)
    (p : Global.FinitePlace F → ∀ l, Finset (Global.FinitePlace (E l)))
    (H : ∀ v, (PrimeBlock (p v) → ℕ) → ℝ) (m : Global.FinitePlace F → ℝ) (L : ℝ)
    (b : (∀ l, (E l)ˣ) → AdelicGroupPoints F G)
    (φ : (∀ l, (E l)ˣ) × rationalSubgroup F V × rationalSubgroup F U → rationalSubgroup F G),
    (∀ l, r l ∈ Set.Ioo (0 : ℝ) 1) ∧ (∀ l, 0 < w l) ∧
    (∀ v v', v ≠ v' → ∀ l, Disjoint (p v l) (p v' l)) ∧
    (∃ B : ℕ, ∀ v, Fintype.card (PrimeBlock (p v)) ≤ B) ∧
    (∀ v, HasSum (fun e => H v e * shellMass (primeWeight (p v)) e) (m v)) ∧
    (∀ v, 0 < m v) ∧ HasProd m L ∧ L ≠ 0 ∧
    (∀ᶠ v in cofinite, (∀ e, 0 ≤ H v e) ∧ 1 ≤ H v 0 ∧
      ∀ a, primeWeight (p v) a ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ∧
        primeWeight (p v) a * (1 - H v (firstOrder a)) ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ 2) ∧
    Function.Injective φ ∧
    (∀ t y x, (φ (t, y, x) : AdelicGroupPoints F G) =
      (AdelicGroupPoints.map F V G j y)⁻¹ * b t * AdelicGroupPoints.map F U G i x) ∧
    (∀ (n : ℕ) (g : rationalSubgroup F G) (y : AdelicGroupPoints F V) (x : AdelicGroupPoints F U),
      (AdelicGroupPoints.map F V G j y)⁻¹ * g.val * AdelicGroupPoints.map F U G i x * (ray F χ 1)⁻¹ ^ n ∈ K → g ∈ Set.range φ) ∧
    (∀ (n : ℕ) (t : ∀ l, (E l)ˣ),
      (∫⁻ y, ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞))
        ((AdelicGroupPoints.map F V G j y)⁻¹ * b t * AdelicGroupPoints.map F U G i x * (ray F χ 1)⁻¹ ^ n) ∂du ∂dv).toReal =
      if ∀ l, mixedEmbedding (E l) (t l) ∈ Real.exp (w l) ^ n • closedBall (1 : mixedSpace (E l)) (r l)
      then (if inBox (fun l => (⊤ : Ideal (𝓞 (E l)))) t then
              ∏' v, H v (primeOrders (p v) t) else 0) /
            ∏ l, (Real.exp (w l) ^ n) ^ Module.finrank ℚ (E l)
      else 0) ∧
    M = (∏ l, r l ^ Module.finrank ℚ (E l) / unitBallCovolume (E l)) * L

/-- A compact test with a compatible formula for orbital integrals over two subgroups
and for the gauge mass. Both subgroup measures give the rational quotient mass one. -/
def QuasiSplitGaugeOrbitStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a : GaugeLevel G d), IsSimplyConnected G → IsQuasiSplit G →
    a.ProductNormalized →
    ∃ (P U V : GroupScheme (Spec (CommRingCat.of F)))
      (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (j : P ⟶ G) (i : U ⟶ G) (i' : V ⟶ G)
      (du : Measure (AdelicGroupPoints F U)) (S : Set (AdelicGroupPoints F U))
      (dv : Measure (AdelicGroupPoints F V)) (T : Set (AdelicGroupPoints F V))
      (K : Set (AdelicGroupPoints F G)),
      (Dynamic.parabolic χ).IsRepresentedBy j ∧ IsGeometricBorelSubgroup j ∧
      (Dynamic.unipotent χ).IsRepresentedBy i ∧ IsClosedSubgroup i' ∧
      du.IsHaarMeasure ∧ IsFundamentalDomain (rationalSubgroup F U) S du ∧
      du S = 1 ∧ IsCompact (closure S) ∧
      dv.IsHaarMeasure ∧ IsFundamentalDomain (rationalSubgroup F V) T dv ∧
      dv T = 1 ∧ IsCompact (closure T) ∧
      IsCompact K ∧ a.m.map Subtype.val (frontier K) = 0 ∧
      0 < (a.m.map Subtype.val K).toReal ∧
      HasGaugeOrbitalFormula χ i i' du dv K (a.m.map Subtype.val K).toReal

private theorem inverse_norm_square (F : Type u) [Field F] [NumberField F] :
    Summable (fun v : Global.FinitePlace F => (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ 2) := by
  refine (HeckeEulerProduct.summable_absNorm_rpow (K := F) (σ := 2) (by norm_num)).congr ?_
  intro v
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, inv_pow]

private theorem compact_average [IsAffine G.X.left] (j : V ⟶ G)
    (dv : Measure (AdelicGroupPoints F V)) (T : Set (AdelicGroupPoints F V))
    (ht : dv T = 1) (hc : IsCompact (closure T)) :
    IsProbabilityMeasure ((dv.restrict T).map (AdelicGroupPoints.map F V G j)) ∧
      ∃ C, IsCompact C ∧ ((dv.restrict T).map (AdelicGroupPoints.map F V G j)) Cᶜ = 0 := by
  let f : AdelicGroupPoints F V → AdelicGroupPoints F G := AdelicGroupPoints.map F V G j
  have hf : Continuous f := (AdelicGroupPoints.map F V G j).continuous
  have hC := hc.image hf
  constructor
  · constructor
    rw [Measure.map_apply hf.measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, ht]
  refine ⟨_, hC, ?_⟩
  rw [Measure.map_apply hf.measurable hC.measurableSet.compl,
    Measure.restrict_apply (hf.measurable hC.measurableSet.compl)]
  have he : (f ⁻¹' (f '' closure T)ᶜ) ∩ T = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun x hx => hx.1 ⟨x, subset_closure hx.2, rfl⟩
  rw [he, measure_empty]

set_option maxHeartbeats 1400000 in
/-- Unfolding and summing the individual torus integrals gives a common ideal expansion. -/
theorem HasGaugeOrbitalFormula.hasIdealExpansion
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]
    [IsAffine V.X.left] [LocallyOfFiniteType V.X.hom]
    (hd : ShellDeviationStatement.{u,u}) (hp : ShellIdealProfileStatement.{u})
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {i : U ⟶ G} {j : V ⟶ G}
    {du : Measure (AdelicGroupPoints F U)} {dv : Measure (AdelicGroupPoints F V)}
    [du.IsHaarMeasure] [dv.IsHaarMeasure]
    {S : Set (AdelicGroupPoints F U)} {T : Set (AdelicGroupPoints F V)}
    {K : Set (AdelicGroupPoints F G)} {M : ℝ}
    (h : HasGaugeOrbitalFormula χ i j du dv K M)
    (hS : IsFundamentalDomain (rationalSubgroup F U) S du) (hs : du S = 1)
    (hsc : IsCompact (closure S))
    (hT : IsFundamentalDomain (rationalSubgroup F V) T dv) (ht : dv T = 1)
    (htc : IsCompact (closure T)) (hK : IsCompact K) :
    HasIdealExpansion.{u} (horosphereCount χ i du S ((dv.restrict T).map
      (AdelicGroupPoints.map F V G j)) K) M := by
  obtain ⟨k,E,_,_,r,w,p,H,m,L,b,φ,hr,hw,hdis,hB,hH,hm,hprod,hL,hgood,hinj,hφ,hrange,ho,hM⟩ := h
  have hle (v : Global.FinitePlace F) (a : PrimeBlock (p v)) : primeWeight (p v) a ≤ 1 / 2 := by
    have ha : (2 : ℕ) ≤ Ideal.absNorm a.2.val.asIdeal :=
      NumberField.HeightOneSpectrum.one_lt_absNorm a.2.val
    rw [primeWeight, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ha)
  have he := hd (fun v => PrimeBlock (p v)) (fun v => primeWeight (p v)) H m _ L
    (fun v a => by unfold primeWeight; positivity) hle hB hH hm hprod hL (inverse_norm_square F)
    (hgood.mono fun v hv => ⟨by positivity, hv⟩)
  obtain ⟨α,I,c,hmass,hprofile⟩ := hp E p H m hdis hB hH he
  refine ⟨k,E,_,_,r,w,α,I,c,hr,hw,hmass.summable,?_,?_⟩
  · intro n
    let : Countable (∀ l, (E l)ˣ) := Function.Injective.countable
      (f := fun t => φ (t, 1, 1)) (fun _ _ hxy => congrArg Prod.fst (hinj hxy))
    let f := AdelicGroupPoints.map F U G i
    let g := AdelicGroupPoints.map F V G j
    have hu := OpenCell.double_unfolding (rationalSubgroup F G) (rationalSubgroup F U)
      (rationalSubgroup F V) f.toMonoidHom g.toMonoidHom f.continuous g.continuous
      du dv S T hS hT hsc (by rw [hs]; exact ENNReal.one_ne_top)
      htc (by rw [ht]; exact ENNReal.one_ne_top) K hK ((ray F χ 1)⁻¹ ^ n) b φ hinj hφ (hrange n)
    have hsum := torusIdealSum E r (fun l => Real.exp (w l) ^ n) (fun l => (hr l).2)
      (fun _ => by positivity) I c hmass.summable
    refine hu.trans (Eq.trans ?_ hsum.tsum_eq)
    refine tsum_congr fun t => ?_
    rw [hprofile]
    refine (ho n t).trans ?_
    split_ifs <;> rfl
  · rw [hmass.tsum_eq, hprod.tprod_eq]
    exact hM

set_option maxHeartbeats 700000 in
/-- The orbital criterion gives a continuity test for the horosphere argument. -/
theorem quasiSplitGaugeCell_of_orbit (hd : ShellDeviationStatement.{u,u})
    (hp : ShellIdealProfileStatement.{u}) (ho : QuasiSplitGaugeOrbitStatement.{u}) :
    QuasiSplitGaugeCellStatement.{u} := by
  intro F _ _ G d a hG hqs ha
  obtain ⟨P,U,V,χ,j,i,i',du,S,dv,T,K,hj,hB,hi,hi',hdu,hS,hs,hsc,hdv,hT,ht,htc,hK,hfr,hpK,h⟩ :=
    ho a hG hqs ha
  let := a.reductive.isAffineHom
  let := a.reductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hc := Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_unipotent χ hi
  let := hc.isAffineHom
  let := hi'.isAffineHom
  let : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
  let : IsAffine V.X.left := isAffine_of_isAffineHom V.X.hom
  let := hc.locallyOfFiniteType
  let := hi'.locallyOfFiniteType
  have hv := compact_average i' dv T ht htc
  exact ⟨P,U,χ,j,i,du,S,_,K,hj,hB,hi,hdu,hS,hs,hsc,hv.1,hv.2,hK,hfr,hpK,
    h.hasIdealExpansion hd hp hS hs hsc hT ht htc hK⟩

end Langlands.Stabilization.TwistedElliptic
