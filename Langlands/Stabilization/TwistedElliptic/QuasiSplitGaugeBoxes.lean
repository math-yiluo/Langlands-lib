import Langlands.Stabilization.TwistedElliptic.QuasiSplitGaugeOrbit
import Langlands.GroupScheme.Rational.QuasiSplitBasedCell
import Langlands.GroupScheme.Torus.FundamentalWeightRay
import Langlands.GroupScheme.Torus.WeilRestrictionGaloisPoints
import Langlands.Global.RationalTripleCellProof
import Langlands.Global.AdelicParabolicModulus
import Langlands.Global.UnipotentRationalQuotientCompactProof
import Langlands.Global.RelativelyCompactFundamentalDomainProof
import Langlands.Global.EisensteinConstantTerm.Reduction
import Langlands.GroupScheme.Dynamic.SmoothProof
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Dynamic.UnipotentUnipotenceProof

/-! # Compact tests in fundamental-weight coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology NumberField Metric
open scoped CategoryTheory.MonObj ENNReal Classical Pointwise

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global AdelicGroupPoints TraceDensity Global.IdealCount
open EisensteinGenericInjectivity NumberField.mixedEmbedding

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {F : Type u} [Field F] [NumberField F]
  {G U V : GroupScheme (Spec (CommRingCat.of F))}

private theorem normalized_unipotent [IsAffineHom G.X.hom] [Smooth G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {i : U ⟶ G}
    (hi : (Dynamic.unipotent χ).IsRepresentedBy i) :
    ∃ (du : Measure (AdelicGroupPoints F U)) (S : Set (AdelicGroupPoints F U)),
      du.IsHaarMeasure ∧ IsFundamentalDomain (rationalSubgroup F U) S du ∧
      du S = 1 ∧ IsCompact (closure S) := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : IsAffine U.X.left := isAffine_unipotent F hi
  let : Smooth U.X.hom := (dynamicSmooth F G χ U i).2.2 hi
  let : CompactSpace (RationalQuotient F U) := unipotentRationalQuotientCompact F U
    inferInstance ((dynamicConnected F G χ U i).1 hi) (dynamicUnipotentUnipotence F G χ U i hi)
  let Γ := rationalSubgroup F U
  obtain ⟨K, hK, hcov⟩ := EisensteinConstantTerm.exists_isCompact_mul_mem Γ
  obtain ⟨S, _, hsc, _, hs, _, hf, _⟩ := LeftCosetSpace.relativelyCompactFundamentalDomain
    Γ (isDiscrete_rationalSubgroup F U) K hK (by
      intro y
      obtain ⟨r, hr, y₀, hy₀, rfl⟩ := hcov y
      exact ⟨⟨r⁻¹, Γ.inv_mem hr⟩, by simpa using hy₀⟩)
  let m₀ : Measure (AdelicGroupPoints F U) := Measure.haar
  have hpos : m₀ S ≠ 0 := (hs m₀).measure_ne_zero (NeZero.ne m₀)
  have hfin : m₀ S ≠ ∞ := (hf m₀).ne
  refine ⟨(m₀ S)⁻¹ • m₀, S, Measure.IsHaarMeasure.smul m₀ (ENNReal.inv_ne_zero.mpr hfin)
    (ENNReal.inv_ne_top.mpr hpos), hs _, ?_, hsc⟩
  exact ENNReal.inv_mul_cancel hpos hfin

/-- Rational torus point with the prescribed fundamental-weight field coordinates.
The field factors are indexed by a lifted finite set for the Weil presentation. -/
def weightTorusPoint {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {n : ℕ}
    (E : ULift.{u} (Fin n) → IntermediateField F L)
    (a : T ≅ WeilGm.commGroupScheme (CommRingCat.of F) (∀ j, E j)) :
    (∀ i : Fin n, (E ⟨i⟩)ˣ) ≃ RationalGroupPoints F T.toGrp :=
  let B := ∀ i, E i
  let W := WeilGm.groupScheme (CommRingCat.of F) B
  let e : (∀ i : Fin n, (E ⟨i⟩)ˣ) ≃ (∀ j, (E j)ˣ) :=
    ⟨fun t j => t j.down, fun s i => s ⟨i⟩, fun _ => rfl, fun _ => rfl⟩
  let f : RationalGroupPoints F W ≃ RationalGroupPoints F T.toGrp :=
    { toFun := W.affinePointsTarget (CommGroupScheme.groupHom a.inv) (CommAlgCat.of F F)
      invFun := GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom a.hom) (CommAlgCat.of F F)
      left_inv := by
        intro x
        rw [affinePointsTarget_apply, affinePointsTarget_apply, ← comp_groupHom_comp x a.inv a.hom,
          a.inv_hom_id]
        exact Category.comp_id _
      right_inv := by
        intro x
        rw [affinePointsTarget_apply, affinePointsTarget_apply, ← comp_groupHom_comp x a.hom a.inv,
          a.hom_inv_id]
        exact Category.comp_id _ }
  e.trans (MulEquiv.piUnits.symm.toEquiv.trans
    ((Units.mapEquiv (Algebra.TensorProduct.rid F B B).toMulEquiv).symm.toEquiv.trans
      ((WeilGm.affineUnitsEquiv (CommRingCat.of F) B (CommAlgCat.of F F)).symm.toEquiv.trans f)))

/-- A box test with a local open cell condition, an orbital integral formula and
an absolute mass formula in fixed field coordinates. -/
def HasWeightBoxMass {Z : GroupScheme (Spec (CommRingCat.of F))} {k : ℕ}
    (E : Fin k → Type u) [∀ l, Field (E l)] [∀ l, NumberField (E l)]
    (w : Fin k → ℕ) (b : (∀ l, (E l)ˣ) → AdelicGroupPoints F G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (z : Z ⟶ G)
    (i : U ⟶ G) (j : V ⟶ G) (du : Measure (AdelicGroupPoints F U))
    (dv : Measure (AdelicGroupPoints F V)) (K : Set (AdelicGroupPoints F G)) (M : ℝ) : Prop :=
  (∀ g ∈ K, ∃ (v : NumberField.InfinitePlace F) (a : InfinitePlaceGroupPoints F V v)
    (b : InfinitePlaceGroupPoints F Z v) (c : InfinitePlaceGroupPoints F U v),
    atInfinitePlace F G v g = V.affinePointsTarget j (CommAlgCat.of F v.Completion) a *
      Z.affinePointsTarget z (CommAlgCat.of F v.Completion) b *
      U.affinePointsTarget i (CommAlgCat.of F v.Completion) c) ∧
  ∃ (r : Fin k → ℝ)
    (p : Global.FinitePlace F → ∀ l, Finset (Global.FinitePlace (E l)))
    (H : ∀ v, (PrimeBlock (p v) → ℕ) → ℝ) (m : Global.FinitePlace F → ℝ) (L : ℝ),
    (∀ l, r l ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ v v', v ≠ v' → ∀ l, Disjoint (p v l) (p v' l)) ∧
    (∃ B : ℕ, ∀ v, Fintype.card (PrimeBlock (p v)) ≤ B) ∧
    (∀ v, HasSum (fun e => H v e * shellMass (primeWeight (p v)) e) (m v)) ∧
    (∀ v, 0 < m v) ∧ HasProd m L ∧ L ≠ 0 ∧
    (∀ᶠ v in cofinite, (∀ e, 0 ≤ H v e) ∧ 1 ≤ H v 0 ∧
      ∀ a, primeWeight (p v) a ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ∧
        primeWeight (p v) a * (1 - H v (firstOrder a)) ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ^ 2) ∧
    (∀ (n : ℕ) (t : ∀ l, (E l)ˣ),
      (∫⁻ y, ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞))
        ((AdelicGroupPoints.map F V G j y)⁻¹ * b t * AdelicGroupPoints.map F U G i x * (ray F χ 1)⁻¹ ^ n) ∂du ∂dv).toReal =
      if ∀ l, mixedEmbedding (E l) (t l) ∈ Real.exp (w l) ^ n • closedBall (1 : mixedSpace (E l)) (r l)
      then (if inBox (fun l => (⊤ : Ideal (𝓞 (E l)))) t then
              ∏' v, H v (primeOrders (p v) t) else 0) /
            ∏ l, (Real.exp (w l) ^ n) ^ Module.finrank ℚ (E l)
      else 0) ∧
    M = (∏ l, r l ^ Module.finrank ℚ (E l) / unitBallCovolume (E l)) * L

/-- The mass calculation in fundamental-weight coordinates. Each unipotent
measure is scaled to give a rational fundamental domain mass one. -/
def QuasiSplitGaugeBoxesStatement : Prop :=
  ∀ {F L : Type u} [Field F] [NumberField F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {m : ℕ} (a : GaugeLevel G m) (h : IsSimplyConnected G), IsQuasiSplit G → a.ProductNormalized →
    ∀ (d : GaloisPinningData F L G) [Fintype d.rootIndex], IsMaximalTorus d.inclusion →
    (∀ σ : L ≃ₐ[F] L, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut) →
    let W := Langlands.RootDatum.fundamentalWeightBasis d.rootDatum d.base
      (d.corootSpan_eq_top_of_simplyConnected h)
    IntegralWeylVector.positiveRootSum d.rootDatum d.base = (2 : ℤ) • ∑ j, W j →
    ∀ (ν : cocharacterLattice d.torus) (k : ℕ) (E : ULift.{u} (Fin k) → IntermediateField F L)
      (e : (Σ i, E i →ₐ[F] L) ≃ d.base.support)
      (q : d.torus ≅ WeilGm.commGroupScheme (CommRingCat.of F) (∀ i, E i))
      (w : ULift.{u} (Fin k) → ℕ),
    let χ := CommGroupScheme.groupHom ν ≫ d.inclusion
    cocharacterLattice.baseChange (algebraBaseMap F L) d.torus ν =
      BasedBorelExponent.positiveCorootSum d.rootDatum d.base →
    (Dynamic.centralizer χ).IsRepresentedBy d.inclusion →
    (∀ i, 0 < w i) →
    (∀ j : Σ i, E i →ₐ[F] L, d.rootDatum.toLinearMap (W (e j))
      (cocharacterLattice.baseChange (algebraBaseMap F L) d.torus ν) = (w j.1 : ℤ)) →
    (∀ (σ : L ≃ₐ[F] L) (j : Σ i, E i →ₐ[F] L),
      characterLattice.galoisRepresentation F L d.torus σ (W (e j)) =
        W (e ⟨j.1, σ.toAlgHom.comp j.2⟩)) →
    (∀ (Y : Over (Spec (CommRingCat.of L)))
      (x : Y ⟶ ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj d.torus).X)
      (j : Σ i, E i →ₐ[F] L),
      Gm.pointsEquiv _ Y (x ≫ (CommGroupScheme.groupHom (W (e j))).hom.hom) =
        WeilGm.productEmbeddingPointsEquiv F L E Y
          (x ≫ (CommGroupScheme.groupHom
            ((CommGroupScheme.baseChange (algebraBaseMap F L)).map q.hom)).hom.hom) j) →
    ∀ {U V : GroupScheme (Spec (CommRingCat.of F))} (i : U ⟶ G) (j : V ⟶ G),
    (Dynamic.unipotent χ).IsRepresentedBy i →
    (Dynamic.unipotent (CommGroupScheme.groupHom
      (Gm.powerHom (Spec (CommRingCat.of F)) (-1)) ≫ χ)).IsRepresentedBy j →
    ∀ (du : Measure (AdelicGroupPoints F U)) (dv : Measure (AdelicGroupPoints F V)),
    du.IsHaarMeasure → (∃ S, IsFundamentalDomain (rationalSubgroup F U) S du ∧ du S = 1) →
    dv.IsHaarMeasure → (∃ T, IsFundamentalDomain (rationalSubgroup F V) T dv ∧ dv T = 1) →
    letI : ∀ l : Fin k, NumberField (E ⟨l⟩) := fun l => NumberField.of_module_finite F (E ⟨l⟩)
    let b := fun t => AdelicGroupPoints.map F d.torus.toGrp G d.inclusion
      (rational F d.torus.toGrp (weightTorusPoint E q t))
    ∃ K : Set (AdelicGroupPoints F G), IsCompact K ∧ a.m.map Subtype.val (frontier K) = 0 ∧
      0 < (a.m.map Subtype.val K).toReal ∧
      HasWeightBoxMass (fun l : Fin k => E ⟨l⟩) (fun l => w ⟨l⟩) b χ d.inclusion i j du dv K
        (a.m.map Subtype.val K).toReal

private theorem orbital_of_box [Smooth G.X.hom] [IsAffineHom G.X.hom]
    {Z : GroupScheme (Spec (CommRingCat.of F))} {k : ℕ}
    (E : Fin k → Type u) [∀ l, Field (E l)] [∀ l, NumberField (E l)]
    (w : Fin k → ℕ) (hw : ∀ l, 0 < w l) (β : (∀ l, (E l)ˣ) ≃ RationalGroupPoints F Z)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (z : Z ⟶ G)
    (i : U ⟶ G) (j : V ⟶ G) (hz : (Dynamic.centralizer χ).IsRepresentedBy z)
    (hi : (Dynamic.unipotent χ).IsRepresentedBy i)
    (hj : (Dynamic.unipotent (CommGroupScheme.groupHom
      (Gm.powerHom (Spec (CommRingCat.of F)) (-1)) ≫ χ)).IsRepresentedBy j)
    {du : Measure (AdelicGroupPoints F U)} {dv : Measure (AdelicGroupPoints F V)}
    {K : Set (AdelicGroupPoints F G)} {M : ℝ}
    (h : HasWeightBoxMass E w (fun t => AdelicGroupPoints.map F Z G z (rational F Z (β t)))
      χ z i j du dv K M) : HasGaugeOrbitalFormula χ i j du dv K M := by
  obtain ⟨hc, r, p, H, m, L, hr, hd, hb, hm, hp, hprod, hne, hgood, hI, hM⟩ := h
  obtain ⟨φ, hφ, he, hs⟩ := rationalTripleCell χ j z i hj hz hi
  let e := Equiv.prodCongr β (Equiv.refl (rationalSubgroup F V × rationalSubgroup F U))
  refine ⟨k, E, inferInstance, inferInstance, r, w, p, H, m, L,
    fun t => AdelicGroupPoints.map F Z G z (rational F Z (β t)), φ ∘ e, hr, hw, hd,
    hb, hm, hp, hprod, hne, hgood, hφ.comp e.injective, fun t y x => he (β t) y x,
    ?_, hI, hM⟩
  intro n g y x hg
  obtain ⟨v, hv⟩ := hc _ hg
  obtain ⟨a, ha⟩ := hs v n g y x hv
  exact ⟨e.symm a, by rw [Function.comp_apply, e.apply_symm_apply, ha]⟩

/-- Construct the rational cell and the two normalized subgroup measures.
The remaining input is the compact test calculation in weight coordinates. -/
theorem quasiSplitGaugeOrbit_of_boxes (hbase : QuasiSplitBasedCellStatement.{u})
    (hray : FundamentalWeightRayStatement.{u}) (hbox : QuasiSplitGaugeBoxesStatement.{u}) :
    QuasiSplitGaugeOrbitStatement.{u} := by
  intro F _ _ G m a h hqs ha
  let := a.reductive.isAffineHom
  let := a.reductive.smooth
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨L, _, _, _, _, d, hmax, hd, hB⟩ := hbase hqs
  let : Fintype d.rootIndex := Fintype.ofFinite _
  let := d.isReduced
  obtain ⟨hsum, ν, k, E, e, q, w, hν, hz, hw, he, hgal, hcoord⟩ := hray d h hd
  obtain ⟨P, j, hj, hgeom⟩ := hB ν (by
    rw [hν]
    intro α hα
    rw [← d.isRootDatum.2.1] at hα
    obtain ⟨b, rfl⟩ := hα
    rw [← d.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero d.rootDatum d.base b)
  let χ := CommGroupScheme.groupHom ν ≫ d.inclusion
  let χ' := CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of F)) (-1)) ≫ χ
  let i := Dynamic.Affine.unipotentHom χ
  let i' := Dynamic.Affine.unipotentHom χ'
  have hi := Dynamic.Affine.isRepresentedBy_unipotentHom χ
  have hi' := Dynamic.Affine.isRepresentedBy_unipotentHom χ'
  obtain ⟨du, S, hdu, hS, hs, hsc⟩ := normalized_unipotent hi
  obtain ⟨dv, T, hdv, hT, ht, htc⟩ := normalized_unipotent hi'
  obtain ⟨K, hc, hf, hp, hmass⟩ := hbox a h hqs ha d hmax hd hsum ν k E e q w
    hν hz hw he hgal hcoord i i' hi hi' du dv hdu ⟨S, hS, hs⟩ hdv ⟨T, hT, ht⟩
  refine ⟨P, _, _, χ, j, i, i', du, S, dv, T, K, hj, hgeom, hi,
    Dynamic.Affine.isClosedSubgroup_unipotentHom χ', hdu, hS, hs, hsc, hdv, hT, ht,
    htc, hc, hf, hp, ?_⟩
  let : ∀ l : Fin k, NumberField (E ⟨l⟩) := fun l => NumberField.of_module_finite F (E ⟨l⟩)
  exact orbital_of_box (fun l : Fin k => E ⟨l⟩) (fun l => w ⟨l⟩) (fun l => hw ⟨l⟩)
    (weightTorusPoint E q) χ d.inclusion i i' hz hi hi' hmass

end Langlands.Stabilization.TwistedElliptic
