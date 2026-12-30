import Langlands.Stabilization.TwistedElliptic.SpecialProjectionReduction
import Langlands.Analysis.Local.ProjectionFiberTest
import Langlands.Stabilization.TwistedElliptic.InnerTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerStabilizerClosedProof
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Simultaneous Weil formulas from rational box comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity QuotientIntegration

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r y : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D} {x : WidePoints P.H} {z : WidePoints Q.H}

namespace Enlargement.Inner

/-- Transport specifies the constant for every box test once the common
scalar in the density theorem is known to exist. -/
theorem IsTransport.all_limits (hd : InnerTransportDensityStatement.{u})
    (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q) (hx : P.Admissible D x)
    {m : Measure (Y.stabilizer x)} (hm : Y.IsTransport x m) :
    ∃ di : AdelicMeasure P.I, IsConnectedTamagawa di ∧
      ∀ t : Y.TransportTest x, t.HasLimit m di t.factor := by
  obtain ⟨hm, -, di, n, ρ, τ, s, e, U, V, a, hdi, hρ, he, ha, ⟨C, hc, hC⟩, hu⟩ := hm
  let u : Y.TransportTest x := ⟨n, ρ, τ, s, e, U, V, a, hρ, he, ha⟩
  have hu' : u.HasLimit m di u.factor := hu
  have hhaar : di.IsHaarMeasure := by
    obtain ⟨_, _, h, -⟩ := hdi
    exact h.1
  obtain ⟨c, -, hlim⟩ := hd hG D P hq Y x hx m di hm hhaar
  have hcu := tendsto_nhds_unique (hlim u C hc hC) (hu' C hc hC)
  have hc1 : c = 1 := mul_right_cancel₀ u.factor_pos.ne' (hcu.trans (one_mul _).symm)
  refine ⟨di, hdi, fun t => ?_⟩
  simpa only [hc1, one_mul] using hlim t

namespace TransportTest

/-- The box in the ambient group of the transported stabilizer. -/
def innerBox (t : Y.TransportTest x) (C : Set (outside (Y.stabilizer x) t.s)) (r : ℝ) :=
  box t.s (Subtype.val '' C) t.U r

/-- The mass in the denominator of the transport test. -/
def rationalMass (t : Y.TransportTest x) (di : AdelicMeasure P.I)
    (C : Set (outside (Y.stabilizer x) t.s)) (r : ℝ) : ℝ :=
  ((di.map (AdelicGroupPoints.map F P.I P.H P.i))
    (box t.s (Subtype.val '' (t.e '' C)) t.V r)).toReal

end TransportTest
end Enlargement.Inner

/-- The connected central quotient formula, including measurable averages
extended by zero outside the adelic image. -/
def ConnectedFiberAverageStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {B H : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))} (k : K.toGrp ⟶ B) (π : B ⟶ H),
    IsTorus K.toGrp → IsClosedSubgroup k → SubgroupFunctor.range k ≤ center B →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range k) π →
    ∀ (dk : AdelicMeasure K.toGrp) (db : AdelicMeasure B) (dh : AdelicMeasure H),
    IsConnectedTamagawa dk → IsConnectedTamagawa db → IsConnectedTamagawa dh →
    let i := (AdelicGroupPoints.map F K.toGrp B k).toMonoidHom
    let p := (AdelicGroupPoints.map F B H π).toMonoidHom
    (∀ a, p (i a) = 1) ∧ ∀ f, Measurable f → ∃ A, FiberAverage i p dk f A ∧
      (∫⁻ y, A y ∂dh) = ∫⁻ x, f x ∂db

/-- Compatibility of test boxes with a central quotient. The only masses
in the limit come from the rational models and the common torus. -/
def SpecialProjectionBoxStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R)
    {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
    (Q : Enlargement N S) (y : Geom L.group) (hy : D.Identifies q r y)
    (Y : P.Inner D) (Z : Q.Inner D) (f : Enlargement.InnerProjection Y Z)
    (a : P.Space D) (b : Q.Space D) (h : Enlargement.Related D P Q y a b)
    (x : WidePoints P.H) (z : WidePoints Q.H)
    (hx : Quotient.mk _ x = a.val) (hz : Quotient.mk _ z = b.val),
    ∃ (K : CommGroupScheme (Spec (CommRingCat.of F))) (k : K.toGrp ⟶ Y.B),
    IsTorus K.toGrp ∧ IsClosedSubgroup k ∧ SubgroupFunctor.range k ≤ center Y.B ∧
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range k) f.hom ∧
    ∀ (dk : AdelicMeasure K.toGrp) (di : AdelicMeasure P.I) (di' : AdelicMeasure Q.I),
    IsConnectedTamagawa dk → IsConnectedTamagawa di → IsConnectedTamagawa di' →
    ∃ (t : Y.TransportTest x) (v : Z.TransportTest z)
      (C : Set (outside (Y.stabilizer x) t.s)) (E : Set (outside (Z.stabilizer z) v.s))
      (w : ℝ → ℝ≥0∞),
      IsCompact C ∧ C ∈ 𝓝 1 ∧ IsCompact E ∧ E ∈ 𝓝 1 ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), (f.projection hy h hx hz).FiberTest
        (AdelicGroupPoints.map F K.toGrp Y.B k).toMonoidHom dk (t.innerBox C r)
        (v.innerBox E r) (w r)) ∧
      Tendsto (fun r => (w r).toReal * v.rationalMass di' E r / t.rationalMass di C r)
        (𝓝[>] 0) (𝓝 (t.factor / v.factor))

private theorem cancel_box_limits {n d n' d' w : ℝ → ℝ} {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : Tendsto (fun r => n r / d r) (𝓝[>] 0) (𝓝 a))
    (h' : Tendsto (fun r => n' r / d' r) (𝓝[>] 0) (𝓝 b))
    (hw : Tendsto (fun r => w r * d' r / d r) (𝓝[>] 0) (𝓝 (a / b))) :
    Tendsto (fun r => w r * n' r / n r) (𝓝[>] 0) (𝓝 1) := by
  have hl := (h'.div h ha).mul hw
  rw [show b / a * (a / b) = 1 by field_simp] at hl
  refine hl.congr' ?_
  filter_upwards [h.eventually_ne ha, h'.eventually_ne hb] with r hr hr'
  obtain ⟨hn, hd⟩ := div_ne_zero_iff.mp hr
  obtain ⟨-, hd'⟩ := div_ne_zero_iff.mp hr'
  simp only [Pi.div_apply]
  field_simp

/-- The rational mass ratio determines the normalization of the subgroup
formula relative to the connected ambient formula. -/
theorem specialProjectionKernel_of_boxes (hc : ConnectedTamagawaStatement.{u})
    (hd : InnerTransportDensityStatement.{u}) (ha : ConnectedFiberAverageStatement.{u})
    (hb : SpecialProjectionBoxStatement.{u}) : SpecialProjectionKernelStatement.{u} := by
  intro F _ _ G hG θ L D q M R P r N S Q y hy Y Z f a b h x z hx hz db db' m m' hdb hdb' hm hm'
  obtain ⟨A, B, hA, hB, hq, hr, -⟩ := hy.2
  obtain ⟨di, hdi, ht⟩ := hm.all_limits hd hG ⟨A, hA, hq⟩ (a.2 x hx)
  obtain ⟨di', hdi', hv⟩ := hm'.all_limits hd hG ⟨B, hB, hr⟩ (b.2 z hz)
  obtain ⟨K, k, hK, hk, hcen, hπ, hb⟩ := hb hG D P Q y hy Y Z f a b h x z hx hz
  have hred := hK.isConnectedReductive_of_fieldSplitting
  obtain ⟨dk, hdk, -⟩ := (hc hred).2.2.2
  obtain ⟨hker, hav⟩ := ha k f.hom hK hk hcen hπ dk db db' hdk hdb hdb'
  obtain ⟨t, v, C, E, w, hcC, hC, hcE, hE, htest, hlim⟩ := hb dk di di' hdk hdi hdi'
  have := Y.reductive.isAffineHom
  have := Z.reductive.isAffineHom
  have := hred.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  have : IsAffine K.toGrp.X.left := isAffine_of_isAffineHom K.toGrp.X.hom
  have := Y.reductive.smooth
  have := Z.reductive.smooth
  have := hred.smooth
  have := AdelicGroupPoints.secondCountableTopology F Y.B
  have := AdelicGroupPoints.secondCountableTopology F Z.B
  have := AdelicGroupPoints.secondCountableTopology F K.toGrp
  have hS := innerStabilizerClosed D P Y x
  have hT := innerStabilizerClosed D Q Z z
  have : LocallyCompactSpace (Y.stabilizer x) := hS.locallyCompactSpace
  have : LocallyCompactSpace (Z.stabilizer z) := hT.locallyCompactSpace
  have : SecondCountableTopology (Y.stabilizer x) :=
    hS.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : SecondCountableTopology (Z.stabilizer z) :=
    hT.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : m.IsHaarMeasure := hm.1
  have : m.IsMulRightInvariant := hm.2.1
  have : m'.IsHaarMeasure := hm'.1
  have : m'.IsMulRightInvariant := hm'.2.1
  have : m'.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant m'
  obtain ⟨_, _, hcov, -⟩ := hdk
  have : dk.IsHaarMeasure := hcov.1
  have : dk.IsMulRightInvariant := by
    have : (Measure.haar : AdelicMeasure K.toGrp).IsMulRightInvariant :=
      Global.AdelicGroupPoints.adelicHaarUnimodularity.2 F K.toGrp hred
    rw [Measure.isMulLeftInvariant_eq_smul dk (Measure.haar : AdelicMeasure K.toGrp)]
    infer_instance
  have : dk.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant dk
  refine (f.projection hy h hx hz).sameKernel_of_fiberTest
    (AdelicGroupPoints.map F K.toGrp Y.B k).toMonoidHom
    (AdelicGroupPoints.map F K.toGrp Y.B k).continuous hker hav
    (s := t.innerBox C) (t := v.innerBox E) (b := w) htest ?_
  simp only [ENNReal.toReal_mul]
  exact cancel_box_limits
    (n := fun r => ((m.map Subtype.val) (t.innerBox C r)).toReal)
    (n' := fun r => ((m'.map Subtype.val) (v.innerBox E r)).toReal)
    (d := t.rationalMass di C) (d' := v.rationalMass di' E) (w := fun r => (w r).toReal)
    t.factor_pos.ne' v.factor_pos.ne' (ht t C hcC hC) (hv v E hcE hE) hlim

end Langlands.Stabilization.TwistedElliptic
