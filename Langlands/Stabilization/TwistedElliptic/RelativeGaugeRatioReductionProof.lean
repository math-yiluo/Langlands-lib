import Langlands.Stabilization.TwistedElliptic.RelativeGaugeRatioReduction
import Langlands.Stabilization.TwistedElliptic.RelativeGaugeCharacters
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof
import Langlands.Stabilization.TwistedElliptic.RationalGaugeRectangle
import Langlands.GroupScheme.IntegralLinearEmbedding.ClosedEmbedding
import Mathlib.Order.Filter.Germ.Basic

/-! # The relative Tamagawa comparison via a z-extension -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity Geometry.Building.Kottwitz

namespace TraceDensity.RelativeGauge

variable {F : Type u} [Field F] [NumberField F]
  {A B H C D : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}
  {d e : ℕ}

/-- The two coordinates retain dimension and eventual logarithmic volume. -/
abbrev Values (F : Type u) [Field F] [NumberField F] :=
  ℝ × Germ (atTop : Filter (Finset (Place F))) ℝ

def value (a : GaugeLevel A d) (v : ℝ) : Values F := (d, a.logFactor v)

/-- A representative with its connected order as strip covolume. -/
def Represents (A : GroupScheme (Spec (CommRingCat.of F))) (x : Values F) : Prop :=
  ∃ (d : ℕ) (a : GaugeLevel A d) (v : ℝ) (m : AdelicMeasure A),
    IsCovolume m v ∧ HasConnectedOrder a.reductive v ∧ x = value a v

theorem levelExists (hA : IsConnectedReductive A) : ∃ d, Nonempty (GaugeLevel A d) := by
  have := hA.smooth
  have := hA.isAffineHom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  obtain ⟨n, ρ, hρ⟩ := IntegralLinearEmbedding.exists_isClosedSubgroup_of_pid F A
    inferInstance inferInstance inferInstance
  let basis := Module.finBasis F (Additive (lieKernel A F))
  obtain ⟨a, _, _⟩ := exists_gaugeLevel hA zero_lt_one ρ hρ basis
  exact ⟨_, ⟨a⟩⟩

theorem representsExists (hA : IsConnectedReductive A) : ∃ x, Represents A x := by
  obtain ⟨d, ⟨a⟩⟩ := levelExists hA
  obtain ⟨m, ⟨_, v, hm, hv⟩, _⟩ := (connectedTamagawa hA).2.2.2
  exact ⟨_, d, a, v, m, hm, hv, rfl⟩

theorem representsGiven (a : GaugeLevel A d) {v : ℝ} (hv : 0 < v)
    (ho : HasConnectedOrder a.reductive v) : Represents A (value a v) := by
  obtain ⟨m, hm, _⟩ := connected_existsUnique_isCovolume a.reductive hv
  exact ⟨_, a, v, m, hm, ho, rfl⟩

/-- A single choice on tori, extended arbitrarily to the other commutative groups. -/
theorem torusValues (F : Type u) [Field F] [NumberField F] :
    ∃ w : CommGroupScheme (Spec (CommRingCat.of F)) → Values F,
      ∀ T, IsTorus T.toGrp → Represents T.toGrp (w T) := by
  classical
  have h (T : CommGroupScheme (Spec (CommRingCat.of F))) :
      ∃ x, IsTorus T.toGrp → Represents T.toGrp x := by
    by_cases ht : IsTorus T.toGrp
    · obtain ⟨x, hx⟩ := representsExists ht.isConnectedReductive_of_fieldSplitting
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  exact ⟨fun T => (h T).choose, fun T => (h T).choose_spec⟩

theorem valueAdd {K : GroupScheme (Spec (CommRingCat.of F))} {k b h : ℕ}
    (l : GaugeLevel K k) (m : GaugeLevel B b) (n : GaugeLevel H h) (x y z : ℝ)
    (he : b = k + h ∧ ∀ᶠ s in atTop, m.logFactor y s = l.logFactor x s + n.logFactor z s) :
    value m y = value l x + value n z := by
  apply Prod.ext
  · change (b : ℝ) = (k : ℝ) + (h : ℝ)
    exact_mod_cast he.1
  · let L := (atTop : Filter (Finset (Place F)))
    change (m.logFactor y : Germ L ℝ) = ((l.logFactor x + n.logFactor z : Finset (Place F) → ℝ) : Germ L ℝ)
    exact Germ.coe_eq.mpr he.2

/-- Central integration supplies additivity for every choice of representatives. -/
theorem centralAdd (hcent : CentralTamagawaIntegrationStatement.{u})
    (hq : GaugeQuotientStatement.{u}) (i : K.toGrp ⟶ B) (p : B ⟶ H) (hK : IsTorus K.toGrp)
    (hi : CentralSequence i p) {x y z : Values F}
    (hx : Represents K.toGrp x) (hy : Represents B y) (hz : Represents H z) : y = x + z := by
  obtain ⟨_, l, u, dk, hk, hku, rfl⟩ := hx
  obtain ⟨_, m, v, db, hb, hbv, rfl⟩ := hy
  obtain ⟨_, n, w, dh, hh, hhw, rfl⟩ := hz
  have h := hcent i p hK hi dk db dh ⟨_, u, hk, hku⟩ ⟨_, v, hb, hbv⟩ ⟨_, w, hh, hhw⟩
  exact valueAdd l m n u v w (hq i p hi.1 hi.2.2 dk db dh u v w hk hb hh h l m n)

/-- The derived term uses covolume one, leaving its volume explicit. -/
theorem derivedAdd (hcoc : CocenterIntegrationStatement.{u}) (hq : GaugeQuotientStatement.{u})
    {i : C ⟶ B} (hi : IsDerivedSubgroup i) (hC : IsSimplyConnected C) (t : Cocenter F B)
    (c : GaugeLevel C e) {y z : Values F} (hy : Represents B y) (hz : Represents t.torus.toGrp z) :
    y = value c 1 + z := by
  obtain ⟨_, m, v, db, hb, hbv, rfl⟩ := hy
  obtain ⟨_, n, w, dh, hh, hhw, rfl⟩ := hz
  obtain ⟨dc, hdc, _⟩ := connected_existsUnique_isCovolume c.reductive zero_lt_one
  have ht : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) t.quotient := by
    rw [hi.2]
    exact t.isQuotient
  have h := hcoc i t.quotient hi hC t.isTorus ht dc db dh hdc ⟨_, v, hb, hbv⟩ ⟨_, w, hh, hhw⟩
  exact valueAdd c m n 1 v w (hq i t.quotient hi.1 ht dc db dh 1 v w hdc hb hh h c m n)

/-- Subtracting the two quotient formulas leaves one fixed torus contribution. -/
theorem compareCover (htor : TorusAdditiveInvariantStatement.{u})
    (hcent : CentralTamagawaIntegrationStatement.{u}) (hcoc : CocenterIntegrationStatement.{u})
    (hq : GaugeQuotientStatement.{u}) (w : CommGroupScheme (Spec (CommRingCat.of F)) → Values F)
    (hw : ∀ T, IsTorus T.toGrp → Represents T.toGrp (w T))
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (hU : IsTorus U.toGrp)
    (hu : SameCharacters U.toGrp A) {x : Values F} (hx : Represents A x) :
    ∃ (C : GroupScheme (Spec (CommRingCat.of F))) (e : ℕ) (c : GaugeLevel C e),
      CoversDerived C A ∧ x = value c 1 + w U := by
  have hA : IsConnectedReductive A := by
    obtain ⟨_, a, _⟩ := hx
    exact a.reductive
  obtain ⟨z⟩ := zExtensionExistence F A hA
  obtain ⟨C, i, hi, hC⟩ := z.isZExtension.derived_simplyConnected
  obtain ⟨e, ⟨c⟩⟩ := levelExists hC.isSemisimple.isConnectedReductive
  refine ⟨C, e, c, coversDerived z hi hC, ?_⟩
  obtain ⟨t⟩ := nonempty_cocenter F z.H z.isZExtension.source_reductive
  obtain ⟨y, hy⟩ := representsExists z.isZExtension.source_reductive
  have hz := z.isZExtension.induced.isTorus
  have hcentral : CentralSequence z.i z.p :=
    ⟨z.isZExtension.closed, (isCentral_iff_range_le_center z.i).mp z.isZExtension.central,
      z.isZExtension.quotient⟩
  have h₁ := centralAdd hcent hq z.i z.p hz hcentral (hw z.Z hz) hy hx
  have h₂ := derivedAdd hcoc hq hi hC t c hy (hw t.torus t.isTorus)
  have h₃ : w t.torus = w z.Z + w U := by
    refine torusDifference htor w ?_ z t U hU hu
    intro K B H j p hK hB hH hj hp
    have hj' : IsCentral j := fun _ _ _ _ _ => Commute.all _ _
    exact centralAdd hcent hq j p hK ⟨hj, (isCentral_iff_range_le_center j).mp hj', hp⟩
      (hw K hK) (hw B hB) (hw H hH)
  rw [h₃, add_left_comm] at h₂
  exact add_left_cancel (h₁.symm.trans h₂)

/-- Equality after cross multiplication forces the dimensions of the two covers to agree. -/
theorem coverDimensions {e' : ℕ} (a : GaugeLevel A d) (b : GaugeLevel B d)
    (c : GaugeLevel C e) (f : GaugeLevel D e') {v w : ℝ}
    (h : value a v + value f 1 = value b w + value c 1) : e' = e := by
  have h' := congrArg Prod.fst h
  change (d : ℝ) + (e' : ℝ) = (d : ℝ) + (e : ℝ) at h'
  exact_mod_cast add_left_cancel h'

/-- The second coordinate gives eventual equality of the positive volume ratio. -/
theorem ratioEventually (a : GaugeLevel A d) (b : GaugeLevel B d)
    (c : GaugeLevel C e) (f : GaugeLevel D e) {v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (h : value a v + value f 1 = value b w + value c 1) :
    ∀ᶠ s in atTop, (a.volume s / b.volume s) / (c.volume s / f.volume s) = v / w := by
  have h' := congrArg Prod.snd h
  let L := (atTop : Filter (Finset (Place F)))
  change ((a.logFactor v + f.logFactor 1 : Finset (Place F) → ℝ) : Germ L ℝ) =
    ((b.logFactor w + c.logFactor 1 : Finset (Place F) → ℝ) : Germ L ℝ) at h'
  filter_upwards [Germ.coe_eq.mp h'] with s hs
  have ha := a.volume_pos s
  have hb := b.volume_pos s
  have hc := c.volume_pos s
  have hf := f.volume_pos s
  apply Real.log_injOn_pos (div_pos (div_pos ha hb) (div_pos hc hf)) (div_pos hv hw)
  rw [Real.log_div (div_pos ha hb).ne' (div_pos hc hf).ne', Real.log_div ha.ne' hb.ne',
    Real.log_div hc.ne' hf.ne', Real.log_div hv.ne' hw.ne']
  simp only [Pi.add_apply, GaugeLevel.logFactor] at hs
  linarith only [hs]

end TraceDensity.RelativeGauge

open TraceDensity.RelativeGauge

/-- Two z-extensions reduce the relative comparison to torus additivity and integration. -/
theorem relativeGaugeRatioReduction : RelativeGaugeRatioReductionStatement.{u} := by
  intro htor hcent hcoc hq F _ _ A B d a b hab v w hv hw ho hp
  obtain ⟨t⟩ := nonempty_cocenter F A a.reductive
  obtain ⟨W, hW⟩ := torusValues F
  have ht := cocenterCharacters a.reductive t
  obtain ⟨C, e, c, hC, hc⟩ := compareCover htor hcent hcoc hq W hW t.torus t.isTorus ht
    (representsGiven a hv ho)
  obtain ⟨D, e', f, hD, hf⟩ := compareCover htor hcent hcoc hq W hW t.torus t.isTorus
    (sameCharactersTrans ht hab) (representsGiven b hw hp)
  have heq : value a v + value f 1 = value b w + value c 1 := by rw [hc, hf]; abel
  have he := coverDimensions a b c f heq
  subst e'
  refine ⟨C, D, e, c, f, hC, hD, ?_⟩
  exact tendsto_const_nhds.congr' ((ratioEventually a b c f hv hw heq).mono
    (fun _ h => h.symm))

end Langlands.Stabilization.TwistedElliptic
