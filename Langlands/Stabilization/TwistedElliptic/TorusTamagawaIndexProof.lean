import Langlands.Stabilization.TwistedElliptic.TorusTamagawaIndex
import Langlands.Stabilization.TwistedElliptic.TorusClassOrder
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.SimplyConnected.CommutativeDerivedCoverConstruction
import Langlands.GroupScheme.Derived.CommutativeTriviality

/-! # The central Tamagawa index formula for tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic CentralSequence CoeffComplex

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

namespace TorusClassOrder

variable {F : Type u} [Field F] [NumberField F]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- For a torus the order numerator is the first class cohomology order,
regardless of the chosen identity resolution. -/
theorem order (hT : IsTorus T.toGrp) {h : IsConnectedReductive T.toGrp} {t : ℝ}
    (ht : HasConnectedOrder h t) :
    t = (Nat.card (H1 (classAction T)) : ℝ) / Nat.card (ShaOne T.toGrp) := by
  have := h.smooth
  have := h.isAffineHom
  obtain ⟨R, rfl⟩ := ht
  have hd := R.coverG.isDerivedSubgroup
  have hc := R.coverG.isSimplyConnectedCover
  have hD : IsSimplyConnected R.DG := isSimplyConnected_trivial.of_iso hd.commSourceIsoTrivial
  have : IsIso R.πG := hD.central_isogeny_isIso R.CG R.πG
    hc.isSimplyConnected.isSemisimple hc.isCentralIsogeny
  have hr : IsClosedSubgroup R.r := by
    apply IsClosedSubgroup.of_comp R.maxT.2.1
    rw [R.r_spec]
    exact R.maxTsc.2.1.comp ((IsClosedSubgroup.of_iso (asIso R.πG)).comp hd.1)
  have := R.maxT.isIso_of_torus hT
  have : IsIso R.t.hom.hom := (Grp.forget _).map_isIso R.t
  have : IsIso R.t.hom.hom.left := (Over.forget _).map_isIso R.t.hom.hom
  have hp : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range R.r) R.t := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
    ext U x
    rw [mem_range_kernelι_iff]
    constructor
    · intro hx
      have hx' : x = 1 := (cancel_mono R.t.hom.hom).mp (by rw [hx, MonObj.one_comp])
      exact hx' ▸ Subgroup.one_mem _
    · intro hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      have he : R.r.hom.hom ≫ R.t.hom.hom = R.tsc.hom.hom ≫ R.πG.hom.hom ≫ R.dG.hom.hom :=
        congrArg (fun g => g.hom.hom) R.r_spec
      rw [Category.assoc, he, ← Category.assoc, ← Category.assoc]
      have hh : (y ≫ R.tsc.hom.hom ≫ R.πG.hom.hom) ≫ R.dG.hom.hom ∈
          (SubgroupFunctor.range R.dG).carrier U := SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
      rw [hd.2, derivedSubgroup_eq_bot_of_isCommMonObj, SubgroupFunctor.bot_carrier,
        Subgroup.mem_bot] at hh
      simpa only [Category.assoc] using hh
  have he : Nat.card R.AmbientClassH1 = Nat.card (H1 (classAction T)) :=
    quotient_card R.maxTsc.1 R.maxT.1 hT hr hp
  rw [he]

private theorem cancel_orders {x y z : ℝ} {a b c u v w d e l n : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (he : 0 < e)
    (ha : x = a / (u : ℝ)) (hb : y = b / (v : ℝ)) (hc : z = c / (w : ℝ))
    (hi : d * u * w = e * v * n) (ho : a * c = n * b * l) :
    0 < d ∧ x * z * e = y * l * d := by
  have aux {t : ℝ} {s q : ℕ} (ht : 0 < t) (h : t = s / (q : ℝ)) :
      (q : ℝ) ≠ 0 ∧ t * q = s := by
    have hq : (q : ℝ) ≠ 0 := by
      intro hq
      rw [h, hq, div_zero] at ht
      exact lt_irrefl _ ht
    exact ⟨hq, (eq_div_iff hq).mp h⟩
  obtain ⟨hu, ha'⟩ := aux hx ha
  obtain ⟨_, hb'⟩ := aux hy hb
  obtain ⟨hw, hc'⟩ := aux hz hc
  have hi' : (d : ℝ) * u * w = e * (v : ℝ) * n := by exact_mod_cast hi
  have ho' : (a : ℝ) * c = n * (b : ℝ) * l := by exact_mod_cast ho
  have eq : x * z * e = y * l * d := by
    apply mul_right_cancel₀ (mul_ne_zero hu hw)
    calc
      _ = (x * u) * (z * w) * e := by ring
      _ = n * (y * v) * l * e := by rw [ha', hc', ho', hb']
      _ = y * l * (e * v * n) := by ring
      _ = _ := by rw [← hi']; ring
  refine ⟨Nat.pos_of_ne_zero ?_, eq⟩
  intro hd
  rw [hd, Nat.cast_zero, mul_zero] at eq
  exact (ne_of_gt (show 0 < x * z * e by positivity)) eq

end TorusClassOrder

theorem torusTamagawaIndex : TorusTamagawaIndexStatement.{u} := by
  intro F _ _ B H K k π hK hB hH h hk hb hh x y z hx hy hz ha hb' hc
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := B, comm := hB.isCommMonObj }
  let U : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := H, comm := hH.isCommMonObj }
  obtain ⟨hl, he, _⟩ := centralRationalIndices k π h hk hb hh
  have hi := torusFixedClassIndex (B := T) (H := U) k π hK hB hH h
  have ho := (TorusClassOrder.card (B := T) (H := U) hK hB hH h hl).2
  exact ⟨hl, he, TorusClassOrder.cancel_orders hx hy hz he
    (TorusClassOrder.order K hK ha) (TorusClassOrder.order T hB hb')
    (TorusClassOrder.order U hH hc) hi ho⟩

end Langlands.Stabilization.TwistedElliptic
