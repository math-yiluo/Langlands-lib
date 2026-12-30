import Langlands.Stabilization.TwistedElliptic.EndoscopicIndexReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicRootsSystems
import Langlands.Stabilization.TwistedElliptic.WeylComparisonPoints
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylFaithful
import Langlands.Stabilization.TwistedElliptic.AlignmentReduction
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.Stabilization.TwistedElliptic.SpecialTorusProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionReduction
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof
import Langlands.Stabilization.TwistedElliptic.SpecialIndexReductionProof
import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison

/-! # Comparing the generating reflections of two stable centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace EndoscopicTorus

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {T : EndoscopicTorus L}

open Classical in
/-- Labesse's sign test for roots of the twisted centralizer. -/
def OrbitRoot.active (a : T.OrbitRoot) (c : T.Target) : Prop :=
  GeometricRoot.value a.normRoot c = if a.toRoot.Long then -1 else 1

/-- Reflections obtained from the twisted centralizer root test. -/
def signedReflections (T : EndoscopicTorus L) (c : T.Target) : Set (MulAut T.Target) :=
  {r | ∃ a : T.OrbitRoot, a.active c ∧ T.Reflects a.endoPair r}

/-- Endoscopic reflections whose root takes the value one. -/
def markedReflections (T : EndoscopicTorus L) (κ : T.DualPoint) (c : T.Target) :
    Set (MulAut T.Target) :=
  {r | ∃ p ∈ {p ∈ T.endoPairs κ | GeometricRoot.value p.1 c = 1}, GeometricRoot.Reflects p r}

variable [CharZero F]

private theorem adjacent (d : T.Geom) (i : d.J) (hi : d.twist.S i = 1) (n : ℕ) :
    let a := d.orbitOf i
    let b := d.orbitOf ((d.twist.σ ^ n) (d.twist.c i))
    b.toRoot.Long ∧ a.normRoot = b.normRoot ∧ a.normCoroot = b.normCoroot ∧
      a.endoPair.1 ≫ a.endoPair.2 = b.endoPair.1 ≫ b.endoPair.2 := by
  let j := (d.twist.σ ^ n) (d.twist.c i)
  have hN : (d.normsOf i).1 = (d.normsOf j).1 := by
    apply T.norm_comp_injective
    dsimp only
    rw [d.norm_normsOf, d.norm_normsOf, show j = (d.twist.σ ^ n) (d.twist.c i) from rfl, d.twist.N_pow, d.twist.N_c i hi]
  have hC : (d.normsOf i).2 = (d.normsOf j).2 := by
    apply toTorusX_injective
    rw [d.toTorusX_normsOf, d.toTorusX_normsOf, show j = (d.twist.σ ^ n) (d.twist.c i) from rfl, d.twist.Nc_pow,
      d.twist.Nc_c i hi]
  have hπ : ∀ y, toCoinvX (T := T) (d.twist.θ' y) = toCoinvX (T := T) y := by
    intro y
    change (y ≫ geomTorusMap T.twistT.hom) ≫ geomTorusMap T.norm = y ≫ geomTorusMap T.norm
    rw [Category.assoc, ← geomTorusMap_comp, T.twist_norm]
  have hproj : toCoinvX (T := T) (d.P.coroot j) = (2 : ℤ) • toCoinvX (T := T) (d.P.coroot i) := by
    unfold j
    rw [d.twist.coroot_pow, d.twist.map_pow_θ' _ hπ, d.twist.coroot_c i hi, map_add,
      d.twist.coroot_pow, d.twist.map_pow_θ' _ hπ, two_smul]
  refine ⟨?_, hN, hC, ?_⟩
  · rw [d.long_iff, d.idx_orbitOf]
    exact ⟨i, hi, n, rfl⟩
  · have h2 : d.twist.scale i = 2 := ite_eq_left hi
    have h1 : d.twist.scale j = 1 := by
      unfold j
      rw [d.twist.scale_pow, RootOrbit.Twist.scale, d.twist.S_c i hi, ite_eq_right (by decide)]
    change (d.orbitOf i).endoPair.1 ≫ (d.orbitOf i).endoPair.2 =
      (d.orbitOf j).endoPair.1 ≫ (d.orbitOf j).endoPair.2
    rw [d.endoPair_orbitOf, d.endoPair_orbitOf, h1, h2, one_smul]
    dsimp only
    rw [hproj, hN, Preadditive.zsmul_comp, Preadditive.comp_zsmul]

private theorem partner (a : T.OrbitRoot) (h : a.toRoot.Short ∨ a.toRoot.Long) :
    ∃ b : T.OrbitRoot, (a.toRoot.Short → b.toRoot.Long) ∧ (a.toRoot.Long → b.toRoot.Short) ∧
      a.normRoot = b.normRoot ∧ a.normCoroot = b.normCoroot ∧
      a.endoPair.1 ≫ a.endoPair.2 = b.endoPair.1 ≫ b.endoPair.2 := by
  obtain ⟨d⟩ := T.nonempty_geom
  have := d.reduced
  let i := d.idx a.toRoot
  have ei : d.orbitOf i = a := d.orbitOf_idx a
  rcases h with hs | hl
  · have hi := (d.short_iff _).mp hs
    obtain ⟨hb, hr, hc, he⟩ := adjacent d i hi 0
    rw [ei] at hr hc he
    exact ⟨_, fun _ => hb, fun hl => (d.twist.not_long_of_S hi ((d.long_iff _).mp hl)).elim, hr, hc, he⟩
  · obtain ⟨k, hk, n, hn⟩ := (d.long_iff _).mp hl
    obtain ⟨_, hr, hc, he⟩ := adjacent d k hk n
    rw [hn, d.orbitOf_idx] at hr hc he
    refine ⟨d.orbitOf k, ?_, fun _ => (d.short_orbitOf k).mpr hk, hr.symm, hc.symm, he.symm⟩
    exact fun hs => (d.twist.not_long_of_S ((d.short_iff _).mp hs) ((d.long_iff _).mp hl)).elim

private theorem sign_of_square {K : Type*} [Field K] {z : Kˣ} (h : z * z = 1) :
    z = 1 ∨ z = -1 := by
  have he : (z : K) * z = 1 := congrArg Units.val h
  exact (mul_self_eq_one_iff.mp he).imp Units.ext Units.ext

omit [CharZero F] in
private theorem even_eval (a : T.OrbitRoot) (hs : a.toRoot.Short) (c : T.Target) :
    GeometricRoot.value a.endoPair.1 c =
      GeometricRoot.value a.normRoot c * GeometricRoot.value a.normRoot c := by
  change GeometricRoot.value (a.toRoot.scale • a.normRoot) c = _
  rw [Root.scale, ite_eq_left hs, two_smul, ev_add]

omit [CharZero F] in
private theorem odd_eval (a : T.OrbitRoot) (hs : ¬a.toRoot.Short) (c : T.Target) :
    GeometricRoot.value a.endoPair.1 c = GeometricRoot.value a.normRoot c := by
  change GeometricRoot.value (a.toRoot.scale • a.normRoot) c = _
  rw [Root.scale, ite_eq_right hs, one_smul]

omit [CharZero F] in
private theorem reflects_of_comp {a b : T.OrbitRoot} {r : MulAut T.Target}
    (he : a.endoPair.1 ≫ a.endoPair.2 = b.endoPair.1 ≫ b.endoPair.2)
    (hr : T.Reflects a.endoPair r) : T.Reflects b.endoPair r := by
  intro t
  rw [← he, hr t]

/-- The character kills the coroot of every active restricted root. Under this
hypothesis the two tests give exactly the same reflections, even on nonreduced lines. -/
theorem signedReflections_eq_marked (hO : T.OrbitProperties) (κ : T.DualPoint) (c : T.Target)
    (hk : ∀ a : T.OrbitRoot, a.active c → κ.val (ofAdd a.prePair.2) = 1) :
    T.signedReflections c = T.markedReflections κ c := by
  classical
  have disj (a : T.OrbitRoot) := (hO.2.1 a.toRoot).2.1
  ext r
  constructor
  · rintro ⟨a, ha, hr⟩
    have hv := hk a ha
    change κ.val (ofAdd (a.toRoot.scale • a.normCoroot)) = 1 at hv
    unfold OrbitRoot.active at ha
    by_cases hs : a.toRoot.Short
    · have hn : ¬ a.toRoot.Long := fun h => disj a ⟨hs, h⟩
      rw [ite_eq_right hn] at ha
      rw [Root.scale, ite_eq_left hs, two_smul] at hv
      change κ.val (ofAdd a.normCoroot * ofAdd a.normCoroot) = 1 at hv
      rw [map_mul] at hv
      rcases sign_of_square hv with h | h
      · refine ⟨_, ⟨⟨a, ?_, rfl⟩, ?_⟩, hr⟩
        · rw [Root.sign, ite_eq_right hn]
          exact h
        · rw [even_eval a hs, ha, one_mul]
      · obtain ⟨b, hb, _, hnrm, hc, he⟩ := partner a (.inl hs)
        have hl := hb hs
        refine ⟨_, ⟨⟨b, ?_, rfl⟩, ?_⟩, reflects_of_comp he hr⟩
        · rw [Root.sign, ite_eq_left hl, OrbitRoot.value, ← hc]
          exact h
        · rw [odd_eval b (fun s => disj b ⟨s, hl⟩), ← hnrm, ha]
    · rw [Root.scale, ite_eq_right hs, one_smul] at hv
      by_cases hl : a.toRoot.Long
      · rw [ite_eq_left hl] at ha
        obtain ⟨b, _, hb, hnrm, hc, he⟩ := partner a (.inr hl)
        have hsb := hb hl
        refine ⟨_, ⟨⟨b, ?_, rfl⟩, ?_⟩, reflects_of_comp he hr⟩
        · rw [Root.sign, ite_eq_right (fun l => disj b ⟨hsb, l⟩), OrbitRoot.value, ← hc]
          exact hv
        · rw [even_eval b hsb, ← hnrm, ha, neg_mul_neg, one_mul]
      · refine ⟨_, ⟨⟨a, ?_, rfl⟩, ?_⟩, hr⟩
        · rw [Root.sign, ite_eq_right hl]
          exact hv
        · rw [odd_eval a hs, ha, ite_eq_right hl]
  · rintro ⟨_, ⟨⟨a, _, rfl⟩, ha⟩, hr⟩
    by_cases hs : a.toRoot.Short
    · rw [even_eval a hs] at ha
      rcases sign_of_square ha with h | h
      · refine ⟨a, ?_, hr⟩
        rw [OrbitRoot.active, ite_eq_right (fun l => disj a ⟨hs, l⟩), h]
      · obtain ⟨b, hb, _, hnrm, _, he⟩ := partner a (.inl hs)
        refine ⟨b, ?_, reflects_of_comp he hr⟩
        rw [OrbitRoot.active, ite_eq_left (hb hs), ← hnrm, h]
    · rw [odd_eval a hs] at ha
      by_cases hl : a.toRoot.Long
      · obtain ⟨b, _, hb, hnrm, _, he⟩ := partner a (.inr hl)
        refine ⟨b, ?_, reflects_of_comp he hr⟩
        rw [OrbitRoot.active, ite_eq_right (fun l => disj b ⟨hb hl, l⟩), ← hnrm, ha]
      · refine ⟨a, ?_, hr⟩
        rw [OrbitRoot.active, ite_eq_right hl, ha]

end EndoscopicTorus

open Global

/-- The twisted centralizer calculation. Active coroots lift to the simply connected
cover, and the active reflections generate the action of the stable normalizer. -/
def SignedWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G)
    {θ : G ≅ G} {D : TwistedInnerForm θ L} (X : SpecialData D), X.Elliptic →
    ∀ (T : EndoscopicTorus L), T.Elliptic → ∀ (a : T.Alignment X)
    (g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp), g ≫ T.j = X.R.f ≫ a.sc.inv →
    ∀ c : T.Target, T.Represents X.point c →
    (∀ b : T.OrbitRoot, b.active c →
      ∃ ν : Adelic.X X.R.Ssc, ν ≫ geomTorusMap g = b.prePair.2) ∧
    ∀ w : MulAut T.Target, (∃ x ∈ L.I X.point, T.Carries T x w) ↔
      w ∈ Subgroup.closure (T.signedReflections c)

namespace AdmissibleTriple

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}

/-- The part of the ambient torus stabilizing the twisted point belongs to the
stable group, including the components of the fixed torus. -/
theorem toral_stabilizer_mem (X : SpecialData D) (T : EndoscopicTorus L)
    (hq : X.point ∈ T.incl.range) {z : Geom L.group} (hz : z ∈ T.incl.range)
    (h : (geomChart L.twist).conj z X.point = X.point) : z ∈ L.I X.point := by
  have hi : SubgroupFunctor.range T.i ≤ SubgroupFunctor.range X.model.i := by
    apply T.fixed_le_of_generation fixedTorusGeneration _ X.model.closed X.model.twistedCenter_le
    refine (T.connected_le_neutral X.model hq _ T.torusUsc T.fixedCover_le).trans ?_
    exact SubgroupFunctor.range_le_of_factor (identityComponentι X.model.I) rfl
  have hcomm : Commute z X.point := by
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hq
    rw [← ha, ← hb]
    exact (Commute.all a b).map T.incl
  have hf : geomAut L.twist z = z := by
    rw [SpecialIndexProof.conj_eq] at h
    have h' := congrArg (z * ·) h
    rw [← mul_assoc, mul_inv_cancel_left, hcomm.eq] at h'
    exact mul_left_cancel h'
  rw [InnerFormTransport.geomAut_apply] at hf
  rw [← X.model.range_onPoints]
  exact hi _ ((T.fixed _ z).mpr ⟨hz, hf⟩)

/-- Two stabilizing normalizers inducing the same conorm action represent the
same class modulo the stable subgroup. -/
theorem mem_of_carries (U : AdmissibleTriple D) {x y : Geom L.group}
    {w : MulAut U.A.I.T.Target} (hx : (geomChart L.twist).conj x U.pair.base.point =
      U.pair.base.point) (hxw : U.A.I.T.Carries U.A.I.T x w)
    (hy : y ∈ L.I U.pair.base.point) (hyw : U.A.I.T.Carries U.A.I.T y w) :
    x ∈ L.I U.pair.base.point := by
  have hc := hyw.symm.trans hxw
  rw [MulEquiv.symm_trans_self] at hc
  have ht := (EndoscopicTorus.carries_refl_iff U.A.geometric U.A.orbits _).mp hc
  obtain ⟨t, htq, _⟩ := U.represents
  have hxy := toral_stabilizer_mem U.pair.base U.A.I.T ⟨t, htq⟩ ht (by
    rw [Endoscopy.TwistedSpace.conj_mul, hx]
    exact SpecialIndexProof.conj_of_mem_I L ((L.I _).inv_mem hy))
  simpa only [inv_mul_cancel_right] using (L.I _).mul_mem hxy hy

private theorem kills_cover (U : AdmissibleTriple D)
    (hS : IsAnisotropic U.pair.base.R.Ssc.toGrp)
    {g : U.pair.base.R.Ssc.toGrp ⟶ U.A.E.torus.Usc.toGrp}
    (hg : g ≫ U.A.E.torus.j = U.pair.base.R.f ≫ U.alignment.sc.inv)
    (ν : Adelic.X U.pair.base.R.Ssc) :
    U.A.D.κ.val (ofAdd (ν ≫ geomTorusMap g)) = 1 := by
  obtain ⟨e, he, _⟩ := (geometricCharacter _ U.pair.base.R.maxSsc.1 hS).2
  have hν := (he ν _).mp rfl
  have ht := (preCharacter _ U.pair.base.R.maxSsc.1 hS).2 U.A.E.torus.Usc g
    U.A.E.torus.torusUsc U.A.D.elliptic ν _ hν
  rw [U.A.D.induces _ _ ht, ← U.restricts, U.alignment.toSpecial_fromFixed hg, map_one, map_one]

/-- Comparison of the stable Weyl actions from the two centralizer root calculations. -/
theorem centralWeylCriterion_of_reflections
    (hM : ∀ {K : Type u} [Field K] [NumberField K] {B : QuasiSplitChart K}
      (A : EllipticEndoscopy B) (c : A.I.T.Target),
      A.centralWeyl c = Subgroup.closure (A.I.T.markedReflections A.D.κ c))
    (hS : SignedWeylStatement.{u}) : CentralWeylCriterionStatement.{u} := by
  intro F _ _ L G hG θ D U x w hx hxw
  obtain ⟨ha, g, hg⟩ := specialTorus hG D U.pair.base U.elliptic U.A.E.torus
    U.A.D.elliptic U.alignment
  obtain ⟨hlift, hgen⟩ := hS hG U.pair.base U.elliptic U.A.E.torus U.A.D.elliptic
    U.alignment g hg U.c U.represents
  have he := EndoscopicTorus.signedReflections_eq_marked U.A.orbits U.A.D.κ U.c (by
    intro b hb
    obtain ⟨ν, hν⟩ := hlift b hb
    rw [← hν]
    exact U.kills_cover ha hg ν)
  rw [hM U.A U.c]
  change _ ↔ w ∈ Subgroup.closure (U.A.E.torus.markedReflections U.A.D.κ U.c)
  rw [← he, ← hgen w]
  refine ⟨fun h => ⟨x, h, hxw⟩, ?_⟩
  rintro ⟨y, hy, hyw⟩
  exact U.mem_of_carries hx hxw hy hyw

end AdmissibleTriple

end Langlands.Stabilization.TwistedElliptic
