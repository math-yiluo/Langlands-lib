import Langlands.Stabilization.TwistedElliptic.FactorsCycle
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasure
import Langlands.Stabilization.TwistedElliptic.AdelicTranslate
import Langlands.Topology.OrbitGluing
import Langlands.Analysis.Local.QuotientConjugateProof
import Langlands.Analysis.Local.QuotientMass
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicHaarUnimodularityProof
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Orbit charts on the adelic homogeneous space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}

namespace AdelicCoset

theorem isTranslate_iff (c c' : AdelicCoset i) (g : AdelicGroupPoints F G) :
    c.IsTranslate g c' ↔ c.translate g = c' :=
  ⟨fun h => (eq_translate_of_isTranslate h).symm, fun h => h ▸ isTranslate_translate c g⟩

theorem translate_translate (c : AdelicCoset i) (g g' : AdelicGroupPoints F G) :
    (c.translate g).translate g' = c.translate (g * g') := by
  ext U u y
  rw [mem_translate, mem_translate, mem_translate, mul_assoc,
    MonObj.comp_mul, mul_inv_rev]

theorem translate_one (c : AdelicCoset i) : c.translate 1 = c := by
  ext U u y
  rw [mem_translate, MonObj.comp_one, inv_one, mul_one]

/-- Right translation by an adelic point of the original group, as a bijection. -/
def translateEquiv (g : AdelicGroupPoints F G) : AdelicCoset i ≃ AdelicCoset i where
  toFun c := c.translate g
  invFun c := c.translate g⁻¹
  left_inv c := by
    change (c.translate g).translate g⁻¹ = c
    rw [translate_translate, mul_inv_cancel, translate_one]
  right_inv c := by
    change (c.translate g⁻¹).translate g = c
    rw [translate_translate, inv_mul_cancel, translate_one]

end AdelicCoset

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i}

namespace AdelicPair

variable (P : AdelicPair R)

theorem invariant_of_mul_inv_mem {w w' : WidePoints P.H} (hw : P.Invariant w)
    (h : w' * w⁻¹ ∈ (wideMap P.a).range) : P.Invariant w' := by
  intro σ
  have hσ := P.action_mem_range σ _ h
  rw [map_mul, map_inv] at hσ
  have key : w' * (action P.H σ w')⁻¹ =
      (w' * w⁻¹) * (w * (action P.H σ w)⁻¹) * (action P.H σ w' * (action P.H σ w)⁻¹)⁻¹ := by
    group
  rw [key]
  exact mul_mem (mul_mem h (hw σ)) (inv_mem hσ)

theorem invariant_mul_extend {x : WidePoints P.H} (hx : P.Invariant x)
    (g : AdelicGroupPoints F P.H) : P.Invariant (x * extend P.H g) := by
  intro σ
  rw [map_mul, action_extend, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact hx σ

/-- The Galois-fixed class of an invariant representative. -/
def fixedOf (x : WidePoints P.H) (hx : P.Invariant x) : P.Fixed :=
  ⟨Quotient.mk _ x, fun w hw => by
    have h := QuotientGroup.rightRel_apply.mp (Quotient.exact hw)
    refine P.invariant_of_mul_inv_mem hx ?_
    simpa using inv_mem h⟩

theorem fixedOf_eq_iff {x y : WidePoints P.H} (hx : P.Invariant x) (hy : P.Invariant y) :
    P.fixedOf x hx = P.fixedOf y hy ↔ y * x⁻¹ ∈ (wideMap P.a).range := by
  rw [fixedOf, fixedOf, Subtype.mk.injEq]
  exact ⟨fun h => QuotientGroup.rightRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.rightRel_apply.mpr h)⟩

theorem extend_rel (x : WidePoints P.H) (g g' : AdelicGroupPoints F P.H) :
    (x * extend P.H g') * (x * extend P.H g)⁻¹ = x * extend P.H (g' * g⁻¹) * x⁻¹ := by
  rw [map_mul, map_inv]
  group

/-- The orbit of a representative under the enlarged adelic group, through a
comparison bijection. -/
def orbitMap (e : AdelicCoset i ≃ P.Fixed) (x : P.Rep) : P.Fibre x → AdelicCoset i :=
  Quotient.lift (fun g => e.symm (P.fixedOf (x.val * extend P.H g) (P.invariant_mul_extend x.2 g)))
    (by
      intro g g' h
      have h' : g' * g⁻¹ ∈ P.stab x := QuotientGroup.rightRel_apply.mp h
      congr 1
      rw [P.fixedOf_eq_iff, P.extend_rel]
      exact h')

theorem orbitMap_mk (e : AdelicCoset i ≃ P.Fixed) (x : P.Rep) (g : AdelicGroupPoints F P.H) :
    P.orbitMap e x (Quotient.mk _ g) =
      e.symm (P.fixedOf (x.val * extend P.H g) (P.invariant_mul_extend x.2 g)) := rfl

theorem orbitMap_injective (e : AdelicCoset i ≃ P.Fixed) (x : P.Rep) :
    Function.Injective (P.orbitMap e x) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h g =>
  induction b using Quotient.inductionOn with
  | h g' =>
  rw [orbitMap_mk, orbitMap_mk, e.symm.apply_eq_iff_eq, P.fixedOf_eq_iff, P.extend_rel] at h
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr h)

theorem presents_iff_orbitMap {e : AdelicCoset i ≃ P.Fixed}
    (he : ∀ (c : AdelicCoset i) (x : WidePoints P.H), (e c).val = Quotient.mk _ x ↔ P.Presents c x)
    (x : P.Rep) (g : AdelicGroupPoints F P.H) (c : AdelicCoset i) :
    P.Presents c (x.val * extend P.H g) ↔ P.orbitMap e x (P.project x g) = c := by
  rw [← he, project, orbitMap_mk, Equiv.symm_apply_eq, fixedOf, Subtype.ext_iff, eq_comm]

theorem orbitMap_meet {e : AdelicCoset i ≃ P.Fixed} {x y : P.Rep}
    {a b : AdelicGroupPoints F P.H}
    (h : P.orbitMap e x (Quotient.mk _ a) = P.orbitMap e y (Quotient.mk _ b)) :
    y.val * (x.val * extend P.H (a * b⁻¹))⁻¹ ∈ (wideMap P.a).range := by
  rw [orbitMap_mk, orbitMap_mk, e.symm.apply_eq_iff_eq, P.fixedOf_eq_iff] at h
  convert h using 1
  rw [map_mul, map_inv]
  group

theorem extend_j (g : AdelicGroupPoints F G) :
    extend P.H (AdelicGroupPoints.map F G P.H P.j g) = wideMap P.j (extend G g) := by
  rw [wideMap_apply, extend_eq_comp, extend_eq_comp, Category.assoc]
  rfl

section Meet

variable {x y : P.Rep} {h : AdelicGroupPoints F P.H}

theorem mem_stab_iff_of_meet (hr : y.val * (x.val * extend P.H h)⁻¹ ∈ (wideMap P.a).range)
    (k : AdelicGroupPoints F P.H) : k ∈ P.stab y ↔ h * k * h⁻¹ ∈ P.stab x := by
  rw [mem_stab, mem_stab]
  have key : y.val * extend P.H k * y.val⁻¹ =
      (y.val * (x.val * extend P.H h)⁻¹) * (x.val * extend P.H (h * k * h⁻¹) * x.val⁻¹) *
        (y.val * (x.val * extend P.H h)⁻¹)⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [key, Subgroup.mul_mem_cancel_right _ (inv_mem hr), Subgroup.mul_mem_cancel_left _ hr]

theorem orbitMap_mk_of_meet (e : AdelicCoset i ≃ P.Fixed)
    (hr : y.val * (x.val * extend P.H h)⁻¹ ∈ (wideMap P.a).range)
    (k : AdelicGroupPoints F P.H) :
    P.orbitMap e y (Quotient.mk _ k) = P.orbitMap e x (Quotient.mk _ (h * k)) := by
  rw [orbitMap_mk, orbitMap_mk, e.symm.apply_eq_iff_eq, P.fixedOf_eq_iff]
  convert inv_mem hr using 1
  simp only [map_mul]
  group

end Meet

section Analytic

/-- The enlarged group is affine. -/
local instance isAffineHomH (P : AdelicPair R) : IsAffineHom P.H.X.hom :=
  P.reductive.isAffineHom

local instance isAffineH (P : AdelicPair R) : IsAffine P.H.X.left :=
  isAffine_of_isAffineHom P.H.X.hom

local instance finiteTypeH (P : AdelicPair R) : LocallyOfFiniteType P.H.X.hom := by
  let := P.reductive.smooth
  infer_instance

/-- The orbit spaces carry their Borel structures. -/
local instance (priority := high) fibreMeasurableSpace (P : AdelicPair R) (x : P.Rep) :
    MeasurableSpace (P.Fibre x) :=
  borel _

local instance fibreBorelSpace (P : AdelicPair R) (x : P.Rep) : BorelSpace (P.Fibre x) :=
  ⟨rfl⟩

variable {x y : P.Rep} {h : AdelicGroupPoints F P.H}

/-- Conjugation by `h` identifies the stabilizers of two representatives whose orbits
meet. -/
def stabConj (hr : y.val * (x.val * extend P.H h)⁻¹ ∈ (wideMap P.a).range) :
    P.stab y ≃ₜ* P.stab x where
  toFun k := ⟨h * k.val * h⁻¹, (P.mem_stab_iff_of_meet hr k.val).1 k.2⟩
  invFun k := ⟨h⁻¹ * k.val * h, (P.mem_stab_iff_of_meet hr _).2 (by simp [mul_assoc])⟩
  left_inv k := Subtype.ext (by simp [mul_assoc])
  right_inv k := Subtype.ext (by simp [mul_assoc])
  map_mul' k k' := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem measurable_mul_mul (g g' : AdelicGroupPoints F P.H) :
    Measurable fun a : AdelicGroupPoints F P.H => g * a * g' :=
  ((continuous_const.mul continuous_id).mul continuous_const).measurable

theorem measurePreserving_stabConj
    (hclosed : ∀ x, IsClosed (P.stab x : Set (AdelicGroupPoints F P.H)))
    {m : P.Family} (hm : P.IsTransport m)
    (hr : y.val * (x.val * extend P.H h)⁻¹ ∈ (wideMap P.a).range) :
    MeasurePreserving (P.stabConj hr) (m y) (m x) := by
  have hpush := hm.2.2.1 x y h hr
  have hx := MeasurableEmbedding.subtype_coe (hclosed x).measurableSet
  have hmeas : Measurable (P.stabConj hr) := (P.stabConj hr).continuous.measurable
  refine ⟨hmeas, ?_⟩
  rw [← hx.comap_map (m x), ← hx.comap_map (Measure.map _ (m y))]
  congr 1
  erw [Measure.map_map continuous_subtype_val.measurable hmeas]
  change Measure.map ((fun a => h * a * h⁻¹) ∘ Subtype.val) (m y) = P.push m x
  rw [← Measure.map_map (P.measurable_mul_mul h h⁻¹) continuous_subtype_val.measurable]
  change Measure.map _ (P.push m y) = P.push m x
  rw [hpush, Measure.map_map (P.measurable_mul_mul h h⁻¹) (P.measurable_mul_mul h⁻¹ h)]
  have hid : ((fun a => h * a * h⁻¹) ∘ fun a => h⁻¹ * a * h) = id := by
    funext a
    simp [mul_assoc]
  rw [hid, Measure.map_id]

/-- Orbit charts carrying compatible quotient measures satisfy the gluing condition. -/
theorem transitions_orbitMap (e : AdelicCoset i ≃ P.Fixed)
    (hclosed : ∀ x, IsClosed (P.stab x : Set (AdelicGroupPoints F P.H)))
    {m : P.Family} (hm : P.IsTransport m) (dh : AdelicMeasure P.H) [dh.IsMulLeftInvariant]
    (ν : ∀ x, Measure (P.Fibre x))
    (hν : ∀ x, ∃ _ : (m x).IsMulRightInvariant, IsCompatible (P.stab x) dh (m x) (ν x)) :
    OrbitGluing.Transitions (P.orbitMap e) ν := by
  intro x y a b hab
  induction a using Quotient.inductionOn with
  | h g =>
  induction b using Quotient.inductionOn with
  | h g' =>
  have hr := P.orbitMap_meet hab
  obtain ⟨_, hy⟩ := hν y
  obtain ⟨_, hx⟩ := hν x
  have : (m x).IsHaarMeasure := (hm.1 x).1
  obtain ⟨q, hq, -, hqν⟩ := conjugateMeasure (AdelicGroupPoints F P.H) (P.stab y) (P.stab x)
    (hclosed x) (g * g'⁻¹) (P.stabConj hr) (fun _ => rfl) dh (m y) (m x)
    (P.measurePreserving_stabConj hclosed hm hr) (ν y) hy
  refine ⟨q, fun b => ?_, hqν (ν x) hx⟩
  induction b using Quotient.inductionOn with
  | h k => rw [hq, P.orbitMap_mk_of_meet e hr]

theorem orbitMap_translate {e : AdelicCoset i ≃ P.Fixed}
    (he : ∀ (c : AdelicCoset i) (x : WidePoints P.H), (e c).val = Quotient.mk _ x ↔ P.Presents c x)
    (x : P.Rep) (g : AdelicGroupPoints F G) (q : P.Fibre x) :
    (P.orbitMap e x q).translate g =
      P.orbitMap e x (rightTranslate (P.stab x) (AdelicGroupPoints.map F G P.H P.j g) q) := by
  induction q using Quotient.inductionOn with
  | h k =>
  rw [rightTranslate_mk]
  symm
  change P.orbitMap e x (P.project x (k * _)) = _
  rw [← P.presents_iff_orbitMap he, map_mul, ← mul_assoc]
  rw [P.extend_j]
  exact P.presents_translate ((P.presents_iff_orbitMap he x k _).2 rfl)
    (AdelicCoset.isTranslate_translate _ g)

theorem eq_orbitMap {e : AdelicCoset i ≃ P.Fixed}
    (he : ∀ (c : AdelicCoset i) (x : WidePoints P.H), (e c).val = Quotient.mk _ x ↔ P.Presents c x)
    (x : P.Rep) (E : P.Fibre x → AdelicCoset i)
    (hE : ∀ (g : AdelicGroupPoints F P.H) (c : AdelicCoset i),
      P.Presents c (x.val * extend P.H g) ↔ E (P.project x g) = c) :
    E = P.orbitMap e x := by
  funext q
  induction q using Quotient.inductionOn with
  | h g => exact (hE g _).1 ((P.presents_iff_orbitMap he x g _).2 rfl)

theorem regular_invariant_of_measures
    (hclosed : ∀ x : P.Rep, IsClosed (P.stab x : Set (AdelicGroupPoints F P.H)))
    {dx : CosetMeasure i} (hdx : P.Measures dx) : dx.Regular ∧ dx.Invariant := by
  obtain ⟨⟨e, he⟩, ⟨S, hS, hcov⟩, dh, m, hdh, hm, hfib⟩ := hdx
  obtain ⟨_, t, hdht, -⟩ := hdh
  have : dh.IsHaarMeasure := hdht.1
  let := dx.topology
  let : MeasurableSpace (AdelicCoset i) := borel _
  have : BorelSpace (AdelicCoset i) := ⟨rfl⟩
  dsimp only [MeasuredFibre] at hfib
  choose E ν hR hE hpres hcomp hmeas using hfib
  have hEo : ∀ x, E x = P.orbitMap e x := fun x => P.eq_orbitMap he x (E x) (hpres x)
  have hT : OrbitGluing.Transitions (P.orbitMap e) ν :=
    P.transitions_orbitMap e hclosed hm dh ν (fun x => ⟨hR x, hcomp x⟩)
  have hg : OrbitGluing.IsGlued (P.orbitMap e) ν dx.measure :=
    ⟨fun x => hEo x ▸ hE x, fun x s hs => hEo x ▸ hmeas x s hs⟩
  have hcov' : ∀ c, ∃ x ∈ S, ∃ a, P.orbitMap e x a = c := by
    intro c
    obtain ⟨x, hx, g, hc⟩ := hcov c
    exact ⟨x, hx, P.project x g, (P.presents_iff_orbitMap he x g c).1 hc⟩
  have : ∀ x, T2Space (P.Fibre x) := fun x => leftQuotient_t2Space _ (hclosed x)
  have : ∀ x, LocallyCompactSpace (P.Fibre x) := fun x => leftQuotient_locallyCompactSpace _
  have : ∀ x, SecondCountableTopology (P.Fibre x) := fun x =>
    (leftQuotient_isOpenQuotientMap (P.stab x)).secondCountableTopology
  have hfin : ∀ x, IsFiniteMeasureOnCompacts (ν x) := fun x =>
    (hcomp x).regular.toIsFiniteMeasureOnCompacts
  refine ⟨⟨hg.t2Space hT hcov', hg.locallyCompactSpace hcov', hg.secondCountableTopology hS hcov',
    hg.regular hT hS hcov' hfin, hg.isFiniteMeasureOnCompacts hT hcov' hfin,
    hg.isOpenPosMeasure hcov' fun x => (hcomp x).isOpenPosMeasure⟩, fun g => ?_⟩
  have hR' : ∀ x, MeasurePreserving
      (rightTranslate (P.stab x) (AdelicGroupPoints.map F G P.H P.j g)) (ν x) (ν x) :=
    fun x => (hcomp x).right_invariant _
  obtain ⟨hc, hmp⟩ := hg.continuous_measurePreserving hT hS hcov' (fun c => c.translate g)
    (fun x => rightTranslate (P.stab x) (AdelicGroupPoints.map F G P.H P.j g)) hR'
    (fun x a => P.orbitMap_translate he x g a)
  have hR'' : ∀ x, MeasurePreserving
      (rightTranslate (P.stab x) (AdelicGroupPoints.map F G P.H P.j g⁻¹)) (ν x) (ν x) :=
    fun x => (hcomp x).right_invariant _
  obtain ⟨hc', -⟩ := hg.continuous_measurePreserving hT hS hcov' (fun c => c.translate g⁻¹)
    (fun x => rightTranslate (P.stab x) (AdelicGroupPoints.map F G P.H P.j g⁻¹)) hR''
    (fun x a => P.orbitMap_translate he x g⁻¹ a)
  refine ⟨⟨AdelicCoset.translateEquiv g, hc, hc'⟩, fun c c' => AdelicCoset.isTranslate_iff c c' g, hmp⟩

/-- A connected Tamagawa measure on the enlarged group is right invariant and regular. -/
theorem rightInvariant_regular_of_isConnectedTamagawa {dh : AdelicMeasure P.H}
    (hdh : IsConnectedTamagawa dh) : dh.IsHaarMeasure ∧ dh.IsMulRightInvariant ∧ dh.Regular := by
  obtain ⟨_, t, hdht, -⟩ := hdh
  have : dh.IsHaarMeasure := hdht.1
  have : (Measure.haar : AdelicMeasure P.H).IsMulRightInvariant :=
    Global.AdelicGroupPoints.adelicHaarUnimodularity.2 F P.H P.reductive
  have heq := Measure.isMulLeftInvariant_eq_smul dh (Measure.haar : AdelicMeasure P.H)
  refine ⟨inferInstance, ?_, inferInstance⟩
  rw [heq]
  infer_instance

/-- With closed stabilizers, countably many orbits and the transported stabilizer measures,
the orbit charts glue to a measure computed in the enlargement. -/
theorem exists_measures (hcomp : P.Comparison)
    (hcov : ∃ S : Set P.Rep, S.Countable ∧
      ∀ c, ∃ x ∈ S, ∃ g : AdelicGroupPoints F P.H, P.Presents c (x.val * extend P.H g))
    (hclosed : ∀ x : P.Rep, IsClosed (P.stab x : Set (AdelicGroupPoints F P.H)))
    {dh : AdelicMeasure P.H} (hdh : IsConnectedTamagawa dh) {m : P.Family}
    (hm : P.IsTransport m) : ∃ dx : CosetMeasure i, P.Measures dx := by
  obtain ⟨e, he⟩ := id hcomp
  obtain ⟨S, hS, hcov₀⟩ := id hcov
  obtain ⟨_, _, _⟩ := P.rightInvariant_regular_of_isConnectedTamagawa hdh
  have hright : ∀ x, (m x).IsMulRightInvariant := fun x => (hm.1 x).2
  have hν : ∀ x, ∃ ν : Measure (P.Fibre x), IsCompatible (P.stab x) dh (m x) ν := by
    intro x
    have : (m x).IsHaarMeasure := (hm.1 x).1
    have : LocallyCompactSpace (P.stab x) := (hclosed x).locallyCompactSpace
    have : SecondCountableTopology (P.stab x) :=
      TopologicalSpace.Subtype.secondCountableTopology (P.stab x : Set (AdelicGroupPoints F P.H))
    exact compatibleMeasureExists (P.stab x) (hclosed x) dh (m x)
  choose ν hν using hν
  have hT : OrbitGluing.Transitions (P.orbitMap e) ν :=
    P.transitions_orbitMap e hclosed hm dh ν (fun x => ⟨(hm.1 x).2, hν x⟩)
  have hcov' : ∀ c, ∃ x ∈ S, ∃ a, P.orbitMap e x a = c := by
    intro c
    obtain ⟨x, hx, g, hc⟩ := hcov₀ c
    exact ⟨x, hx, P.project x g, (P.presents_iff_orbitMap he x g c).1 hc⟩
  obtain ⟨τ, mu, hg⟩ := OrbitGluing.exists_isGlued (P.orbitMap_injective e) hT hS hcov'
  refine ⟨⟨τ, mu⟩, hcomp, hcov, dh, m, hdh, hm, fun x => ?_⟩
  exact ⟨P.orbitMap e x, ν x, (hm.1 x).2, hg.1 x, fun g c => P.presents_iff_orbitMap he x g c,
    hν x, hg.2 x⟩

/-- In one enlargement, the computed topology and measure are unique once the connected
Tamagawa measure and the transported stabilizer measures are. -/
theorem measures_unique
    (hclosed : ∀ x : P.Rep, IsClosed (P.stab x : Set (AdelicGroupPoints F P.H)))
    (hdhu : ∀ dh dh' : AdelicMeasure P.H, IsConnectedTamagawa dh → IsConnectedTamagawa dh' →
      dh = dh')
    (hmu : ∀ m m' : P.Family, P.IsTransport m → P.IsTransport m' → m = m')
    {dx dx' : CosetMeasure i} (h : P.Measures dx) (h' : P.Measures dx') : dx = dx' := by
  obtain ⟨⟨e, he⟩, ⟨S, hS, hcov⟩, dh, m, hdh, hm, hfib⟩ := h
  obtain ⟨-, -, dh', m', hdh', hm', hfib'⟩ := h'
  obtain rfl := hdhu dh' dh hdh' hdh
  obtain rfl := hmu m' m hm' hm
  obtain ⟨_, t, hdht, -⟩ := hdh
  have : dh'.IsHaarMeasure := hdht.1
  dsimp only [MeasuredFibre] at hfib hfib'
  choose E ν hR hE hpres hcomp hmeas using hfib
  choose E' ν' hR' hE' hpres' hcomp' hmeas' using hfib'
  have hEo : ∀ x, E x = P.orbitMap e x := fun x => P.eq_orbitMap he x (E x) (hpres x)
  have hEo' : ∀ x, E' x = P.orbitMap e x := fun x => P.eq_orbitMap he x (E' x) (hpres' x)
  have hcov' : ∀ c, ∃ x ∈ S, ∃ a, P.orbitMap e x a = c := by
    intro c
    obtain ⟨x, hx, g, hc⟩ := hcov c
    exact ⟨x, hx, P.project x g, (P.presents_iff_orbitMap he x g c).1 hc⟩
  have hcov'' : ∀ c, ∃ x, ∃ a, P.orbitMap e x a = c := fun c =>
    let ⟨x, _, a, h⟩ := hcov' c
    ⟨x, a, h⟩
  have hνν : ∀ x, ν' x = ν x := by
    intro x
    have : (m' x).IsHaarMeasure := (hm.1 x).1
    exact IsCompatible.unique (hclosed x) (hcomp' x) (hcomp x)
  have htop : dx.topology = dx'.topology :=
    OrbitGluing.topology_eq_of_isOpenEmbedding (E := P.orbitMap e)
      (fun x => hEo x ▸ hE x) (fun x => hEo' x ▸ hE' x) hcov''
  have hT : OrbitGluing.Transitions (P.orbitMap e) ν :=
    P.transitions_orbitMap e hclosed hm dh' ν (fun x => ⟨hR x, hcomp x⟩)
  obtain ⟨τ, mu⟩ := dx
  obtain ⟨τ', mu'⟩ := dx'
  dsimp only at htop
  subst htop
  congr 1
  let := τ
  let : MeasurableSpace (AdelicCoset i) := borel _
  have : BorelSpace (AdelicCoset i) := ⟨rfl⟩
  have hg : OrbitGluing.IsGlued (P.orbitMap e) ν mu :=
    ⟨fun x => hEo x ▸ hE x, fun x s hs => hEo x ▸ hmeas x s hs⟩
  have hg' : OrbitGluing.IsGlued (P.orbitMap e) ν mu' := by
    refine ⟨fun x => hEo' x ▸ hE' x, fun x s hs => ?_⟩
    rw [← hνν x, ← hEo' x]
    exact hmeas' x s hs
  exact hg.measure_eq hT hg' hS hcov'

end Analytic

end AdelicPair

end Langlands.Stabilization.TwistedElliptic
