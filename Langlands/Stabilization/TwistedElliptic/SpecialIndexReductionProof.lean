import Langlands.Stabilization.TwistedElliptic.SpecialIndexReduction
import Langlands.Stabilization.TwistedElliptic.StableSelfTransport
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.IdentifiesProof
import Langlands.Stabilization.TwistedElliptic.PrenormTransport
import Langlands.Stabilization.TwistedElliptic.StableIndexCount

/-! # Component transport for the special index -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Centralizer

universe u

namespace SpecialIndexProof

open private mem_I from Langlands.Stabilization.TwistedElliptic.PrenormTransport

/-! ### Group theory -/

/-- A map of representatives compatible with the two subgroups and with the
two descriptions of fixed cosets gives a bijection onto fixed cosets. -/
theorem classes_equiv {U V T : Type*} [Group U] [Group V] (I : Subgroup U) (I' : Subgroup V)
    (P' : V → Prop) (v : T → Quotient (QuotientGroup.rightRel I)) (hv : Function.Injective v)
    (f : U → V) (hf : ∀ x x', f x' * (f x)⁻¹ ∈ I' ↔ x' * x⁻¹ ∈ I)
    (hT : ∀ t, ∃ x, Quotient.mk _ x = v t ∧ P' (f x))
    (hs : ∀ y, P' y → ∃ t x, Quotient.mk _ x = v t ∧ f x = y) :
    ∃ e : T ≃ ComponentCount.Classes I' P',
      ∀ t x, Quotient.mk _ x = v t → Quotient.mk _ (f x) = (e t).val := by
  classical
  choose r hr hP using hT
  let g : T → ComponentCount.Classes I' P' := fun t =>
    ⟨Quotient.mk _ (f (r t)), f (r t), hP t, rfl⟩
  have key : ∀ t x, Quotient.mk (QuotientGroup.rightRel I) x = v t →
      Quotient.mk (QuotientGroup.rightRel I') (f x) = (g t).val := by
    intro t x hx
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    apply (hf _ _).mpr
    apply QuotientGroup.rightRel_apply.mp
    exact Quotient.exact (hx.trans (hr t).symm)
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩, key⟩
  · intro t s h
    apply hv
    rw [← hr t, ← hr s]
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    apply (hf _ _).mp
    apply QuotientGroup.rightRel_apply.mp
    exact Quotient.exact (congrArg Subtype.val h)
  · rintro ⟨c, y, hy, rfl⟩
    obtain ⟨t, x, hx, rfl⟩ := hs y hy
    exact ⟨t, Subtype.ext (key t x hx).symm⟩

section

variable {F : Type u} [Field F] [CharZero F]

omit [CharZero F] in
/-- Twisted conjugation in the geometric chart, in coordinates. -/
theorem conj_eq (L : QuasiSplitChart F) (y q : Geom L.group) :
    (geomChart L.twist).conj y q = y⁻¹ * q * geomAut L.twist y := rfl

omit [CharZero F] in
/-- The stabilizer of `q` for twisted conjugation, in the coordinates of rational
points over `F̄`. -/
theorem conj_eq_iff (L : QuasiSplitChart F) (y q : Geom L.group) :
    (geomChart L.twist).conj y q = q ↔ (geomEquiv L.group).symm y ∈
      (rationalTwist L.twistClosure).centralizer ((geomEquiv L.group).symm q) := by
  change _ ↔ ((geomEquiv L.group).symm y)⁻¹ * (geomEquiv L.group).symm q *
      rationalPoints.mapEquiv L.twistClosure ((geomEquiv L.group).symm y) =
    (geomEquiv L.group).symm q
  have h : rationalPoints.mapEquiv L.twistClosure ((geomEquiv L.group).symm y) =
      (geomEquiv L.group).symm (geomAut L.twist y) := by
    change _ = (geomEquiv L.group).symm (geomEquiv L.group
      (rationalPoints.mapEquiv L.twistClosure ((geomEquiv L.group).symm y)))
    rw [MulEquiv.symm_apply_apply]
  rw [h, ← map_inv, ← map_mul, ← map_mul, (geomEquiv L.group).symm.injective.eq_iff]
  rfl

/-- The stable subgroup has finite index in the stabilizer of every geometric point. -/
theorem finite_index (L : QuasiSplitChart F) (q : Geom L.group) :
    Finite (Quotient (QuotientGroup.rightRel ((stablePoints L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm q)).subgroupOf
        ((rationalTwist L.twistClosure).centralizer ((geomEquiv L.group).symm q))))) :=
  (Nat.card_pos_iff.mp
    ((stableCentralizer L.reductiveClosure L.twistClosure
      ((geomEquiv L.group).symm q)).2.2.2.2.2.2.2)).2

omit [CharZero F] in
theorem conj_one (L : QuasiSplitChart F) (q : Geom L.group) :
    (geomChart L.twist).conj 1 q = q := by
  rw [TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]

/-- Points of `I_q` fix `q`. -/
theorem conj_of_mem_I (L : QuasiSplitChart F) {q t : Geom L.group} (ht : t ∈ L.I q) :
    (geomChart L.twist).conj t q = q :=
  (conj_eq_iff L t q).mpr ((stableCentralizer L.reductiveClosure L.twistClosure
    ((geomEquiv L.group).symm q)).2.2.2.2.2.2.1 ((mem_I L q t).mp ht))

/-- Points fixing `q` normalize `I_q`. -/
theorem normalizes (L : QuasiSplitChart F) {q z : Geom L.group}
    (hz : (geomChart L.twist).conj z q = q) (t : Geom L.group) :
    t ∈ L.I q ↔ z * t * z⁻¹ ∈ L.I q := by
  have h := PrenormTransport.I_conj L q z t
  rwa [hz] at h

end

section

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

/-- The set of fixed components of a special datum is finite. -/
theorem components_finite (X : SpecialData D) : Finite X.Components := by
  classical
  let f : X.Components → Quotient (QuotientGroup.rightRel
      ((stablePoints L.reductiveClosure L.twistClosure
        ((geomEquiv L.group).symm X.point)).subgroupOf
        ((rationalTwist L.twistClosure).centralizer ((geomEquiv L.group).symm X.point)))) :=
    fun c => Quotient.mk _ ⟨(geomEquiv L.group).symm c.property.choose,
      (conj_eq_iff L _ _).mp c.property.choose_spec.1.1⟩
  have := finite_index L X.point
  refine Finite.of_injective f ?_
  intro c d h
  have hc := c.property.choose_spec
  have hd := d.property.choose_spec
  apply Subtype.ext
  rw [← hc.2, ← hd.2]
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have h' := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  rw [Subgroup.mem_subgroupOf] at h'
  rw [mem_I, map_mul, map_inv]
  simpa using h'

/-- With III.4.4, a point fixing `q` lies in a fixed component exactly when
its defect for one special pair at `q` lies in `I_q`. -/
theorem identifies_self_iff
    {q : Geom L.group} (A : LPair D) (hA : A.point = q) (hs : A.Special) (z : Geom L.group) :
    D.Identifies q q z ↔ (geomChart L.twist).conj z q = q ∧
      ∀ σ, z * A.a σ * (σ • z)⁻¹ * (A.a σ)⁻¹ ∈ L.I q := by
  subst hA
  constructor
  · rintro ⟨hz, A₁, B₁, h₁, h₂, s₁, s₂, he⟩
    refine ⟨hz, fun σ => ?_⟩
    have i₁ := LPair.cochain_ratio_mem_I_of_special specialCentre A B₁ hs s₂ h₂.symm σ
    have i₂ := LPair.cochain_ratio_mem_I_of_special specialCentre A A₁ hs s₁ h₁.symm σ
    have e : z * A.a σ * (σ • z)⁻¹ * (A.a σ)⁻¹ =
        z * (B₁.a σ * (A.a σ)⁻¹)⁻¹ * z⁻¹ * (z * B₁.a σ * (σ • z)⁻¹ * (A₁.a σ)⁻¹) *
          (A₁.a σ * (A.a σ)⁻¹) := by group
    rw [e]
    exact (L.I _).mul_mem ((L.I _).mul_mem
      ((normalizes L hz _).mp ((L.I _).inv_mem i₁)) (he σ)) i₂
  · rintro ⟨hz, he⟩
    exact ⟨hz, A, A, rfl, rfl, hs, hs, he⟩

/-- Conjugation by an identifying element transports fixed components. -/
theorem compares
    (X Y : SpecialData D) (y : Geom L.group) (hy : D.Identifies X.point Y.point y) :
    X.Compares Y y := by
  have hyq := hy.1
  have hmid := LPair.cochain_ratio_mem_I_of_special (D := D) specialCentre
  have hf : ∀ x x', y⁻¹ * x' * y * (y⁻¹ * x * y)⁻¹ ∈ L.I Y.point ↔
      x' * x⁻¹ ∈ L.I X.point := by
    intro x x'
    rw [← hyq, PrenormTransport.I_conj]
    have e : y * (y⁻¹ * x' * y * (y⁻¹ * x * y)⁻¹) * y⁻¹ = x' * x⁻¹ := by group
    rw [e]
  refine classes_equiv (L.I X.point) (L.I Y.point) (D.Identifies Y.point Y.point) Subtype.val
    Subtype.val_injective (fun x => y⁻¹ * x * y) hf ?_ ?_
  · rintro ⟨c, x, hx, rfl⟩
    refine ⟨x, rfl, ?_⟩
    exact (hy.symm.trans hx hmid).trans hy hmid
  · intro x' hx'
    have hm := (hy.trans hx' hmid).trans hy.symm hmid
    exact ⟨⟨Quotient.mk _ (y * x' * y⁻¹), y * x' * y⁻¹, hm, rfl⟩, y * x' * y⁻¹, rfl,
      show y⁻¹ * (y * x' * y⁻¹) * y = x' by group⟩

/-- Points of `I_q` lie in fixed components. -/
theorem identifies_of_mem (X : SpecialData D) {t : Geom L.group} (ht : t ∈ L.I X.point) :
    D.Identifies X.point X.point t := by
  obtain ⟨A, hA, hs⟩ := X.special
  refine ⟨conj_of_mem_I L ht, A, A, hA, hA, hs, hs, fun σ => ?_⟩
  have h₁ : (σ • t)⁻¹ ∈ L.I X.point := (L.I _).inv_mem (X.model.smul_mem σ ht)
  obtain ⟨c, hc, hct⟩ := hs.2 σ
  rw [hA] at hc hct
  have e : t * A.a σ * (σ • t)⁻¹ * (A.a σ)⁻¹ = t * (A.a σ * (σ • t)⁻¹ * (A.a σ)⁻¹) := by group
  rw [e, hct _ h₁]
  exact (L.I _).mul_mem ht ((L.I _).mul_mem ((L.I _).mul_mem hc h₁) ((L.I _).inv_mem hc))

/-! ### Comparison with the rational centralizer -/

/-- `Int(w) ψ` carries the geometric stable centralizer of `p θ` onto `I_q`. -/
theorem stable_iff_I (hG : IsConnectedReductive G) (p : rationalPoints G) {w q : Geom L.group}
    (hw : D.translate w (geometricPoint p) = q) (z : Geom G) :
    z ∈ geomStable hG θ p ↔ w * geomIso D.groupIso z * w⁻¹ ∈ L.I q := by
  subst hw
  rw [TwistedInnerForm.translate, PrenormTransport.I_conj, PrenormTransport.I_phi hG p D]
  simp only [inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

omit [NumberField F] in
/-- `Int(w) ψ` carries the full geometric centralizer of `p θ` onto the
stabilizer of `q`. -/
theorem full_iff_conj (hG : IsConnectedReductive G) (p : rationalPoints G) {w q : Geom L.group}
    (hw : D.translate w (geometricPoint p) = q) (x : Geom G) :
    x ∈ geomFull hG θ p ↔
      (geomChart L.twist).conj (w * geomIso D.groupIso x * w⁻¹) q = q := by
  subst hw
  rw [StableIndexCount.mem_geomFull_iff, ← (PrenormTransport.phi_injective D).eq_iff,
    PrenormTransport.phi_endpoint, TwistedInnerForm.translate, ← TwistedSpace.conj_mul,
    show w⁻¹ * (w * geomIso D.groupIso x * w⁻¹) = geomIso D.groupIso x * w⁻¹ by group,
    TwistedSpace.conj_mul]
  constructor
  · intro h
    rw [h]
  · intro h
    have h' := congrArg ((geomChart L.twist).conj w) h
    have hc : ∀ r, (geomChart L.twist).conj w ((geomChart L.twist).conj w⁻¹ r) = r := by
      intro r
      rw [← TwistedSpace.conj_mul, inv_mul_cancel, conj_one]
    rwa [hc, hc] at h'

/-- The defect of `Int(w) ψ (x)` for the translated cochain is the image of the
boundary of `x`. -/
theorem defect_eq {w : Geom L.group} (A : LPair D) (ha : D.translatedCochain w = A.a)
    (x : Geom G) (σ : Gal F) :
    w * geomIso D.groupIso x * w⁻¹ * A.a σ * (σ • (w * geomIso D.groupIso x * w⁻¹))⁻¹ *
        (A.a σ)⁻¹ = w * geomIso D.groupIso (x * (σ • x)⁻¹) * w⁻¹ := by
  rw [← ha, TwistedInnerForm.translatedCochain, map_mul, map_inv, D.group_descent, smul_mul',
    smul_mul', smul_inv']
  group

/-- `Int(w) ψ` identifies the fixed components of the rational centralizer
with those of the special datum. -/
theorem compares_rational (hG : IsConnectedReductive G)
    (X : SpecialData D) (p : rationalPoints G) (A : LPair D) (w : Geom L.group)
    (hA : A.point = X.point) (hs : A.Special) (hw : D.translate w (geometricPoint p) = A.point)
    (ha : D.translatedCochain w = A.a) : X.ComparesRational hG p w := by
  rw [hA] at hw
  have hf : ∀ x x' : Geom G, w * geomIso D.groupIso x' * w⁻¹ *
      (w * geomIso D.groupIso x * w⁻¹)⁻¹ ∈ L.I X.point ↔ x' * x⁻¹ ∈ geomStable hG θ p := by
    intro x x'
    rw [stable_iff_I hG p hw, map_mul, map_inv]
    have e : w * geomIso D.groupIso x' * w⁻¹ * (w * geomIso D.groupIso x * w⁻¹)⁻¹ =
        w * (geomIso D.groupIso x' * (geomIso D.groupIso x)⁻¹) * w⁻¹ := by group
    rw [e]
  refine classes_equiv (geomStable hG θ p) (L.I X.point) (D.Identifies X.point X.point)
    (fun c : FixedComponents hG θ p => c.val.val) ?_
    (fun x => w * geomIso D.groupIso x * w⁻¹) hf ?_ ?_
  · intro c d h
    exact Subtype.ext (Subtype.ext h)
  · rintro ⟨⟨c, hc'⟩, x, hx, hxc⟩
    refine ⟨x, hxc, ?_⟩
    show D.Identifies X.point X.point (w * geomIso D.groupIso x * w⁻¹)
    refine (identifies_self_iff A hA hs _).mpr
      ⟨(full_iff_conj hG p hw x).mp hx, fun σ => ?_⟩
    rw [defect_eq A ha, ← stable_iff_I hG p hw]
    exact hc' x hxc σ
  · intro y hy
    obtain ⟨hyq, hye⟩ := (identifies_self_iff A hA hs y).mp hy
    obtain ⟨x, hx⟩ : ∃ x, geomIso D.groupIso x = w⁻¹ * y * w :=
      ⟨_, MulEquiv.apply_symm_apply _ _⟩
    have hxy : w * geomIso D.groupIso x * w⁻¹ = y := by
      rw [hx]
      group
    have hst : IsStableTransporter hG θ p x := by
      intro σ
      rw [TwistedConjugacy.boundary, stable_iff_I hG p hw, ← defect_eq A ha, hxy]
      exact hye σ
    have hfull : x ∈ geomFull hG θ p := by
      rw [full_iff_conj hG p hw x, hxy]
      exact hyq
    exact ⟨⟨⟨Quotient.mk _ x, fun x' hx' => StableIndexCount.transporter_of_rel hG hst
      (QuotientGroup.rightRel_apply.mp (Quotient.exact hx'.symm))⟩, x, hfull, rfl⟩,
      x, rfl, hxy⟩

end

end SpecialIndexProof

open SpecialIndexProof in
/-- Only the stable self-comparison uses the three transport hypotheses. -/
theorem specialIndexReduction : SpecialIndexReductionStatement.{u} := by
  intro hCor hInd hHom F _ _ G hG θ L D X
  exact ⟨components_finite X,
    fun t ht => transports_of_mem hCor hInd hHom X t ht (identifies_of_mem X ht),
    fun Y y hy => compares X Y y hy,
    fun p A w hA hs hw ha => compares_rational hG X p A w hA hs hw ha⟩

end Langlands.Stabilization.TwistedElliptic
