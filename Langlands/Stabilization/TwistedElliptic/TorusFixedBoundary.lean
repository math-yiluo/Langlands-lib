import Langlands.Stabilization.TwistedElliptic.TorusFixedClassIndex
import Langlands.Stabilization.TwistedElliptic.CentralBoundary

/-! # The boundary from invariant adelic classes to the localization kernel -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.FixedBoundary

open GroupScheme Global AdelicGroupPoints Adelic KernelLevel GaloisH1 InnerAbCore

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type u} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Adelic points determine Galois-invariant classes. -/
def toFixed (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    AdelicGroupPoints F T.toGrp →* fixedClasses T :=
  ((proj T).comp (extend T.toGrp)).codRestrict (fixedClasses T) fun x σ => by
    change proj T (action T.toGrp σ (extend T.toGrp x)) = proj T (extend T.toGrp x)
    rw [action_extend]

theorem natural (f : S.toGrp ⟶ T.toGrp) (x : AdelicGroupPoints F S.toGrp) :
    fixedClassMap f (toFixed S x) = toFixed T (AdelicGroupPoints.map F _ _ f x) :=
  Subtype.ext (congrArg (proj T) (CentralSequence.Boundary.wideMap_extend f x))

private theorem inj (hT : IsTorus T.toGrp) : Function.Injective (diagonal T.toGrp) := by
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  exact CocharacterDatum.affineMap_injective _
    (Algebra.TensorProduct.includeLeft_injective (AdeleRing.algebraMap_injective (𝓞 F) F))

theorem ker_toFixed (hT : IsTorus T.toGrp) :
    (toFixed T).ker = rationalSubgroup F T.toGrp := by
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  have := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  ext x
  rw [MonoidHom.mem_ker, ← Subtype.val_inj]
  change proj T (extend T.toGrp x) = 1 ↔ _
  rw [show proj T (extend T.toGrp x) = 1 ↔ extend T.toGrp x ∈ (diagonal T.toGrp).range from
    QuotientGroup.eq_one_iff _]
  constructor
  · rintro ⟨a, ha⟩
    have hf (σ : Gal F) : σ • a = a := by
      apply inj hT
      rw [← action_diagonal' σ a, ha, action_extend]
    obtain ⟨b, hb⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (AlgebraicClosure F)
      T.toGrp _).mpr hf
    refine ⟨b, extend_injective _ ?_⟩
    rw [CentralSequence.Boundary.extend_principal, hb, ha]
  · rintro ⟨b, rfl⟩
    exact ⟨_, (CentralSequence.Boundary.extend_principal b).symm⟩

/-- The class of the cocycle obtained from a lift of a fixed class. -/
def Rel (m : fixedClasses T) (c : GaloisH1 T.toGrp) : Prop :=
  ∃ (x : Points T (GeomAdeles F)) (z : GaloisZ1 T.toGrp), proj T x = m.val ∧
    Quotient.mk _ z = c ∧ ∀ σ : Gal F,
      diagonal T.toGrp (z.val.val σ) = x * (action T.toGrp σ x)⁻¹

theorem of_fixed (hT : IsTorus T.toGrp) (m : fixedClasses T) :
    ∃ c : ShaOne T.toGrp, Rel m c.val := by
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  have := locallyOfFiniteType_of_isTorus hT
  obtain ⟨x, hx⟩ : ∃ x, proj T x = m.val := QuotientGroup.mk'_surjective _ _
  let g := Function.invFun (diagonal T.toGrp)
  let c : Gal F → Geom T.toGrp := fun σ => g (x * (action T.toGrp σ x)⁻¹)
  have hl : IsLocallyConstant (fun σ => action T.toGrp σ x) :=
    TensorGaloisPoint.conjugate_isLocallyConstant F (AlgebraicClosure F) (Adeles F) T.toGrp x
  have hc (σ : Gal F) : diagonal T.toGrp (c σ) = x * (action T.toGrp σ x)⁻¹ := by
    apply Function.invFun_eq
    change x * (action T.toGrp σ x)⁻¹ ∈ (diagonal T.toGrp).range
    apply (QuotientGroup.eq_one_iff _).mp
    change proj T (x * (action T.toGrp σ x)⁻¹) = 1
    rw [map_mul, map_inv]
    change proj T x * (classAction T σ (proj T x))⁻¹ = 1
    rw [hx, m.property σ, mul_inv_cancel]
  have hz (σ τ : Gal F) : c (σ * τ) = c σ * (σ • c τ) := by
    apply inj hT
    rw [map_mul (diagonal T.toGrp), hc, hc, ← action_diagonal', hc, map_mul (action T.toGrp σ),
      map_inv, map_mul (action T.toGrp)]
    change x * (action T.toGrp σ (action T.toGrp τ x))⁻¹ = _
    group
  let z : GaloisZ1 T.toGrp := ⟨⟨c, hz⟩, hl.comp fun y => g (x * y⁻¹)⟩
  exact ⟨⟨Quotient.mk _ z, z, x, rfl, hc⟩, x, z, hx, rfl, hc⟩

theorem of_sha (c : ShaOne T.toGrp) : ∃ m : fixedClasses T, Rel m c.val := by
  obtain ⟨z, x, hz, hx⟩ := c.property
  refine ⟨⟨proj T x, ?_⟩, x, z, rfl, hz, hx⟩
  intro σ
  have h : proj T (x * (action T.toGrp σ x)⁻¹) = 1 := by
    rw [← hx]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  exact h.symm

theorem Rel.pushforward {m : fixedClasses S} {c : GaloisH1 S.toGrp}
    (h : Rel m c) (f : S.toGrp ⟶ T.toGrp) : Rel (fixedClassMap f m) (GaloisH1.map f c) := by
  obtain ⟨x, z, hx, rfl, hz⟩ := h
  refine ⟨wideMap f x, push f z, ?_, rfl, fun σ => ?_⟩
  · exact congrArg (classMap f) hx
  · change diagonal T.toGrp (onPoints f (z.val.val σ)) = _
    rw [← InnerAbCore.wideMap_diagonal, hz, map_mul, map_inv, wideMap_action]

/-- Two boundary classes coincide precisely when their invariant classes differ
by the image of an adelic point. -/
theorem eq_iff (hT : IsTorus T.toGrp) {m n : fixedClasses T} {c d : GaloisH1 T.toGrp}
    (hm : Rel m c) (hn : Rel n d) : c = d ↔ m⁻¹ * n ∈ (toFixed T).range := by
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  obtain ⟨x, z, hx, rfl, hz⟩ := hm
  obtain ⟨y, w, hy, rfl, hw⟩ := hn
  constructor
  · intro he
    obtain ⟨a, ha⟩ := Quotient.exact he
    have hf (σ : Gal F) : action T.toGrp σ (x⁻¹ * diagonal T.toGrp a * y) =
        x⁻¹ * diagonal T.toGrp a * y := by
      have heq := congrArg (diagonal T.toGrp) (ha σ)
      change diagonal T.toGrp (w.val.val σ) =
        diagonal T.toGrp (a⁻¹ * z.val.val σ * σ • a) at heq
      rw [map_mul, map_mul, map_inv, ← action_diagonal', hz, hw] at heq
      rw [map_mul, map_mul, map_inv]
      calc
        _ = x⁻¹ * diagonal T.toGrp a * ((diagonal T.toGrp a)⁻¹ *
            (x * (action T.toGrp σ x)⁻¹) * action T.toGrp σ (diagonal T.toGrp a)) *
            action T.toGrp σ y := by group
        _ = _ := by rw [← heq]; group
    obtain ⟨b, hb⟩ := exists_extend_of_fixed _ hf
    refine ⟨b, Subtype.ext ?_⟩
    change proj T (extend T.toGrp b) = m.val⁻¹ * n.val
    have ha' : proj T (diagonal T.toGrp a) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    rw [hb, map_mul, map_mul, map_inv, ha', hx, hy, mul_one]
  · rintro ⟨b, hb⟩
    have hb' : proj T (extend T.toGrp b) = m.val⁻¹ * n.val := congrArg Subtype.val hb
    have h : proj T (x * extend T.toGrp b * y⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hb', hx, hy]; group
    obtain ⟨a, ha⟩ := (QuotientGroup.eq_one_iff _).mp h
    change diagonal T.toGrp a = x * extend T.toGrp b * y⁻¹ at ha
    refine Quotient.sound ⟨a, fun σ => ?_⟩
    change w.val.val σ = a⁻¹ * z.val.val σ * σ • a
    apply inj hT
    rw [map_mul, map_mul, map_inv, ← action_diagonal', hz, hw, ha,
      map_mul, map_mul, map_inv, action_extend]
    group

theorem neutral_iff (hT : IsTorus T.toGrp) {m : fixedClasses T} {c : GaloisH1 T.toGrp}
    (hm : Rel m c) : c = neutral T.toGrp ↔ m ∈ (toFixed T).range := by
  have h : Rel (1 : fixedClasses T) (neutral T.toGrp) :=
    ⟨1, ⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩, map_one _, rfl,
      fun σ => by simp⟩
  rw [eq_comm, eq_iff hT h hm, inv_one, one_mul]

/-- The obstruction to an adelic representative gives a bijection from the
quotient of the fixed classes onto the localization kernel. -/
theorem exists_equiv (hT : IsTorus T.toGrp) :
    ∃ e : (fixedClasses T ⧸ (toFixed T).range) ≃ ShaOne T.toGrp,
      ∀ m, Rel m (e (QuotientGroup.mk' (toFixed T).range m)).val := by
  choose f hf using of_fixed hT
  have h (a b : fixedClasses T) : f a = f b ↔ QuotientGroup.leftRel (toFixed T).range a b := by
    rw [← Subtype.val_inj, eq_iff hT (hf a) (hf b), QuotientGroup.leftRel_apply]
  let g : (fixedClasses T ⧸ (toFixed T).range) → ShaOne T.toGrp :=
    Quotient.lift f fun a b => (h a b).mpr
  have hi : Function.Injective g := by
    intro a b
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y => exact fun he => Quotient.sound ((h x y).mp he)
  have hs : Function.Surjective g := by
    intro c
    obtain ⟨m, hm⟩ := of_sha c
    exact ⟨QuotientGroup.mk' _ m, Subtype.ext ((eq_iff hT (hf m) hm).mpr (by simp))⟩
  exact ⟨Equiv.ofBijective g ⟨hi, hs⟩, hf⟩

theorem index (hT : IsTorus T.toGrp) : (toFixed T).range.index = Nat.card (ShaOne T.toGrp) := by
  obtain ⟨e, _⟩ := exists_equiv hT
  exact Nat.card_congr e

/-- Restriction to classes that acquire an adelic representative after applying `f`. -/
theorem relative_index (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) (f : S.toGrp ⟶ T.toGrp) :
    (toFixed S).range.relIndex ((toFixed T).range.comap (fixedClassMap f)) =
      Nat.card {c : ShaOne S.toGrp // GaloisH1.map f c.val = neutral T.toGrp} := by
  obtain ⟨e, he⟩ := exists_equiv hS
  let q := QuotientGroup.mk' (toFixed S).range
  let R := (toFixed T).range.comap (fixedClassMap f)
  have h (m : fixedClasses S) : GaloisH1.map f (e (q m)).val = neutral T.toGrp ↔ m ∈ R :=
    neutral_iff hT ((he m).pushforward f)
  have h' (z : fixedClasses S ⧸ (toFixed S).range) :
      z ∈ R.map q ↔ GaloisH1.map f (e z).val = neutral T.toGrp := by
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact (h m).mpr hm
    · obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (toFixed S).range z
      exact fun hm => ⟨m, (h m).mp hm, rfl⟩
  have hq : q.ker = (toFixed S).range := QuotientGroup.ker_mk' _
  rw [← hq, Subgroup.relIndex_ker]
  exact Nat.card_congr (e.subtypeEquiv h')

end Langlands.Stabilization.TwistedElliptic.FixedBoundary
