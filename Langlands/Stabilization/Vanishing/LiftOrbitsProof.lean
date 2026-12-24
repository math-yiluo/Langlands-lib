import Langlands.Stabilization.Vanishing.LiftOrbits
import Langlands.Stabilization.Vanishing.LeviObstructionProof

/-! # Translation and exact orbit multiplicities -/

noncomputable section
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Vanishing

/-- Choose in the finite set one point for each distinct orbit it meets. -/
theorem orbitSum {Q X : Type*} [Group Q] [Fintype Q] (act : Q → X → X)
    (unit : ∀ x, act 1 x = x) (mul : ∀ a b x, act (a * b) x = act a (act b x))
    (free : ∀ x, Function.Injective fun a => act a x) (S : Finset X) : OrbitSum act S := by
  classical
  let orb := fun x => Set.range fun a => act a x
  have trans (a : Q) (x : X) : orb (act a x) = orb x := by
    apply Set.Subset.antisymm
    · rintro _ ⟨b, rfl⟩
      exact ⟨b * a, mul b a x⟩
    · rintro _ ⟨b, rfl⟩
      exact ⟨b * a⁻¹, by dsimp only; rw [← mul, inv_mul_cancel_right]⟩
  let O := S.image orb
  have ho (o : O) : ∃ y ∈ S, orb y = o.val := Finset.mem_image.mp o.property
  choose rep hrep here using ho
  let T := O.attach.image rep
  have ht : T ⊆ S := by
    intro x hx
    obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hx
    exact hrep o
  let ev := fun u : X × Q => act u.2 u.1
  have hinj : Set.InjOn ev {u | u.1 ∈ T} := by
    rintro ⟨x, a⟩ hx ⟨y, b⟩ hy he
    change act a x = act b y at he
    have hxy : x = y := by
      have h : orb x = orb y := (trans a x).symm.trans ((congrArg orb he).trans (trans b y))
      obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp (show x ∈ T from hx)
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (show y ∈ T from hy)
      rw [here, here] at h
      exact congrArg rep (Subtype.ext h)
    subst y
    exact Prod.ext rfl (free x he)
  have cover (x) (hx : x ∈ S) : ∃ y ∈ T, ∃ a, act a y = x := by
    let o : O := ⟨orb x, Finset.mem_image_of_mem orb hx⟩
    refine ⟨rep o, Finset.mem_image_of_mem _ (Finset.mem_attach _ _), ?_⟩
    change x ∈ orb (rep o)
    rw [here]
    exact ⟨1, unit x⟩
  refine ⟨T, ht, hinj, cover, ?_⟩
  intro f hf
  have sub : S ⊆ (T ×ˢ (Finset.univ : Finset Q)).image ev := by
    intro x hx
    obtain ⟨y, hy, a, ha⟩ := cover x hx
    exact Finset.mem_image.mpr ⟨(y,a), Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, ha⟩
  rw [Finset.sum_subset sub (fun x _ => hf x), Finset.sum_image, Finset.sum_product]
  · exact hinj.mono fun _ hu => (Finset.mem_product.mp hu).1

variable {D C : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {I : Type*}
  {A : LeviCentres C Γ I} {B : LeviCentres D Γ I}

namespace LeviCover
variable (P : LeviCover A B)

theorem map_joint (z : A.joint) : dualProjection P.p z.val ∈ B.joint := by
  apply Subgroup.mem_iInf.mpr
  intro i
  have h := (iInf_le A.central i) z.property
  change z.val ∈ (A.mid i).placement.fixedCenter (A.mid i).action at h
  change dualProjection P.p z.val ∈ (B.mid i).placement.fixedCenter (B.mid i).action
  rw [(placedFixedCenter _ _).2.1] at h ⊢
  intro y hy
  exact h (Multiplicative.ofAdd (P.p y.toAdd)) (P.equations i hy)

theorem centre_iff (z : DualTorus C) : dualProjection P.p z ∈ dualCentre D ↔ z ∈ dualCentre C := by
  constructor
  · intro h i
    obtain ⟨_, ⟨j, rfl⟩, he⟩ := P.coroots.ge (Set.mem_range_self i)
    rw [← he]
    exact h j
  · intro h i
    obtain ⟨j, he⟩ := P.coroots.le (Set.mem_image_of_mem P.p (Set.mem_range_self i))
    change z (Multiplicative.ofAdd (P.p (D.datum.coroot i))) = 1
    rw [← he]
    exact h j

def jointMap : A.joint →* B.joint :=
  ((dualProjection P.p).comp A.joint.subtype).codRestrict B.joint P.map_joint

def onQuotient : A.quotient →* B.quotient :=
  QuotientGroup.map (A.common.subgroupOf A.joint) (B.common.subgroupOf B.joint) P.jointMap (by
    intro z hz
    change z.val ∈ A.common at hz
    change dualProjection P.p z.val ∈ B.common
    exact ⟨(P.centre_iff z.val).mpr hz.1, fun g => by rw [← P.equivariant, hz.2]⟩)

theorem injective [Nonempty I] : Function.Injective P.onQuotient := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
  rw [onQuotient, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at ha
  rw [QuotientGroup.eq_one_iff]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨(P.centre_iff z.val).mp ha.1, A.stable z.val (A.central_le i ((iInf_le A.central i) z.property))⟩

end LeviCover

namespace LeviCentres

section Inclusion
variable {T : Type*} [CommGroup T] (K M : Subgroup T)

private def inclusion : (K ⧸ M.subgroupOf K) →* (T ⧸ M) :=
  QuotientGroup.map (M.subgroupOf K) M K.subtype le_rfl

private theorem inclusion_injective : Function.Injective (inclusion K M) := by
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
  exact (QuotientGroup.eq_one_iff z).mpr ((QuotientGroup.eq_one_iff (N := M) z.val).mp ha)

end Inclusion

variable (B : LeviCentres D Γ I) [Nonempty I] (s : DualTorus D)

private abbrev intoTorus : B.quotient →* (DualTorus D ⧸ (B.params s).fixedG) :=
  inclusion B.joint (B.params s).fixedG

def translate (a : B.quotient) (x : (B.params s).Lift) : (B.params s).Lift :=
  ⟨x.val * B.intoTorus s a, by
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨w, hw⟩ := x.property
    refine ⟨w * ⟨z.val, B.central_le i ((iInf_le B.central i) z.property)⟩, ?_⟩
    rw [← hw]
    exact congrArg (fun t => (QuotientGroup.mk t : DualTorus D ⧸ (B.params s).fixedG))
      (mul_assoc s w.val z.val).symm⟩

theorem translate_one (x : (B.params s).Lift) : B.translate s 1 x = x := by
  apply Subtype.ext
  change x.val * B.intoTorus s 1 = x.val
  rw [map_one, mul_one]

theorem translate_mul (a b : B.quotient) (x : (B.params s).Lift) :
    B.translate s (a * b) x = B.translate s a (B.translate s b x) := by
  apply Subtype.ext
  change x.val * B.intoTorus s (a * b) = x.val * B.intoTorus s b * B.intoTorus s a
  rw [map_mul, mul_assoc, mul_comm (B.intoTorus s b)]

theorem translate_free (x : (B.params s).Lift) : Function.Injective fun a => B.translate s a x := by
  intro a b h
  have hh : x.val * B.intoTorus s a = x.val * B.intoTorus s b := congrArg Subtype.val h
  exact inclusion_injective B.joint (B.params s).fixedG (mul_left_cancel hh)

theorem translate_project (a : B.quotient) (x : (B.params s).Lift) (i : I) (H : Subgroup Γ) :
    (B.projection s i H).project (B.translate s a x) = (B.projection s i H).project x := by
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective a
  let f := B.projection s i H
  have hz : f.τ z.val ∈ (B.localCoset s i H).fixedG :=
    fixed_le_restrict (B.mid i) H ((iInf_le B.central i) z.property)
  apply Subtype.ext
  have he : (B.translate s (B.classOf z) x).val = x.val * QuotientGroup.mk z.val := rfl
  change (f.project (B.translate s (B.classOf z) x)).val = (f.project x).val
  simp only [LiftProjection.project, he, ← mul_assoc, map_mul, QuotientGroup.map_mk, mul_eq_left,
    QuotientGroup.eq_one_iff]
  exact hz

end LeviCentres

theorem liftOrbits {C D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {I : Type*}
    [Nonempty I] (A : LeviCentres C Γ I) (B : LeviCentres D Γ I) (P : LeviCover A B)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (c : E →ₗ[ℝ] DualDirections D)
    (hs : B.Splits E c) (s : DualTorus D) (H : I → Subgroup Γ) :
    LiftOrbitsStatement A B P c hs s H := by
  have := (B.separation hs).1
  refine ⟨this, Finite.of_injective _ P.injective, P.onQuotient, P.injective,
    fun z => ⟨P.jointMap z, rfl, rfl⟩, B.translate s, fun _ _ => rfl, B.translate_one s,
    B.translate_mul s, B.translate_free s, fun a x i => B.translate_project s a x i (H i), ?_⟩
  intro _ S
  apply orbitSum
  · intro x
    rw [map_one, B.translate_one]
  · intro a b x
    rw [map_mul, B.translate_mul]
  · exact fun x => (B.translate_free s x).comp P.injective

end Langlands.Stabilization.Vanishing
