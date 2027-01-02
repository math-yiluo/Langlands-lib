import Langlands.Stabilization.TwistedElliptic.CentralCocenterSequence
import Langlands.Stabilization.TwistedElliptic.CentralRationalIndicesProof
import Langlands.Stabilization.TwistedElliptic.CocenterAmbient
import Langlands.Global.AdelicIwasawaHeight

/-! # Point indices and the passage to cocenters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme Global AdelicGroupPoints CocenterIntegration

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]
    {D B H V W : GroupScheme (Spec (CommRingCat.of F))}
    {K : CommGroupScheme (Spec (CommRingCat.of F))}
    {k : K.toGrp ⟶ B} {π : B ⟶ H} {i : D ⟶ B}
    {q : B ⟶ V} {r : H ⟶ W} {p : V ⟶ W}

omit [NumberField F] in
private theorem neutral_map (q : B ⟶ V) :
    GaloisH1.map q (GaloisH1.neutral B) = GaloisH1.neutral V := by
  unfold GaloisH1.neutral
  apply congrArg (fun z : GaloisZ1 V => (Quotient.mk _ z : GaloisH1 V))
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun _ => map_one (GaloisH1.onPoints q)

omit [NumberField F] in
private theorem map_composite (k : K.toGrp ⟶ B) (q : B ⟶ V) (c : GaloisH1 K.toGrp) :
    GaloisH1.map q (GaloisH1.map k c) = GaloisH1.map (k ≫ q) c := by
  induction c using Quotient.inductionOn with
  | h z =>
  have hz : GaloisH1.push q (GaloisH1.push k z) = GaloisH1.push (k ≫ q) z := by
    apply Subtype.ext
    apply Subtype.ext
    exact funext fun σ => Category.assoc (z.val.val σ) k.hom.hom q.hom.hom
  exact congrArg (fun w : GaloisZ1 V => (Quotient.mk _ w : GaloisH1 V)) hz

/-- The lifting index only sees the kernel on locally trivial classes, so
postcomposing the inclusion by a map injective there preserves it. -/
theorem liftingIndex_of_injective (h : CentralSequence k π)
    {j : K.toGrp ⟶ V} (h' : CentralSequence j p) (e : k ≫ q = j)
    (hK : IsConnectedReductive K.toGrp) (hB : IsConnectedReductive B)
    (hH : IsConnectedReductive H) (hV : IsConnectedReductive V) (hW : IsConnectedReductive W)
    (inj : Function.Injective (CovolumeIso.shaMap q)) : liftingIndex π = liftingIndex p := by
  subst j
  rw [(centralRationalIndices _ _ h hK hB hH).2.2,
    (centralRationalIndices _ _ h' hK hV hW).2.2]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro c
  rw [← map_composite]
  constructor
  · intro he
    rw [he, neutral_map]
  · intro he
    let n : ShaOne B := ⟨GaloisH1.neutral B,
      ⟨⟨⟨fun _ => 1, fun _ _ => by simp⟩, IsLocallyConstant.const 1⟩, 1, rfl, fun σ => by simp⟩⟩
    have hn : CovolumeIso.shaMap k c = n := inj (Subtype.ext (he.trans (neutral_map q).symm))
    exact congrArg Subtype.val hn

private theorem index_square {A C U T : Type*} [Group A] [Group C] [Group U] [CommGroup T]
    (f : A →* C) (g : U →* T) (a : A →* U) (b : C →* T)
    (P : Subgroup C) (R : Subgroup T)
    (comm : ∀ x, g (a x) = b (f x)) (rat : ∀ x ∈ P, b x ∈ R)
    (left : ∀ u, ∃ x, g (u * (a x)⁻¹) ∈ R)
    (right : ∀ t, ∃ y, t * (b y)⁻¹ ∈ R)
    (lift : ∀ y, b y ∈ R → ∃ z ∈ P, b z = b y)
    (ker : ∀ y, b y = 1 → y ∈ f.range) :
    (P ⊔ f.range).index = (R ⊔ g.range).index := by
  have eq : P ⊔ f.range = (R ⊔ g.range).comap b := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro x hx
      exact Subgroup.mem_sup_left (rat x hx)
    · rintro _ ⟨x,rfl⟩
      exact Subgroup.mem_sup_right (show b (f x) ∈ g.range from ⟨a x,comm x⟩)
    · intro y hy
      obtain ⟨v,hv,_,⟨u,rfl⟩,e⟩ := Subgroup.mem_sup_of_normal_right.mp
        (show b y ∈ R ⊔ g.range from hy)
      obtain ⟨x,hx⟩ := left u
      have h : b (y * (f x)⁻¹) ∈ R := by
        rw [map_mul, map_inv, ← comm, ← e, mul_assoc, ← map_inv, ← map_mul]
        exact R.mul_mem hv hx
      obtain ⟨z,hz,hzy⟩ := lift _ h
      have hz' := ker (z⁻¹ * (y * (f x)⁻¹)) (by rw [map_mul,map_inv,hzy,inv_mul_cancel])
      have h' : z * ((z⁻¹ * (y * (f x)⁻¹)) * f x) ∈ P ⊔ f.range :=
        Subgroup.mul_mem _ (Subgroup.mem_sup_left hz)
          (Subgroup.mem_sup_right (f.range.mul_mem hz' ⟨x,rfl⟩))
      simpa only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left] using h'
  have top : b.range ⊔ (R ⊔ g.range) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨y,hy⟩ := right t
    have hm : b y * (t * (b y)⁻¹) ∈ b.range ⊔ (R ⊔ g.range) :=
      Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨y,rfl⟩)
        (Subgroup.mem_sup_right (Subgroup.mem_sup_left hy))
    rwa [mul_comm, inv_mul_cancel_right] at hm
  rw [eq, Subgroup.index_comap, ← Subgroup.relIndex_sup_right, top, Subgroup.relIndex_top_right]

/-- Quotienting by a common simply connected derived group preserves the
index modulo rational points, even without surjectivity on adelic points. -/
theorem adelicIndex_cocenter (hi : IsDerivedSubgroup i) (hi' : IsDerivedSubgroup (i ≫ π))
    (hD : IsSimplyConnected D) (hB : IsConnectedReductive B) (hH : IsConnectedReductive H)
    (hV : IsConnectedReductive V) (hW : IsConnectedReductive W) [IsCommMonObj W.X]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    (hr : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (i ≫ π)) r)
    (e : q ≫ p = π ≫ r) : adelicIndex π = adelicIndex p := by
  let : CommGroup (AdelicGroupPoints F W) :=
    { (inferInstance : Group (AdelicGroupPoints F W)) with
      mul_comm := fun x y => mul_comm (G := _ ⟶ W.X) x y }
  refine index_square (AdelicGroupPoints.map F B H π).toMonoidHom
    (AdelicGroupPoints.map F V W p).toMonoidHom (AdelicGroupPoints.map F B V q).toMonoidHom
    (AdelicGroupPoints.map F H W r).toMonoidHom (rationalSubgroup F H) (rationalSubgroup F W)
    ?_ ?_ ?_ (factor hi' hD hr hH hW) (rational_lift hi'.1 hD hr hH hW) ?_
  · intro x
    exact (map_comp_apply_of_hom (p := p) q x).symm.trans
      (by rw [e, map_comp_apply_of_hom]; rfl)
  · exact fun x hx => rational_le r ⟨x,hx,rfl⟩
  · intro u
    obtain ⟨x,hx⟩ := factor hi hD hq hB hV u
    exact ⟨x,rational_le p ⟨_,hx,rfl⟩⟩
  · intro y hy
    obtain ⟨d,hd⟩ := (kernel_iff hr y).mpr hy
    exact ⟨AdelicGroupPoints.map F D B i d, (map_comp_apply_of_hom (p := π) i d).symm.trans hd⟩

end Langlands.Stabilization.TwistedElliptic.CentralSequence
