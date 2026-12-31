import Langlands.TraceFormula.Ordinary.Products

/-! # Spanning product Hecke tests by elementary tensors -/

noncomputable section

open Function Langlands.Hecke
open scoped Pointwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {Z : Subgroup G} [Z.Normal] {ω η : SmoothUnitaryCharacter Z}
local notation "H" => CentralCharacterTest (Z.prod Z) (smoothProdCharacter ω η)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem hecke_first_equivariant (h : H) (z : Z) (x y : G) :
    h (z.val * x, y) = (ω z : ℂ)⁻¹ * h (x,y) := by
  have he := h.equivariant (⟨(z.val,1), z.property, Z.one_mem⟩ : Z.prod Z) (x,y)
  change h (z.val * x, 1 * y) = ((ω z * η 1 : Circle) : ℂ)⁻¹ * h (x,y) at he
  simpa using he

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem hecke_second_equivariant (h : H) (z : Z) (x y : G) :
    h (x, z.val * y) = (η z : ℂ)⁻¹ * h (x,y) := by
  have he := h.equivariant (⟨(1,z.val), Z.one_mem, z.property⟩ : Z.prod Z) (x,y)
  change h (1 * x, z.val * y) = ((ω 1 * η z : Circle) : ℂ)⁻¹ * h (x,y) at he
  simpa using he

/-- Fixing the second variable gives a Hecke test for the first character. -/
def heckeColumn (h : H) (y : G) : CentralCharacterTest Z ω := by
  have hl : IsLocallyConstant (fun x => h (x,y)) :=
    h.locallyConstant.comp_continuous (continuous_id.prodMk continuous_const)
  have he := fun z x => hecke_first_equivariant h z x y
  refine ⟨_, hl, ?_, he⟩
  obtain ⟨C,hC,hs⟩ := CentralCharacterTestSupport.exists_support_subset h
  refine ((hC.image continuous_fst).image QuotientGroup.continuous_mk).of_isClosed_subset
    (CentralCharacterTest.isClopen_quotientSupport_of_equivariant (ω := ω) hl he).isClosed
    (quotientSupport_subset_image ?_)
  intro x hx
  obtain ⟨z,hz,c,hc,hzc⟩ := Set.mem_mul.mp (hs (show (x,y) ∈ support (h : G × G → ℂ) from hx))
  exact ⟨z.1, hz.1, c.1, ⟨c,hc,rfl⟩, congrArg Prod.fst hzc⟩

/-- Fixing the first variable gives a Hecke test for the second character. -/
def heckeRow (h : H) (x : G) : CentralCharacterTest Z η := by
  have hl : IsLocallyConstant (fun y => h (x,y)) :=
    h.locallyConstant.comp_continuous (continuous_const.prodMk continuous_id)
  have he := fun z y => hecke_second_equivariant h z x y
  refine ⟨_, hl, ?_, he⟩
  obtain ⟨C,hC,hs⟩ := CentralCharacterTestSupport.exists_support_subset h
  refine ((hC.image continuous_snd).image QuotientGroup.continuous_mk).of_isClosed_subset
    (CentralCharacterTest.isClopen_quotientSupport_of_equivariant (ω := η) hl he).isClosed
    (quotientSupport_subset_image ?_)
  intro y hy
  obtain ⟨z,hz,c,hc,hzc⟩ := Set.mem_mul.mp (hs (show (x,y) ∈ support (h : G × G → ℂ) from hy))
  exact ⟨z.2, hz.2, c.2, ⟨c,hc,rfl⟩, congrArg Prod.snd hzc⟩

variable [T2Space G] [TotallyDisconnectedSpace G]

/-- Compactness modulo the center gives finitely many rows up to scaling. -/
theorem finite_hecke_rows (hZ : Z ≤ Subgroup.center G) (h : H) :
    ∃ s : Finset G, ∀ x, (∀ y, h (x,y) = 0) ∨ ∃ a ∈ s, ∃ c : ℂ, ∀ y, h (x,y) = c * h (a,y) := by
  have hZZ : Z.prod Z ≤ Subgroup.center (G × G) := by
    rw [Subgroup.center_prod]
    exact fun _ hu => ⟨hZ hu.1, hZ hu.2⟩
  obtain ⟨K,hK⟩ := CentralCharacterTest.exists_isBiInvariant hZZ h
  obtain ⟨C,hC,hs⟩ := CentralCharacterTestSupport.exists_support_subset h
  let U := fun a : G => {x : G | (x * a⁻¹, (1 : G)) ∈ K.toSubgroup}
  have ho (a : G) : IsOpen (U a) :=
    K.1.isOpen.preimage ((continuous_id.mul continuous_const).prodMk continuous_const)
  obtain ⟨s,hs'⟩ := (hC.image continuous_fst).elim_finite_subcover U ho (by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change (x * x⁻¹, (1 : G)) ∈ K.toSubgroup
    rw [mul_inv_cancel]
    exact K.toSubgroup.one_mem)
  refine ⟨s, fun x => ?_⟩
  by_cases hx : ∀ y, h (x,y) = 0
  · exact Or.inl hx
  push Not at hx
  obtain ⟨y,hy⟩ := hx
  obtain ⟨z,hz,b,hb,he⟩ := Set.mem_mul.mp (hs (show (x,y) ∈ support (h : G × G → ℂ) from hy))
  obtain ⟨a, ha, hba⟩ := Set.mem_iUnion₂.mp (hs' ⟨b,hb,rfl⟩)
  refine Or.inr ⟨a,ha,(ω ⟨z.1,hz.1⟩ : ℂ)⁻¹, fun t => ?_⟩
  have hb' : h (b.1,t) = h (a,t) := by
    have he' := hK (b.1 * a⁻¹,1) hba 1 K.toSubgroup.one_mem (a,t)
    simpa only [mul_one, Prod.mk_mul_mk, inv_mul_cancel_right, one_mul] using he'
  have he' : z.1 * b.1 = x := congrArg Prod.fst he
  rw [← he', hecke_first_equivariant h ⟨z.1,hz.1⟩, hb']

/-- Any submodule containing the elementary tensors contains every product Hecke test. -/
theorem mem_of_heckeTensor_mem (hZ : Z ≤ Subgroup.center G) (S : Submodule ℂ H)
    (hs : ∀ f g, heckeTensor f g ∈ S) (h : H) : h ∈ S := by
  classical
  obtain ⟨s,hr⟩ := finite_hecke_rows hZ h
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have hz : h = 0 := by
      apply Subtype.ext
      funext p
      have hp : ∀ y, h (p.1,y) = 0 := by simpa using hr p.1
      exact hp p.2
    exact hz ▸ S.zero_mem
  | @insert a s _ ih =>
    obtain ⟨y₀,c,hc⟩ : ∃ y₀ : G, ∃ c : ℂ, ∀ y, h (a,y) - c * (h (a,y₀) * h (a,y)) = 0 := by
      by_cases hz : ∀ y, h (a,y) = 0
      · exact ⟨1,0,fun y => by simp [hz]⟩
      push Not at hz
      obtain ⟨y₀,h₀⟩ := hz
      exact ⟨y₀,(h (a,y₀))⁻¹,fun y => by rw [inv_mul_cancel_left₀ h₀, sub_self]⟩
    let k := c • heckeTensor (heckeColumn h y₀) (heckeRow h a)
    have hk : k ∈ S := S.smul_mem c (hs _ _)
    have he (x y) : (h - k) (x,y) = h (x,y) - c * (h (x,y₀) * h (a,y)) := rfl
    suffices h - k ∈ S from (S.sub_mem_iff_left hk).mp this
    apply ih
    intro x
    rcases hr x with hx | ⟨b,hb,d,hd⟩
    · exact Or.inl fun y => by rw [he, hx, hx, zero_mul, mul_zero, sub_zero]
    have hr' (y) : (h - k) (x,y) = d * (h - k) (b,y) := by
      rw [he, he, hd, hd]
      ring
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl fun y => by rw [hr', he, hc, mul_zero]
    exact Or.inr ⟨b,hb,d,hr'⟩

theorem span_heckeTensor (hZ : Z ≤ Subgroup.center G) :
    Submodule.span ℂ (Set.range (fun p : CentralCharacterTest Z ω × CentralCharacterTest Z η =>
      heckeTensor p.1 p.2)) = ⊤ := by
  apply top_unique
  intro h _
  apply mem_of_heckeTensor_mem hZ
  intro f g
  apply Submodule.subset_span
  exact ⟨(f,g),rfl⟩

/-- Specialization to the conjugated tensors in the local trace formula. -/
theorem mem_of_heckeTensorConj_mem (hZ : Z ≤ Subgroup.center G)
    (S : Submodule ℂ (CentralCharacterTest (Z.prod Z) (smoothProdCharacter ω (smoothInvCharacter ω))))
    (hs : ∀ f g, heckeTensorConj f g ∈ S) (h : CentralCharacterTest (Z.prod Z)
      (smoothProdCharacter ω (smoothInvCharacter ω))) : h ∈ S := by
  refine mem_of_heckeTensor_mem hZ S (fun f g => ?_) h
  have hinv : smoothInvCharacter (smoothInvCharacter ω) = ω := by
    cases ω
    simp [smoothInvCharacter]
  obtain ⟨g',hg'⟩ : ∃ g' : CentralCharacterTest Z ω, heckeConj g' = g := by
    have hc : (fun x => (starRingEnd ℂ) (g x)) ∈ CentralCharacterTest.submodule Z
        (smoothInvCharacter (smoothInvCharacter ω)) := (heckeConj g).property
    rw [hinv] at hc
    let g' : CentralCharacterTest Z ω := ⟨_,hc⟩
    have he (x : G) : g' x = (starRingEnd ℂ) (g x) := rfl
    exact ⟨g',Subtype.ext (funext fun x => by simp [he])⟩
  rw [← hg']
  exact hs f g'

end Langlands.TraceFormula.Ordinary.LocalTrace
