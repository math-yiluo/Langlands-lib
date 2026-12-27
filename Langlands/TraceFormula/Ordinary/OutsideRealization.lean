import Langlands.TraceFormula.Ordinary.OutsideCosetProduct
import Langlands.TraceFormula.Ordinary.OutsideSphericalStar

/-! # Realization on the whole outside Hecke algebra from one-place values -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

section Level
variable {B : Type*} [Group B] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : _root_.Representation ℂ B H} {W : Submodule ℂ H} {c : B → ℂ} {A K : Subgroup B}

private theorem level_value (hc : HasSphericalCharacter ρ K A c W)
    {x : H} (hx : x ∈ W) (hne : x ≠ 0) (hf : ∀ k ∈ K, ρ k x = x)
    {g : B} (hg : g ∈ A) (hk : g ∈ K) : c g = 1 := by
  have ht : IsDoubleCosetTransversal K g {g} := by
    refine ⟨fun a ha => ⟨1, K.one_mem, 1, K.one_mem, by simpa using ha⟩, ?_⟩
    intro u hu v hv
    exact ⟨g, ⟨Finset.mem_singleton_self _, K.mul_mem (K.inv_mem hk)
      (K.mul_mem (K.mul_mem hu hk) hv)⟩, fun a ha => Finset.mem_singleton.mp ha.1⟩
  have he := hc g hg _ ht x hx hf
  rw [Finset.sum_singleton, hf g hk] at he
  exact smul_left_injective ℂ hne (he.symm.trans (one_smul ℂ x).symm)

end Level

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {V : Finset (FinitePlace F)} {U : HeckeSpectrum F G}
  {L : AdelicLevels F G} {p : U.Family V}

local notation "A" => AdelicGroupPoints F G
local notation "K₀" => CanonicalSelectedTrace.outside (G := G) U.K V
local notation "B" => awayPoints F G V
local notation "J" => {v : FinitePlace F // v ∉ V}

/-- The finite set of outside coordinates of an adele which are off the level. -/
def nonLevelPlaces (L : AdelicLevels F G) (V : Finset (FinitePlace F)) (g : A) :
    Finset {v : FinitePlace F // v ∉ V} :=
  let h : {v : FinitePlace F | atPlace F G (.inr v) g ∉ L.L v}.Finite := L.eventual g
  (h.preimage (Subtype.val_injective (p := fun v => v ∉ V)).injOn).toFinset

variable [LocallyOfFiniteType G.X.hom]

private theorem outside_transversal_of_level (hK : L.L = U.K) (z : A) (hz : z ∈ B) :
    ∃ t, IsDoubleCosetTransversal K₀ z t := by
  rw [← hK]
  refine outside_transversal L.L V ?_ L.eventual z hz
  rw [← L.away_eq]
  exact (L.away V).isCompact.image continuous_subtype_val

section Product
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ρ : _root_.Representation ℂ (AdelicGroupPoints F G) H} {W : Submodule ℂ H}
  {c : AdelicGroupPoints F G → ℂ} {x : H}

private theorem selected_prod (hK : L.L = U.K) (hc : HasSphericalCharacter ρ K₀ B c W)
    (hx : x ∈ W) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x)
    (he : ∀ v (hv : v ∉ V) a, c (atOnePlace F G v a) = U.eval v (p.value v hv) a)
    (s : Finset J) (g : A) (hg : g ∈ B)
    (hgK : ∀ w : J, w ∉ s → atPlace F G (.inr w.val) g ∈ U.K w.val) :
    c g = ∏ v ∈ s, U.eval v.val (p.value v.val v.property) (atPlace F G (.inr v.val) g) := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    rw [Finset.prod_empty]
    exact level_value hc hx hne hf hg ⟨hg.1, hg.2, fun v hv => hgK ⟨v, hv⟩ (Finset.notMem_empty _)⟩
  | @insert v s hv ih =>
    let a := atPlace F G (.inr v.val) g
    let u := ofPlace F G (.inr v.val) a
    let z := u⁻¹ * g
    have hu : u ∈ B := ofPlace_mem_away v.property a
    have hz : z ∈ B := (B).mul_mem ((B).inv_mem hu) hg
    have hzv : atPlace F G (.inr v.val) z = 1 := by
      simp only [z, u, map_mul, map_inv, atPlace_ofPlace_same, a, inv_mul_cancel]
    have hzw (w : J) (hw : w ≠ v) : atPlace F G (.inr w.val) z = atPlace F G (.inr w.val) g := by
      have hn : (Sum.inr w.val : Place F) ≠ Sum.inr v.val :=
        fun h => hw (Subtype.ext (Sum.inr.inj h))
      rw [show z = u⁻¹ * g from rfl, map_mul, map_inv, show u = _ from rfl,
        atPlace_ofPlace_of_ne _ _ _ _ hn, inv_one, one_mul]
    have hzK (w : J) (hw : w ∉ s) : atPlace F G (.inr w.val) z ∈ U.K w.val := by
      by_cases e : w = v
      · subst w
        rw [hzv]
        exact (U.K _).one_mem
      rw [hzw w e]
      exact hgK w (by simp [hw, e])
    obtain ⟨r, hr⟩ := (U.character v.val (fun h => v.property (p.good h)) (p.value v.val v.property)).1 a
    obtain ⟨t, ht⟩ := outside_transversal_of_level hK z hz
    have hm := (separated_place v.property a r hzv ht).eigenvalue
      (U.transversal_ofPlace v.property hr) ht hc hx hne hf hu hz
    change c (u * (u⁻¹ * g)) = c (ofPlace F G (.inr v.val) a) * c z at hm
    rw [mul_inv_cancel_left, ← atOnePlace_eq_ofPlace, he _ v.property, ih z hz hzK] at hm
    rw [hm, Finset.prod_insert hv]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    rw [hzw w (ne_of_mem_of_not_mem hw hv)]

theorem selected_finprod (hK : L.L = U.K) (hc : HasSphericalCharacter ρ K₀ B c W)
    (hx : x ∈ W) (hne : x ≠ 0) (hf : ∀ k ∈ K₀, ρ k x = x)
    (he : ∀ v (hv : v ∉ V) a, c (atOnePlace F G v a) = U.eval v (p.value v hv) a)
    (g : A) (hg : g ∈ B) :
    c g = ∏ᶠ v : J, U.eval v.val (p.value v.val v.property) (atPlace F G (.inr v.val) g) := by
  have hgK (w : J) (hw : w ∉ nonLevelPlaces L V g) : atPlace F G (.inr w.val) g ∈ U.K w.val := by
    rw [← hK]
    simpa [nonLevelPlaces] using hw
  rw [selected_prod hK hc hx hne hf he (nonLevelPlaces L V g) g hg hgK]
  symm
  apply finprod_eq_prod_of_mulSupport_subset
  intro v hv
  by_contra h
  apply hv
  have hb := fun h => v.property (p.good h)
  have hi := U.biinvariant v.val hb (p.value v.val v.property) 1 _ (hgK v h) 1 (U.K _).one_mem
  simpa only [mul_one, U.normalized v.val hb] using hi

end Product

variable {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {hG : IsConnectedReductive G} {π : UnitaryClass.{0,0} (normOneSubgroup F G)}
  {χ : L.Character V} {ν : CanonicalInfinitesimalCharacter F G hs}

theorem realizes_of_single (hK : L.L = U.K)
    (hl : π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, χ)))
    (he : ∀ v (hv : v ∉ V) g, AdelicLevels.localValue χ v g = U.eval v (p.value v hv) g) :
    AdelicLevels.Realizes χ p := by
  obtain ⟨x, hx, hn, hf, -⟩ := hl.2.1
  have hc := hl.2.2.2
  rw [hK] at hc hf
  refine ⟨hK, he, fun g => ?_⟩
  have e := selected_finprod hK hc hx hn hf (p := p) he g.val g.property
  simpa only [heckeLabel, awayHeckeValue, dite_eq_left g.property] using e

theorem existsUnique_realizes (hS : U.SatakeSurjective) (hg : U.bad ⊆ V) (hK : L.L = U.K)
    (hl : π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, χ))) :
    ∃! q : U.Family V, AdelicLevels.Realizes χ q := by
  obtain ⟨x, hx, hn, hf, -⟩ := hl.2.1
  have hc := hl.2.2.2
  rw [hK] at hc hf
  obtain ⟨q, _, he⟩ := exists_spherical hS hg (π.model.inflated_norm hG) hc hx hn hf
  have hq : AdelicLevels.Realizes χ q := realizes_of_single hK hl he
  refine ⟨q, hq, fun r hr => ?_⟩
  have eq : r.value = q.value := by
    funext v hv
    apply U.separates v (fun h => hv (hg h))
    funext a
    exact (hr.single v hv a).symm.trans (hq.single v hv a)
  cases r
  cases q
  congr

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
