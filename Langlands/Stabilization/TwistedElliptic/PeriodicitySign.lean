import Langlands.Stabilization.TwistedElliptic.PeriodicityTest
import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalProof
import Langlands.Stabilization.TwistedElliptic.OrbitalSignReduction
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof
import Langlands.GroupScheme.Rational.QuasiSplitInnerFormModelUniqueProof
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Sign invariance under finite shifts in a normal enlargement -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison Endoscopy.SimultaneousTransfer
open OrbitalSign AdelicGroupPoints
open private OrbitalSign.adjoint_map OrbitalSign.restrict_inner OrbitalSign.projected_map
  from Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalProof

universe u

namespace Periodicity

section Local

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (CommRingCat.of k))} {θ : G ≅ G}

/-- An intertwining isomorphism carries a preserved Borel pair to one for the
other twisted adjoint. -/
theorem quasiSemisimple_intertwine {d p : rationalPoints G} (e : G ≅ G)
    (he : e.hom ≫ (adjointAt θ p).hom = (adjointAt θ d).hom ≫ e.hom)
    (hd : IsQuasiSemisimple θ d) : IsQuasiSemisimple θ p := by
  let bc := GroupScheme.baseChange (toAlgebraicClosure k)
  let i := bc.mapIso e
  have hi : i.hom ≫ bc.map (adjointAt θ p).hom = bc.map (adjointAt θ d).hom ≫ i.hom := by
    change bc.map e.hom ≫ _ = _ ≫ bc.map e.hom
    rw [← Functor.map_comp, he, Functor.map_comp]
  obtain ⟨B, T, b, t, ⟨hb, ht, f, hf⟩, hb', ht'⟩ := hd
  refine ⟨B, T, b ≫ i.hom, t ≫ i.hom,
    ⟨hb.comp_iso i, ht.comp_iso i, f, by rw [← Category.assoc, hf]⟩, ?_, ?_⟩
  · rw [Category.assoc, hi, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ hb'
  · rw [Category.assoc, hi, ← Category.assoc]
    exact RationalQuasiSemisimple.range_comp_congr _ ht'

variable [CharZero k]

set_option maxHeartbeats 1200000 in
/-- Twisted conjugation by an element of a normal enlargement preserves existence
and value of the local finite sign. -/
theorem hasFiniteSign_conj {φ : H ≅ H} {j : G ⟶ H} [Mono j.hom.hom]
    (hn : (SubgroupFunctor.range j).IsNormal) (hj : j ≫ φ.hom = θ.hom ≫ j)
    (p d : rationalPoints G) (x : rationalPoints H)
    (hx : d ≫ j.hom.hom = (rationalTwist φ).conj x (p ≫ j.hom.hom))
    {s : ℤˣ} (hp : HasFiniteSign θ p s) : HasFiniteSign θ d s := by
  obtain ⟨e, he⟩ := OrbitalSign.restrict_inner j hn x
  have ha : e.hom ≫ (adjointAt θ p).hom = (adjointAt θ d).hom ≫ e.hom := by
    have hr : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
    apply hr.hom_ext
    rw [Category.assoc, Category.assoc, he, OrbitalSign.adjoint_map hj p, ← Category.assoc e.hom,
      he, ← Category.assoc (adjointAt θ d).hom, OrbitalSign.adjoint_map hj d, hx, Category.assoc,
      Category.assoc, adjointAt_conj]
  obtain ⟨h, hq, -⟩ := id hp
  have ha' : e.symm.hom ≫ (adjointAt θ d).hom = (adjointAt θ p).hom ≫ e.symm.hom := by
    apply (cancel_epi e.hom).mp
    rw [Iso.symm_hom, Iso.hom_inv_id_assoc, ← Category.assoc, ha, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  obtain ⟨r, hr⟩ := exists_hasFiniteSign neutralReductive h
    (quasiSemisimple_intertwine e.symm ha' hq)
  suffices s = r by rwa [this]
  apply HasFiniteSign.eq_of_iso quasiSplitInnerFormModelUnique hp hr
  intro _ _
  have hfull := (full h θ p).represents.comp_iso e.symm
  rw [fixed_comap_inv e.symm (adjointAt θ p).hom (adjointAt θ d).hom ha] at hfull
  exact ⟨(IdentityComponent.mapIso ((full h θ d).represents.isoOfIsRepresentedBy hfull)).symm⟩

end Local

variable {F : Type u} [Field F] [NumberField F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {φ : H ≅ H} {j : G ⟶ H}

variable {K : Type u} [Field K] [Algebra F K]

set_option maxHeartbeats 1400000 in
theorem projected_hasFiniteSign [CharZero K] [Mono j.hom.hom]
    (hn : (SubgroupFunctor.range j).IsNormal) (hj : j ≫ φ.hom = θ.hom ≫ j)
    {x : AdelicGroupPoints F H} {δ ε : AdelicGroupPoints F G} (ρ : 𝔸[F] →ₐ[F] K)
    (hx : map F G H j δ = x⁻¹ * map F G H j ε * map F H H φ.hom x)
    {s : ℤˣ} (h : HasFiniteSign ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G ρ ε)) s) :
    HasFiniteSign ((GroupScheme.baseChange (baseMap F K)).mapIso θ)
      ((baseChangeCoeffEquiv F K G).symm (Lie.affineMap G ρ δ)) s := by
  let bc := GroupScheme.baseChange (baseMap F K)
  have hr : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨inferInstance, rfl⟩
  have : Mono (bc.map j).hom.hom := (hr.baseChange (baseMap F K)).1
  have hn' : (SubgroupFunctor.range (bc.map j)).IsNormal := by
    rw [SubgroupFunctor.range_baseChangeHom]
    exact hn.baseChange _
  have ht : bc.map j ≫ (bc.mapIso φ).hom = (bc.mapIso θ).hom ≫ bc.map j := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp, hj]
  refine hasFiniteSign_conj hn' ht _ _
    ((baseChangeCoeffEquiv F K H).symm (Lie.affineMap H ρ x)) ?_ h
  change δ ≫ j.hom.hom = x⁻¹ * (ε ≫ j.hom.hom) * (x ≫ φ.hom.hom.hom) at hx
  rw [OrbitalSign.projected_map, OrbitalSign.projected_map, hx, projected_conjugate]

variable [IsAffine G.X.left] [IsAffine H.X.left]

/-- For a translating element trivial at infinity, the real signs stay fixed and
all finite sign witnesses can be reused. -/
theorem hasSign_conj (hc : IsClosedSubgroup j) (hn : (SubgroupFunctor.range j).IsNormal)
    (hj : j ≫ φ.hom = θ.hom ≫ j) {g : AdelicGroupPoints F H} (hg : infinite F H g = 1)
    {x y : AdelicGroupPoints F G} (he : map F G H j y = g⁻¹ * map F G H j x * map F H H φ.hom g)
    {s : ℤˣ} (h : HasSign θ x s) : HasSign θ y s := by
  have : Mono j.hom.hom := hc.mono_overHom
  obtain ⟨a, b, ha, hb, hf, hs⟩ := h
  refine ⟨a, b, fun v => ?_, fun w => ?_, hf, hs⟩
  · have : CharZero (FiniteCompletion F v) :=
      charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
    exact projected_hasFiniteSign (K := FiniteCompletion F v) hn hj
      (adeleProjection F (.inr v)) he (ha v)
  · have hinf : atInfinitePlace F G w.val y = atInfinitePlace F G w.val x := by
      rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite,
        infinite_eq j hc φ hg he]
    unfold OrbitalSign.real
    rw [hinf]
    exact hb w

/-- Sign invariance includes the default value if the product predicate has no witness. -/
theorem value_conj (hc : IsClosedSubgroup j) (hn : (SubgroupFunctor.range j).IsNormal)
    (hj : j ≫ φ.hom = θ.hom ≫ j) {g : AdelicGroupPoints F H} (hg : infinite F H g = 1)
    {x y : AdelicGroupPoints F G} (he : map F G H j y = g⁻¹ * map F G H j x * map F H H φ.hom g) :
    OrbitalSign.value θ y = OrbitalSign.value θ x := by
  have h : HasSign θ y = HasSign θ x := by
    funext s
    apply propext
    exact ⟨hasSign_conj hc hn hj (g := g⁻¹) (by rw [map_inv, hg, inv_one])
      (by rw [he, map_inv]; group), hasSign_conj hc hn hj hg he⟩
  unfold OrbitalSign.value
  rw [h]

end Periodicity

end Langlands.Stabilization.TwistedElliptic
