import Langlands.ClassFieldTheory.Local.FiniteTowerCohomology
import Langlands.ClassFieldTheory.Global.CompletionTower
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.LocalUnits

/-! # Torsion factor sets over an unramified subextension -/

noncomputable section
universe u

open CategoryTheory groupCohomology NumberField IsDedekindDomain

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open ClassFieldTheory.Local ClassFieldTheory.Global Global.AdelicFunctoriality
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

section Descent

variable {G H R : Type u} [Group G] [Group H] [CommRing R]
    (d : G →* H) {A : Rep.{u} R G} {B : Rep.{u} R H}
    (c : cocycles₂ A)
    (hc : ∀ g h g' h', d g = d g' → d h = d h' → c (g,h) = c (g',h'))

include hc in
/-- Constancy on fibres of a quotient forces the values of a two-cocycle
to be fixed by its kernel. -/
theorem cocycle_values_fixed (p : G × G) (g : d.ker) : A.ρ g (c p) = c p := by
  obtain ⟨h,j⟩ := p
  have e : d g = d 1 := (MonoidHom.mem_ker.mp g.2).trans (map_one d).symm
  have H := (mem_cocycles₂_iff c).mp c.2
  apply add_right_cancel (b := c (1, h * j))
  have k := H g h j
  rw [hc (g * h) j (1 * h) j (by rw [map_mul, e, ← map_mul]) rfl,
    hc g h 1 h e rfl, hc g (h * j) 1 (h * j) e rfl, H 1 h j, map_one, Module.End.one_apply] at k
  exact k.symm

include hc in
/-- Descend a cocycle constant on fibres along an injection of coefficient
modules, provided its values lie in the image. -/
theorem descend_two (hd : Function.Surjective d) (i : Rep.res d B ⟶ A)
    (hi : Function.Injective i.hom) (hr : ∀ p, c p ∈ Set.range i.hom) :
    ∃ y : cocycles₂ B, ∀ g h, i.hom (y (d g,d h)) = c (g,h) := by
  choose s hs using (show ∀ x, ∃ g, d g = x from hd)
  choose b hb using fun p : H × H => hr (s p.1, s p.2)
  have h (g j : G) : i.hom (b (d g,d j)) = c (g,j) :=
    (hb _).trans (hc _ _ _ _ (hs (d g)) (hs (d j)))
  have hy : b ∈ cocycles₂ B := by
    rw [mem_cocycles₂_iff]
    intro x y z
    obtain ⟨g, rfl⟩ := hd x
    obtain ⟨j, rfl⟩ := hd y
    obtain ⟨l, rfl⟩ := hd z
    apply hi
    have e (a : B) : i.hom (B.ρ (d g) a) = A.ρ g (i.hom a) := Rep.hom_comm_apply i g a
    rw [map_add, map_add, ← map_mul, ← map_mul, e, h, h, h, h]
    exact (mem_cocycles₂_iff c).mp c.2 g j l
  exact ⟨⟨b, hy⟩, h⟩

theorem two_map_eq (i : Rep.res d B ⟶ A) (y : cocycles₂ B)
    (h : ∀ g h, i.hom (y (d g,d h)) = c (g,h)) :
    groupCohomology.map d i 2 (H2π B y) = H2π A c := by
  rw [H2π_comp_map_apply]
  apply congrArg (H2π A)
  exact Subtype.ext (funext fun p => h p.1 p.2)

end Descent

section Tower

variable (K L M : Type u) [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] [Normal K L] [FiniteDimensional K M] [IsGalois K M]

/-- A unit-valued cocycle factoring through the Galois group of the
intermediate field comes from a cocycle of units of that field. -/
theorem descend_unit_two (c : cocycles₂ (unitsRepresentation K M))
    (hc : ∀ g h g' h' : Gal(M/K), g.restrictNormal L = g'.restrictNormal L →
      h.restrictNormal L = h'.restrictNormal L → c (g,h) = c (g',h')) :
    ∃ b : cocycles₂ (unitsRepresentation K L), ∀ g h : Gal(M/K),
      unitInclusionLinear L M (b (g.restrictNormal L,h.restrictNormal L)) = c (g,h) := by
  let d : Gal(M/K) →* Gal(L/K) := AlgEquiv.restrictNormalHom L
  have hd : Function.Surjective d := AlgEquiv.restrictNormalHom_surjective _
  let i := inflationCoefficients K L M
  have hi : Function.Injective i.hom := fun a b h =>
    towerInvariantUnitInclusion_injective K L M (Subtype.ext h)
  have hr (p) : c p ∈ Set.range i.hom := by
    obtain ⟨x, hx⟩ := towerInvariantUnitInclusion_surjective K L M
      ⟨c p, cocycle_values_fixed d c hc p⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  exact descend_two d c hc hd i hi hr

/-- If the smaller field kills the classes of torsion-valued cocycles, the
larger one kills every such cocycle constant on restriction fibres. -/
theorem two_zero_in_tower (c : cocycles₂ (unitsRepresentation K M))
    (hc : ∀ g h g' h' : Gal(M/K), g.restrictNormal L = g'.restrictNormal L →
      h.restrictNormal L = h'.restrictNormal L → c (g,h) = c (g',h'))
    {n : ℕ} (ht : ∀ p, n • c p = 0)
    (hz : ∀ b : cocycles₂ (unitsRepresentation K L), (∀ p, n • b p = 0) →
      H2π _ b = 0) :
    H2π _ c = 0 := by
  obtain ⟨b, hb⟩ := descend_unit_two K L M c hc
  have ht' (p) : n • b p = 0 := by
    obtain ⟨x,y⟩ := p
    have hd : Function.Surjective (AlgEquiv.restrictNormalHom L : Gal(M/K) →* Gal(L/K)) :=
      AlgEquiv.restrictNormalHom_surjective _
    obtain ⟨g, rfl⟩ := hd x
    obtain ⟨h, rfl⟩ := hd y
    apply towerInvariantUnitInclusion_injective K L M
    apply Subtype.ext
    change unitInclusionLinear L M (n • b (g.restrictNormal L, h.restrictNormal L)) =
      unitInclusionLinear L M 0
    rw [map_nsmul, hb, ht, map_zero]
  rw [← two_map_eq (AlgEquiv.restrictNormalHom L) c (inflationCoefficients K L M) b hb,
    hz b ht', map_zero]

end Tower

section Unramified

open Global.CompletionPadic
variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
  [w.asIdeal.LiesOver v.asIdeal]

/-- A torsion-valued two-cocycle of an unramified extension of completions
represents zero, since its values are valuation units. -/
theorem torsion_unramified_two (he : w.asIdeal.ramificationIdx (𝓞 F) = 1)
    {n : ℕ} (hn : n ≠ 0)
    (c : cocycles₂ (unitsRepresentation (v.adicCompletion F) (w.adicCompletion E)))
    (ht : ∀ p, n • c p = 0) :
    H2π _ c = 0 := by
  let d := MonoidHom.id Gal(w.adicCompletion E/v.adicCompletion F)
  let i := localUnitsInclusion v w
  have hi : Function.Injective i.hom := by
    intro a b h
    have h' : ((@Additive.toMul (localUnits w) a : localUnits w) : (w.adicCompletion E)ˣ) =
        ((@Additive.toMul (localUnits w) b : localUnits w) : (w.adicCompletion E)ˣ) := h
    exact congrArg Additive.ofMul (Subtype.ext h')
  have hr (p) : c p ∈ Set.range i.hom := by
    have hx := congrArg (unitsExponentMorphism v w).hom (ht p)
    rw [map_nsmul, map_zero] at hx
    have hy : (unitsExponentMorphism v w).hom (c p) = 0 := by
      change n • (_ : ULift.{u} ℤ) = 0 at hx
      have hh := congrArg (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ) hx
      rw [map_nsmul, map_zero, nsmul_eq_mul] at hh
      exact ULift.ext ((mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr hn))
    have hu : unitsExponent w (@Additive.toMul (w.adicCompletion E)ˣ (c p)) = 1 :=
      Multiplicative.toAdd.injective (congrArg ULift.down hy)
    exact ⟨(Additive.ofMul (⟨@Additive.toMul (w.adicCompletion E)ˣ (c p), hu⟩ : localUnits w) :
      Additive (localUnits w)), rfl⟩
  obtain ⟨b, hb⟩ := descend_two (B := localUnitsRepresentation v w) d c
    (fun _ _ _ _ e f => congrArg (fun p => c p) (Prod.ext e f)) Function.surjective_id i hi hr
  have hb0 : H2π _ b = 0 := (ModuleCat.isZero_iff_subsingleton.mp
    (GaloisCohomology.isZero_H2_localUnits_of_ramificationIdx v w he)).elim _ _
  rw [← two_map_eq (B := localUnitsRepresentation v w) d c i b hb, hb0, map_zero]

end Unramified

end Langlands.Stabilization.TwistedElliptic.Adelic
