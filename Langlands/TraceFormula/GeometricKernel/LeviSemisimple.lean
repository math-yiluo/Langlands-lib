import Langlands.TraceFormula.GeometricKernel.Jordan
import Langlands.TraceFormula.GeometricKernel.SemisimplePartTransport
import Langlands.TraceFormula.GeometricKernel.UnipotentLimit
import Langlands.TraceFormula.TwistedParabolic.StableCocharacter
import Langlands.GroupScheme.Dynamic.RationalFiltrationSeries
import Langlands.GroupScheme.Rational.NoProperPseudoParabolicSplitTorusCentralReduction

/-! # Quasi-semisimple parts along the unipotent radical, from the standard Levi -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme Endoscopy.SimultaneousTransfer TwistedParabolic Dynamic.GradedCoordinates

section Cocharacter

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- On rational points, an inner automorphism acts by conjugation. -/
theorem map_innerIso_hom (c p : rationalPoints G) :
    rationalPoints.map (G.innerIso c).hom p = c * p * c⁻¹ := by
  rw [rationalPoints.map_apply, comp_innerIso_hom, constantPoint_self]

/-- Suppose that `θ` moves every value of the cocharacter `χ` only by a central factor and that
quasi-semisimple parts are unique. Then the quasi-semisimple part of a rational point of the
centralizer of `χ` lies in that centralizer. -/
theorem semisimplePart_mem_centralizer [Infinite F] [IsAffine G.X.left] (θ : G ≅ G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (huniq : ∀ d : rationalPoints G, ∃! s, IsSemisimplePart θ d s)
    (hχ : ∀ (U : Over (Spec (CommRingCat.of F))) (t : U ⟶ (Gm (Spec (CommRingCat.of F))).X)
      (x : U ⟶ G.X), Commute x ((t ≫ χ.hom.hom)⁻¹ * ((t ≫ χ.hom.hom) ≫ θ.hom.hom.hom)))
    {m s : rationalPoints G} (hm : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
    (hs : IsSemisimplePart θ m s) :
    s ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
  refine mem_dynamicCentralizer_of_forall_commute χ fun t => ?_
  have hc := NoProperPseudoParabolicSplitTorusCentral.commute_of_mem_centralizer χ hm t
  have h := hs.map_of_comm (G.innerIso (t ≫ χ.hom.hom)) (innerIso_comp_hom_comm θ χ hχ t)
  rw [map_innerIso_hom, map_innerIso_hom, hc.eq, mul_inv_cancel_right] at h
  exact (mul_inv_eq_iff_eq_mul.1 ((huniq m).unique h hs)).symm

end Cocharacter

section Fixed

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The fixed-point property behind the Levi case. Let `u * s = s * θ(u)` be a decomposition with
`s` twisted semisimple, `u` unipotent and `u` in the centralizer of `χ`, and let `x` be a rational
point. Put `β(y) = s * θ(y) * s⁻¹`. If `e = (u⁻¹ * x * u)⁻¹ * β(x)` lies in the unipotent subgroup
of `χ` and is fixed by `β`, then `x` is fixed by `β`. -/
theorem fixed_of_twistedDefect_fixed (θ : G ≅ G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (huniq : ∀ d : rationalPoints G, ∃! s, IsSemisimplePart θ d s)
    {s u x e : rationalPoints G} (hss : TwistedSemisimple θ s)
    (huM : u ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _))) (hu : IsUnipotentSection u)
    (hus : u * s = s * rationalPoints.mapEquiv θ u)
    (he : e = (u⁻¹ * x * u)⁻¹ * (s * rationalPoints.mapEquiv θ x * s⁻¹))
    (heN : e ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
    (hfix : s * rationalPoints.mapEquiv θ e * s⁻¹ = e) :
    s * rationalPoints.mapEquiv θ x * s⁻¹ = x := by
  have hθu : rationalPoints.mapEquiv θ u = s⁻¹ * u * s := by
    calc rationalPoints.mapEquiv θ u = s⁻¹ * (s * rationalPoints.mapEquiv θ u) := by group
      _ = s⁻¹ * (u * s) := by rw [hus]
      _ = s⁻¹ * u * s := by group
  have hθe : rationalPoints.mapEquiv θ e = s⁻¹ * e * s := by
    calc rationalPoints.mapEquiv θ e = s⁻¹ * (s * rationalPoints.mapEquiv θ e * s⁻¹) * s := by
          group
      _ = s⁻¹ * e * s := by rw [hfix]
  have h1 : IsSemisimplePart θ (u * s) s := ⟨hss, u, hu, rfl, hus⟩
  have h2 := h1.twistedConj x
  have h3 : IsSemisimplePart θ (x⁻¹ * (u * s) * rationalPoints.mapEquiv θ x) s := by
    refine ⟨hss, u * e, isUnipotentSection_mul_of_mem_unipotent χ huM heN hu, ?_, ?_⟩
    · rw [he]
      group
    · rw [map_mul, hθu, hθe, he]
      group
  have hst := (huniq _).unique h3 h2
  calc s * rationalPoints.mapEquiv θ x * s⁻¹
      = x * (x⁻¹ * s * rationalPoints.mapEquiv θ x) * s⁻¹ := by group
    _ = x * s * s⁻¹ := by rw [← hst]
    _ = x := by group

end Fixed

/-- **The Levi case.** For a rational point `m` of the standard Levi subgroup of a twisted
standard parabolic and a rational point `n` of its unipotent radical, the quasi-semisimple part
of `m * n` is the twisted conjugate of that of `m` by a rational point of the radical. -/
theorem leviSemisimpleConjugacy_of_unique {F : Type w} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm)
    (huniq : ∀ d : rationalPoints G, ∃! s, IsSemisimplePart θ d s) :
    ∀ m ∈ standardLeviPoints i ν (roots b.perm I),
    ∀ n ∈ standardUnipotentPoints i ν (roots b.perm I),
    ∀ s t : rationalPoints G, IsSemisimplePart θ m s → IsSemisimplePart θ (m * n) t →
      ∃ r ∈ standardUnipotentPoints i ν (roots b.perm I),
        t = r⁻¹ * s * rationalPoints.mapEquiv θ r := by
  intro m hm n hn s t hs ht
  obtain ⟨χ, -, hM, hN, hχ⟩ := b.exists_dynamic_of_index hG hi hν I
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have hm' : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hM]
    exact hm
  have hN0 : ∀ p : rationalPoints G,
      p ∈ standardUnipotentPoints i ν (roots b.perm I) ↔ p ∈ rationalFiltration G χ 0 := by
    intro p
    rw [rationalFiltration_zero, ← hN]
  have hU0 : ∀ p : rationalPoints G,
      p ∈ rationalFiltration G χ 0 → p ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) := by
    intro p hp
    rwa [← rationalFiltration_zero]
  -- The quasi-semisimple and unipotent parts of `m` lie in the Levi subgroup.
  have hsM := semisimplePart_mem_centralizer θ χ huniq hχ hm' hs
  obtain ⟨hss, u, hu, hmu, hms⟩ := hs
  have huM : u ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    have hum : u = m * s⁻¹ := by
      rw [hmu]
      group
    rw [hum]
    exact mul_mem hm' (inv_mem hsM)
  have hus : u * s = s * rationalPoints.mapEquiv θ u := hmu.symm.trans hms
  have hθu : rationalPoints.mapEquiv θ u = s⁻¹ * u * s := by
    calc rationalPoints.mapEquiv θ u = s⁻¹ * (s * rationalPoints.mapEquiv θ u) := by group
      _ = s⁻¹ * (u * s) := by rw [hus]
      _ = s⁻¹ * u * s := by group
  -- The steps of the rational filtration are stable under `θ` and under the Levi subgroup.
  have hc : ∀ g, g ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) →
      g ∈ (torusCentralizer χ).carrier (Over.mk (𝟙 _)) := by
    intro g hg
    rwa [torusCentralizer_gm_eq_dynamicCentralizer]
  have hθF : ∀ j (p : rationalPoints G), p ∈ rationalFiltration G χ j →
      rationalPoints.mapEquiv θ p ∈ rationalFiltration G χ j :=
    fun j p hp => comp_mem_rationalFiltration θ χ (isEquivariant_conjugation θ χ hχ) hp
  have hconj : ∀ g, g ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) →
      ∀ j (p : rationalPoints G), p ∈ rationalFiltration G χ j →
        g * p * g⁻¹ ∈ rationalFiltration G χ j :=
    fun g hg j p hp => conj_mem_rationalFiltration G χ (hc g hg) hp
  obtain ⟨dims, 𝓕, h𝓕⟩ := exists_centralSeriesCoordinates G χ hG.smooth
  have hstep : ∀ j (y : rationalFiltration G χ 0),
      y ∈ 𝓕.step j ↔ (y : rationalPoints G) ∈ rationalFiltration G χ j := by
    intro j y
    rw [h𝓕 j, Subgroup.mem_subgroupOf]
  -- The two endomorphisms `β(y) = s * θ(y) * s⁻¹` and `α(y) = u⁻¹ * y * u`.
  let fβ : rationalPoints G →* rationalPoints G :=
    (MulAut.conj s).toMonoidHom.comp (rationalPoints.mapEquiv θ).toMonoidHom
  have hfβ : ∀ j (p : rationalPoints G), p ∈ rationalFiltration G χ j →
      fβ p ∈ rationalFiltration G χ j :=
    fun j p hp => hconj s hsM j _ (hθF j p hp)
  let β : rationalFiltration G χ 0 →* rationalFiltration G χ 0 :=
    (fβ.comp (rationalFiltration G χ 0).subtype).codRestrict _ fun y => hfβ 0 y y.2
  have hβ : ∀ y : rationalFiltration G χ 0,
      (β y : rationalPoints G) = s * rationalPoints.mapEquiv θ y * s⁻¹ := fun y => rfl
  let fα : rationalPoints G →* rationalPoints G := (MulAut.conj u⁻¹).toMonoidHom
  have hfα : ∀ j (p : rationalPoints G), p ∈ rationalFiltration G χ j →
      fα p ∈ rationalFiltration G χ j :=
    fun j p hp => hconj u⁻¹ (inv_mem huM) j p hp
  let α : rationalFiltration G χ 0 →* rationalFiltration G χ 0 :=
    (fα.comp (rationalFiltration G χ 0).subtype).codRestrict _ fun y => hfα 0 y y.2
  have hα : ∀ y : rationalFiltration G χ 0, (α y : rationalPoints G) = u⁻¹ * y * u := by
    intro y
    change u⁻¹ * (y : rationalPoints G) * u⁻¹⁻¹ = _
    rw [inv_inv]
  have hPβ : 𝓕.Preserves β := fun j y hy => (hstep j _).2 (hfβ j y ((hstep j y).1 hy))
  have hPα : 𝓕.Preserves α := fun j y hy => (hstep j _).2 (hfα j y ((hstep j y).1 hy))
  have hαβ : ∀ x, α (β x) = β (α x) := by
    intro x
    apply Subtype.ext
    simp only [hα, hβ]
    rw [map_mul, map_mul, map_inv, hθu]
    group
  -- The fixed-point properties, from the uniqueness of quasi-semisimple parts.
  have hfix : ∀ x, β ((α x)⁻¹ * β x) = (α x)⁻¹ * β x → β x = x := by
    intro x hx
    apply Subtype.ext
    rw [hβ]
    refine fixed_of_twistedDefect_fixed θ χ huniq (e := (((α x)⁻¹ * β x : _) : rationalPoints G))
      hss huM hu hus ?_ (hU0 _ ((α x)⁻¹ * β x).2) ?_
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, hα, hβ]
    · rw [← hβ]
      exact congrArg Subtype.val hx
  have hfix₁ : ∀ x, β (x⁻¹ * β x) = x⁻¹ * β x → β x = x := by
    intro x hx
    apply Subtype.ext
    rw [hβ]
    have h1 : IsUnipotentSection (1 : rationalPoints G) := by
      intro r ρ
      simp
    refine fixed_of_twistedDefect_fixed θ χ huniq (u := 1)
      (e := ((x⁻¹ * β x : _) : rationalPoints G)) hss (one_mem _) h1
      (by rw [map_one, one_mul, mul_one]) ?_ (hU0 _ (x⁻¹ * β x).2) ?_
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, hβ]
      group
    · rw [← hβ]
      exact congrArg Subtype.val hx
  have hTF := 𝓕.twistFixable hPβ hPα hαβ hfix hfix₁ 0
  -- Twisted conjugation by a point of the radical makes the defect `β`-fixed.
  have hn0 : n ∈ rationalFiltration G χ 0 := (hN0 n).1 hn
  let y : rationalFiltration G χ 0 := ⟨s * n * s⁻¹, hconj s hsM 0 n hn0⟩
  obtain ⟨ν0, -, hν0⟩ := hTF y ((hstep 0 _).2 (y⁻¹ * β y).2)
  set w : rationalPoints G := (((α ν0)⁻¹ * y * β ν0 : _) : rationalPoints G) with hw
  have hwN : w ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) :=
    hU0 _ ((α ν0)⁻¹ * y * β ν0).2
  have hw_def : w = (u⁻¹ * ν0 * u)⁻¹ * (s * n * s⁻¹) *
      (s * rationalPoints.mapEquiv θ ν0 * s⁻¹) := by
    rw [hw, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hα, hβ]
  have hθw : rationalPoints.mapEquiv θ w = s⁻¹ * w * s := by
    have hfw : s * rationalPoints.mapEquiv θ w * s⁻¹ = w := by
      rw [hw, ← hβ]
      exact congrArg Subtype.val hν0
    calc rationalPoints.mapEquiv θ w = s⁻¹ * (s * rationalPoints.mapEquiv θ w * s⁻¹) * s := by
          group
      _ = s⁻¹ * w * s := by rw [hfw]
  have hsp : IsSemisimplePart θ ((ν0 : rationalPoints G)⁻¹ * (m * n) *
      rationalPoints.mapEquiv θ ν0) s := by
    refine ⟨hss, u * w, isUnipotentSection_mul_of_mem_unipotent χ huM hwN hu, ?_, ?_⟩
    · rw [hw_def, hmu]
      group
    · rw [map_mul, hθu, hθw, hw_def, hmu]
      group
  have hP := hsp.twistedConj (ν0 : rationalPoints G)⁻¹
  have hmn : ((ν0 : rationalPoints G)⁻¹)⁻¹ * ((ν0 : rationalPoints G)⁻¹ * (m * n) *
      rationalPoints.mapEquiv θ ν0) * rationalPoints.mapEquiv θ (ν0 : rationalPoints G)⁻¹ =
      m * n := by
    rw [map_inv]
    group
  rw [hmn] at hP
  exact ⟨(ν0 : rationalPoints G)⁻¹, (hN0 _).2 (inv_mem ν0.2), (huniq (m * n)).unique ht hP⟩

/-- The Levi case under the full rational Jordan hypothesis. -/
theorem leviSemisimpleConjugacy (hJordan : JordanStatement) {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm) :
    ∀ m ∈ standardLeviPoints i ν (roots b.perm I),
    ∀ n ∈ standardUnipotentPoints i ν (roots b.perm I),
    ∀ s t : rationalPoints G, IsSemisimplePart θ m s → IsSemisimplePart θ (m * n) t →
      ∃ r ∈ standardUnipotentPoints i ν (roots b.perm I),
        t = r⁻¹ * s * rationalPoints.mapEquiv θ r :=
  leviSemisimpleConjugacy_of_unique hG hi hν b I (hJordan F G hG θ).1

end Langlands.TraceFormula.GeometricKernel
