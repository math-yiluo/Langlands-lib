import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpoint

/-! # The twisted endpoint of an adelic coset of the stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer Endoscopy.SimultaneousTransfer

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

namespace AdelicCoset

/-- The twisted conjugate `x⁻¹ p θ(x)` of a point `x` over a test scheme. -/
def twistedConjugate (θ : G ≅ G) (p : rationalPoints G) {U : Over (Spec (CommRingCat.of F))}
    (x : U ⟶ G.X) : U ⟶ G.X :=
  x⁻¹ * G.constantPoint p U * (x ≫ θ.hom.hom.hom)

omit [NumberField F] in
/-- Twisted conjugation commutes with change of test scheme. -/
theorem comp_twistedConjugate (θ : G ≅ G) (p : rationalPoints G)
    {U V : Over (Spec (CommRingCat.of F))} (a : V ⟶ U) (x : U ⟶ G.X) :
    a ≫ twistedConjugate θ p x = twistedConjugate θ p (a ≫ x) := by
  simp only [twistedConjugate, MonObj.comp_mul, GrpObj.comp_inv, G.constantPoint_naturality,
    Category.assoc]

/-- The adelic image of a rational point is the constant point on every adelic test scheme. -/
theorem comp_adelicPoint (p : rationalPoints G) {U : Over (Spec (CommRingCat.of F))}
    (u : U ⟶ adelicSpec F) :
    u ≫ adelicPoint p = G.constantPoint p U := by
  let r : (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F F)) ⟶
      Over.mk (𝟙 (Spec (CommRingCat.of F))) :=
    (AlgebraicGeometry.PointTopology.ringTestSelfIso F).hom
  have e : GaloisPointComparison.rationalCoeffEquiv F G p = r ≫ p := rfl
  rw [adelicPoint, Lie.affineMap_apply, e, constantPoint, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ p) (Over.mkIdTerminal.hom_ext _ _)

/-- Points of the stable centralizer are fixed by `Ad(p) ∘ θ`. -/
theorem stableι_fixed (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    {U : Over (Spec (CommRingCat.of F))} {h : U ⟶ G.X}
    (hh : h ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier U) :
    h ≫ (adjointAt θ p).hom.hom.hom = h := by
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hh
  have hmem : y ≫ (stableι hG θ p).hom.hom ∈
      (endomorphismFixedSubgroup (adjointAt θ p).hom).carrier U := by
    rw [← (full hG θ p).represents.2]
    exact SubgroupFunctor.mem_range.mpr
      ⟨y ≫ (AffineHomImage.inclusion (multiplication hG θ p)).hom.hom, by
        simp [stableι, Category.assoc]⟩
  exact hmem

/-- Left multiplication by a point of the stable centralizer does not change the twisted
conjugate. -/
theorem twistedConjugate_mul_of_mem (hG : IsConnectedReductive G) (θ : G ≅ G)
    (p : rationalPoints G) {U : Over (Spec (CommRingCat.of F))} {h : U ⟶ G.X} (x : U ⟶ G.X)
    (hh : h ∈ (SubgroupFunctor.range (stableι hG θ p)).carrier U) :
    twistedConjugate θ p (h * x) = twistedConjugate θ p x := by
  have hfix := stableι_fixed hG θ p hh
  rw [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom] at hfix
  have key : h⁻¹ * G.constantPoint p U * (h ≫ θ.hom.hom.hom) = G.constantPoint p U := by
    have e : h⁻¹ = (G.constantPoint p U * (h ≫ θ.hom.hom.hom) * (G.constantPoint p U)⁻¹)⁻¹ := by
      rw [hfix]
    rw [e]
    group
  unfold twistedConjugate
  rw [MonObj.mul_comp, mul_inv_rev]
  calc _ = x⁻¹ * (h⁻¹ * G.constantPoint p U * (h ≫ θ.hom.hom.hom)) * (x ≫ θ.hom.hom.hom) := by
        group
    _ = _ := by rw [key]

variable {hG : IsConnectedReductive G} {θ : G ≅ G} {p : rationalPoints G}

/-- Two local representatives of an adelic coset have the same twisted conjugate. -/
theorem twistedConjugate_eq_of_mem (c : AdelicCoset (stableι hG θ p))
    {U : Over (Spec (CommRingCat.of F))} (u : U ⟶ adelicSpec F) {x y : U ⟶ G.X}
    (hx : x ∈ c.sections U u) (hy : y ∈ c.sections U u) :
    twistedConjugate θ p y = twistedConjugate θ p x := by
  have h := twistedConjugate_mul_of_mem hG θ p x ((c.coset u x y hx).mp hy)
  rwa [inv_mul_cancel_right] at h

theorem hasEndpoint_iff (c : AdelicCoset (stableι hG θ p)) (δ : Lie.AffinePoints G 𝔸[F]) :
    c.HasEndpoint θ p δ ↔ ∀ (U : Over (Spec (CommRingCat.of F))) (u : U ⟶ adelicSpec F)
      (x : U ⟶ G.X), x ∈ c.sections U u → u ≫ δ = twistedConjugate θ p x := by
  simp only [HasEndpoint, comp_adelicPoint, twistedConjugate]

/-- Over morphisms whose underlying morphism is an epimorphism can be cancelled. -/
theorem cancel_left_epi {S : Scheme.{u}} {U V W : Over S} (a : V ⟶ U) [Epi a.left]
    {f g : U ⟶ W} (h : a ≫ f = a ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi a.left]
  simpa using congrArg CommaMorphism.left h

end AdelicCoset

open AdelicCoset in
/-- Every adelic point of the homogeneous space of the stable centralizer has exactly one
twisted endpoint `x⁻¹ p θ(x)`. -/
theorem existsUnique_endpoint (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (c : AdelicCoset (stableι hG θ p)) : ∃! δ, c.HasEndpoint θ p δ := by
  obtain ⟨U₀, u₀, hfl, hsu, hlfp, x₀, hx₀⟩ := c.localSection
  have := hfl
  have := hsu
  have := hlfp
  have hcompat : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ U₀.left), g₁ ≫ u₀.left = g₂ ≫ u₀.left →
      g₁ ≫ (twistedConjugate θ p x₀).left = g₂ ≫ (twistedConjugate θ p x₀).left := by
    intro Z g₁ g₂ hg
    let V : Over (Spec (CommRingCat.of F)) := Over.mk (g₁ ≫ U₀.hom)
    let a₁ : V ⟶ U₀ := Over.homMk g₁ rfl
    have hw : g₂ ≫ U₀.hom = g₁ ≫ U₀.hom := by
      rw [← Over.w u₀, ← Category.assoc, ← hg, Category.assoc]
    let a₂ : V ⟶ U₀ := Over.homMk g₂ hw
    have hu : a₂ ≫ u₀ = a₁ ≫ u₀ := Over.OverMorphism.ext (by simpa [a₁, a₂] using hg.symm)
    have h₁ := c.pull u₀ a₁ x₀ hx₀
    have h₂ := c.pull u₀ a₂ x₀ hx₀
    rw [hu] at h₂
    have h := twistedConjugate_eq_of_mem c (a₁ ≫ u₀) h₁ h₂
    rw [← comp_twistedConjugate, ← comp_twistedConjugate] at h
    simpa [a₁, a₂] using (congrArg CommaMorphism.left h).symm
  let d : (adelicSpec F).left ⟶ G.X.left :=
    EffectiveEpi.desc u₀.left (twistedConjugate θ p x₀).left hcompat
  have hd : u₀.left ≫ d = (twistedConjugate θ p x₀).left := EffectiveEpi.fac _ _ _
  have hw : d ≫ G.X.hom = (adelicSpec F).hom := by
    rw [← cancel_epi u₀.left, ← Category.assoc, hd, Over.w, Over.w]
  let δ : adelicSpec F ⟶ G.X := Over.homMk d hw
  have hδ : u₀ ≫ δ = twistedConjugate θ p x₀ :=
    Over.OverMorphism.ext (by simpa [δ] using hd)
  refine ⟨δ, (hasEndpoint_iff c δ).mpr ?_, ?_⟩
  · intro U u x hx
    let W : Over (Spec (CommRingCat.of F)) := Over.mk (pullback.fst u.left u₀.left ≫ U.hom)
    let p₁ : W ⟶ U := Over.homMk (pullback.fst u.left u₀.left) rfl
    have hw₂ : pullback.snd u.left u₀.left ≫ U₀.hom = pullback.fst u.left u₀.left ≫ U.hom := by
      rw [← Over.w u₀, ← Over.w u, ← Category.assoc, ← Category.assoc, pullback.condition]
    let p₂ : W ⟶ U₀ := Over.homMk (pullback.snd u.left u₀.left) hw₂
    have hp : p₂ ≫ u₀ = p₁ ≫ u :=
      Over.OverMorphism.ext (by simpa [p₁, p₂] using pullback.condition.symm)
    have h₁ := c.pull u p₁ x hx
    have h₂ := c.pull u₀ p₂ x₀ hx₀
    rw [hp] at h₂
    have h := twistedConjugate_eq_of_mem c (p₁ ≫ u) h₁ h₂
    rw [← comp_twistedConjugate, ← comp_twistedConjugate, ← hδ, ← Category.assoc, hp,
      Category.assoc] at h
    have : Epi p₁.left := (inferInstance : Epi (pullback.fst u.left u₀.left))
    exact cancel_left_epi p₁ h
  · intro δ' hδ'
    rw [hasEndpoint_iff] at hδ'
    exact cancel_left_epi u₀ ((hδ' U₀ u₀ x₀ hx₀).trans hδ.symm)

/-- `AdelicEndpointStatement` holds: every adelic coset of the stable centralizer has a
unique twisted endpoint. -/
theorem adelicCosetEndpoint : AdelicEndpointStatement.{u} :=
  fun hG θ p c => existsUnique_endpoint hG θ p c

end Langlands.Stabilization.TwistedElliptic
