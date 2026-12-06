module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The stalk of a quasi-coherent module at a generalization is a localization

Let `X` be a scheme, let `F` be a quasi-coherent `𝒪_X`-module and let `y ⤳ x` be a
specialization of points, so that `y` is a generalization of `x`. The comparison map
`TopCat.Presheaf.stalkSpecializes : F_x ⟶ F_y` is semilinear over the corresponding
comparison `𝒪_{X,x} ⟶ 𝒪_{X,y}` of local rings, and the content of this file is that it
exhibits `F_y` as the localization of the `𝒪_{X,x}`-module `F_x` at a prime ideal — namely
at the very prime that the ring-level statement
`Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes` produces, the
contraction of the maximal ideal of `𝒪_{X,y}`.

This is the module half of the comparison; the ring half is
`Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes`.

Mathlib has `TopCat.Presheaf.stalkSpecializes` only as a morphism of abelian groups, with no
scalar compatibility, and `AlgebraicGeometry.Modules.Tilde` identifies the stalk of `M^~` on
`Spec R` with a localization of `M` but says nothing about an arbitrary scheme. Nothing
identifies the specialization map of a module as a localization map, so a consumer that needs
to pass from a statement about `F_y` to a statement about a prime of the `𝒪_{X,x}`-module
`F_x` — the shape of the arguments about associated points and the relative assassin
(Tags 02OJ, 05AT) — has no handle at all. That passage is what this file supplies.

## Main definitions

* `Stacks.ModuleStalkSpecialization.stalkModule`: the `𝒪_{X,x}`-module structure on `F_x`,
  as a definition rather than an instance (see the implementation notes).
* `Stacks.ModuleStalkSpecialization.sectionsStalkModule`: the `Γ(X, U)`-module structure on
  `F_x` for `x ∈ U`, obtained by restricting scalars along the germ map.
* `Stacks.ModuleStalkSpecialization.germₗ`: the germ map `Γ(F, U) → F_x` as a
  `Γ(X, U)`-linear map.
* `Stacks.ModuleStalkSpecialization.stalkSpecializesModule`: the `𝒪_{X,x}`-module structure
  on `F_y` for `y ⤳ x`, by restricting scalars along the comparison of local rings.
* `Stacks.ModuleStalkSpecialization.stalkSpecializesₗ`: the comparison `F_x → F_y` as an
  `𝒪_{X,x}`-linear map.

## Main results

* `Stacks.ModuleStalkSpecialization.isLocalizedModule_of_le_of_comp`: if `f : M → M₁`
  exhibits `M₁` as the localization of `M` at `S₁`, and `g ∘ f` exhibits `M₂` as the
  localization of `M` at a larger `S₂`, then `g` exhibits `M₂` as the localization of `M₁`
  at `S₂`. Mathlib has this only for the canonical lift `IsLocalizedModule.liftOfLE`.
* `Stacks.ModuleStalkSpecialization.isLocalizedModule_atPrime_map_of_submonoid_le`: the
  commutative-algebra core. For a prime `q` of `R`, a submonoid `N ≤ q.primeCompl`, `S` the
  localization of `R` at `N`, `M₁` the localization of an `R`-module `M` at `N` and `M₂` the
  localization of `M` at `q`, the map `M₁ → M₂` exhibits `M₂` as the localization of the
  `S`-module `M₁` at the prime `q S`. This is the module analogue of
  `IsLocalization.isLocalization_of_submonoid_le` followed by `IsLocalization.of_le`.
* `Stacks.ModuleStalkSpecialization.isLocalizedModule_atPrime_map_of_le`: its case
  `N = p.primeCompl` for a prime `p ⊇ q`, the module analogue of
  `Stacks.StalkSpecialization.isLocalization_atPrime_map_of_le`.
* `Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ`: the affine comparison, the
  module analogue of `AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`. For `U` an affine
  open of `X`, `F` quasi-coherent and `x ∈ U`, the germ map exhibits `F_x` as the
  localization of `Γ(F, U)` at the prime of `x`.
* `Stacks.ModuleStalkSpecialization.stalkSpecializes_smul`: the specialization map of a
  module is semilinear over the specialization map of the structure sheaf.
* `Stacks.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes`: the main
  result. For `y ⤳ x` in a scheme `X` and `F` quasi-coherent, `F_y` is the localization of
  the `𝒪_{X,x}`-module `F_x` at the prime
  `(IsLocalRing.maximalIdeal 𝒪_{X,y}).under 𝒪_{X,x}`.

## Implementation notes

**The prime is named canonically, not through a chart**, exactly as in the ring half. The
proof picks an affine open neighbourhood `U` of `x` — which also contains `y`, by
`Specializes.mem_open` — and transports `isLocalizedModule_germₗ` at the two points of `U`.
The prime that comes out of that argument is `q Γ(X,U)·𝒪_{X,x}`, which depends on `U`; it is
converted to the chart-independent `(IsLocalRing.maximalIdeal 𝒪_{X,y}).under 𝒪_{X,x}` by
`IsLocalization.AtPrime.under_maximalIdeal`, so the statement carries no chart and no
existential.

**The module structures are definitions introduced by `letI`, not instances.** Instance
search cannot produce `Module 𝒪_{X,x} F_x`: Mathlib's instance is stated for
`PresheafOfModules (R ⋙ forget₂ CommRingCat RingCat)` and `Scheme.Modules.presheaf` is a
`def` that does not unfold at instance-reducible transparency. Registering
`stalkSpecializesModule` as an instance is worse still — it would put a module structure
between the stalks at every pair of specializing points of every scheme. So the statements
carry the structures in `letI` binders. Unlike the ring half, which offers both a form taking
`[Algebra 𝒪_{X,x} 𝒪_{X,y}]` as a hypothesis with an equation pinning its structure map and a
form at the canonical choice, only the canonical form is given here: a hypothesis form would
need four such pinning equations (the algebra, the two module structures and the linear map),
and a caller who has built its own structures can transport along
`IsLocalizedModule.of_linearEquiv`.

**Why `germ_smul` is restated here.** `PresheafOfModules.germ_smul` is about
`F.val.presheaf`, while every statement in this file is about `F.presheaf`
(`Scheme.Modules.presheaf`). The two are definitionally equal and not syntactically equal,
so the Mathlib lemma can be used by `exact` and never by `rw`. The restatement fixes one
spelling for the whole file.

**The quasi-coherence input is a single lemma.**
`Stacks.AlgebraicGeometry.QuasicoherentBaseChange.isLocalizedModule_restrictₗ` — sections of
a quasi-coherent module over a basic open of an affine open are a localization of its
sections over that affine open — is the only place quasi-coherence is used. The three
clauses of `IsLocalizedModule` for the germ map are then read off from the fact that basic
opens of `U` form a neighbourhood basis of each of its points.

## References

* [Stacks Project, Tag 02OJ](https://stacks.math.columbia.edu/tag/02OJ)
* [Stacks Project, Tag 05AT](https://stacks.math.columbia.edu/tag/05AT)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace Stacks.ModuleStalkSpecialization

/-! ### Localization of a localization, for modules -/

section Algebra

variable {R : Type*} [CommRing R] {p q : Ideal R} [p.IsPrime] [hq : q.IsPrime]

end Algebra

/-! ### Stalks of modules on a scheme -/

variable {X : Scheme.{u}}

/-- The `𝒪_{X,x}`-module structure on the stalk of an `𝒪_X`-module at `x`. Instance search
does not find it because it cannot unfold `AlgebraicGeometry.Scheme.Modules.presheaf`, so it
is provided as a definition to be introduced with `letI`. -/
@[instance_reducible]
noncomputable def stalkModule (F : X.Modules) (x : X) :
    Module (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) F.val x

/-- The `Γ(X, U)`-module structure on the stalk at a point of `U`, obtained by restricting
scalars along the germ map of the structure sheaf. -/
@[instance_reducible]
noncomputable def sectionsStalkModule (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    Module Γ(X, U) (F.presheaf.stalk x) :=
  letI := stalkModule F x
  Module.compHom _ (X.presheaf.germ U x hx).hom

/-- `PresheafOfModules.germ_smul` in the `Scheme.Modules.presheaf` spelling. -/
theorem germ_smul (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U)
    (r : Γ(X, U)) (m : Γ(F, U)) :
    letI := stalkModule F x
    F.presheaf.germ U x hx (r • m)
      = X.presheaf.germ U x hx r • F.presheaf.germ U x hx m :=
  PresheafOfModules.germ_smul F.val x U hx r m

/-- The germ map on sections of an `𝒪_X`-module, as a `Γ(X, U)`-linear map to the stalk. -/
noncomputable def germₗ (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := sectionsStalkModule F hx
    Γ(F, U) →ₗ[Γ(X, U)] F.presheaf.stalk x :=
  letI := sectionsStalkModule F hx
  { toFun := F.presheaf.germ U x hx
    map_add' := map_add _
    map_smul' := fun r m ↦ germ_smul F hx r m }

/-- The scalar tower `Γ(X, U) → 𝒪_{X,x} → F_x`. -/
theorem isScalarTower_sectionsStalk (F : X.Modules) {U : X.Opens} {x : X} (hx : x ∈ U) :
    letI := (X.presheaf.germ U x hx).hom.toAlgebra
    letI := stalkModule F x
    letI := sectionsStalkModule F hx
    IsScalarTower Γ(X, U) (X.presheaf.stalk x) (F.presheaf.stalk x) :=
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  let := stalkModule F x
  let := sectionsStalkModule F hx
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- A function on an affine open does not lie in the prime of a point of that open as soon as
the point lies in the corresponding basic open. -/
theorem mem_primeCompl_of_mem_basicOpen {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (a : Γ(X, U)) (ha : x ∈ X.basicOpen a) :
    a ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl := by
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  rw [← IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal a]
  exact (X.mem_basicOpen a x hx).mp ha

/-- On an affine open, scalar multiplication on the stalk by a function not vanishing at the
point is bijective. -/
theorem isUnit_smul_stalk (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) (a : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) :
    letI := sectionsStalkModule F hx
    IsUnit ((algebraMap Γ(X, U) (Module.End Γ(X, U) (F.presheaf.stalk x))) (a : Γ(X, U))) := by
  let := stalkModule F x
  let := sectionsStalkModule F hx
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  have hu : IsUnit (algebraMap (X.presheaf.stalk x)
      (Module.End (X.presheaf.stalk x) (F.presheaf.stalk x))
      (algebraMap Γ(X, U) (X.presheaf.stalk x) (a : Γ(X, U)))) :=
    ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x)
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal (a : Γ(X, U))).mpr a.2).map _
  have hbij := (Module.End.isUnit_iff _).mp hu
  exact (Module.End.isUnit_iff _).mpr hbij

/-- On an affine open, two sections of a quasi-coherent module with the same germ at a point
agree after multiplication by a function not vanishing at that point. -/
theorem exists_smul_eq_of_germ_eq (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (s t : Γ(F, U))
    (h : F.presheaf.germ U x hx s = F.presheaf.germ U x hx t) :
    ∃ c ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl, c • s = c • t := by
  obtain ⟨W, hxW, iU, iV, hres⟩ := TopCat.Presheaf.germ_eq F.presheaf x hx hx s t h
  obtain ⟨a, haW, hxa⟩ := hU.exists_basicOpen_le (⟨x, hxW⟩ : W) hx
  have hbU : X.basicOpen a ≤ U := haW.trans iU.le
  let := moduleOfLE F hbU
  have hloc : IsLocalizedModule.Away a (restrictₗ F hbU) :=
    isLocalizedModule_restrictₗ F hU a rfl hbU
  have hr : restrictₗ F hbU s = restrictₗ F hbU t := by
    change F.presheaf.map (homOfLE hbU).op s = F.presheaf.map (homOfLE hbU).op t
    have e₁ : F.presheaf.map (homOfLE hbU).op s
        = F.presheaf.map (homOfLE haW).op (F.presheaf.map iU.op s) := by
      rw [← Functor.map_comp_apply]; congr 1
    have e₂ : F.presheaf.map (homOfLE hbU).op t
        = F.presheaf.map (homOfLE haW).op (F.presheaf.map iV.op t) := by
      rw [← Functor.map_comp_apply]; congr 1
    rw [e₁, e₂, hres]
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers a)
    (restrictₗ F hbU)).mp hr
  exact ⟨c.1, Submonoid.powers_le.mpr (mem_primeCompl_of_mem_basicOpen hU hx a hxa) c.2,
    by simpa [Submonoid.smul_def] using hc⟩

/-- On an affine open, every element of the stalk of a quasi-coherent module becomes the germ
of a section over the whole affine open after multiplication by a function not vanishing at
the point. -/
theorem exists_germ_smul_eq_germ (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) (m : F.presheaf.stalk x) :
    letI := stalkModule F x
    ∃ (s : Γ(F, U)) (c : Γ(X, U)), c ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl ∧
      X.presheaf.germ U x hx c • m = F.presheaf.germ U x hx s := by
  let := stalkModule F x
  obtain ⟨V, hxV, t, ht⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf m
  obtain ⟨a, haVU, hxa⟩ := hU.exists_basicOpen_le (⟨x, ⟨hxV, hx⟩⟩ : (V ⊓ U : X.Opens)) hx
  have hbU : X.basicOpen a ≤ U := haVU.trans inf_le_right
  have hbV : X.basicOpen a ≤ V := haVU.trans inf_le_left
  let := moduleOfLE F hbU
  have hloc : IsLocalizedModule.Away a (restrictₗ F hbU) :=
    isLocalizedModule_restrictₗ F hU a rfl hbU
  obtain ⟨⟨s, c⟩, hsc⟩ := IsLocalizedModule.surj (Submonoid.powers a) (restrictₗ F hbU)
    (F.presheaf.map (homOfLE hbV).op t)
  refine ⟨s, c.1,
    Submonoid.powers_le.mpr (mem_primeCompl_of_mem_basicOpen hU hx a hxa) c.2, ?_⟩
  have hsc' : (X.presheaf.map (homOfLE hbU).op (c : Γ(X, U))) •
      F.presheaf.map (homOfLE hbV).op t
      = F.presheaf.map (homOfLE hbU).op s := hsc
  have key := congrArg (F.presheaf.germ (X.basicOpen a) x hxa) hsc'
  rwa [germ_smul F hxa, F.presheaf.germ_res_apply, X.presheaf.germ_res_apply, ht,
    F.presheaf.germ_res_apply] at key

/-- **The stalk of a quasi-coherent module on an affine open is a localization of its
sections.** The module analogue of `AlgebraicGeometry.IsAffineOpen.isLocalization_stalk`. -/
theorem isLocalizedModule_germₗ (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI := sectionsStalkModule F hx
    IsLocalizedModule.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal (germₗ F hx) := by
  let := stalkModule F x
  let := sectionsStalkModule F hx
  refine ⟨fun a ↦ isUnit_smul_stalk F hU hx a, fun m ↦ ?_, fun {s t} h ↦ ?_⟩
  · obtain ⟨s, c, hc, hcm⟩ := exists_germ_smul_eq_germ F hU hx m
    exact ⟨⟨s, ⟨c, hc⟩⟩, hcm⟩
  · obtain ⟨c, hc, hct⟩ := exists_smul_eq_of_germ_eq F hU hx s t h
    exact ⟨⟨c, hc⟩, hct⟩

/-! ### The comparison along a specialization -/

end Stacks.ModuleStalkSpecialization

end
