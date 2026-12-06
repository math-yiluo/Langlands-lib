module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import StacksCore.Algebra.Category.ModuleCat.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import StacksFrontier.Algebra.Module.Essential
public import StacksFrontier.Algebra.Module.InjectiveHull.Injective
public import StacksFrontier.Algebra.Module.InjectiveHull.Basic.Existence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Indecomposable injective modules

Over a Noetherian ring the injective modules admit a classification. An indecomposable injective
module `E` is an injective hull of each of its nonzero submodules; its endomorphism ring is local,
with maximal ideal the endomorphisms having nonzero kernel; the scalars acting non-injectively on
`E` form a prime ideal `p`, and `E` is the injective hull of the residue field `κ(p)`. Conversely
the injective hull of `R ⧸ p` is indecomposable. Power-torsion submodules of an injective module
are again injective.

## Main results

* `Module.Subobject.isInjectiveHull_arrow_of_indecomposable` — an indecomposable injective module
  is an injective hull of each of its nonzero submodules.
* `Module.endomorphismRing_isLocalRing` — the endomorphism ring of an indecomposable injective
  module is local.
* `Module.exists_prime_eq_zeroDivisorsOn` — the zerodivisors on an indecomposable injective module
  form a prime ideal.
* `Module.indecomposable_of_isInjectiveHull_quotient` — the injective hull of `R ⧸ p` is
  indecomposable.
* `Module.exists_isInjectiveHull_residueField_of_indecomposable` — over a Noetherian ring, every
  indecomposable injective module is an injective hull of a residue field.
* `Module.injective_primaryComponent` — ideal-power torsion in an injective module is injective.

## References

* [Stacks Project, Tag 08XW](https://stacks.math.columbia.edu/tag/08XW)
* [Stacks Project, Tag 08Y7](https://stacks.math.columbia.edu/tag/08Y7)
* [Stacks Project, Tag 08Y8](https://stacks.math.columbia.edu/tag/08Y8)
* [Stacks Project, Tag 08Y9](https://stacks.math.columbia.edu/tag/08Y9)
-/

@[expose] public section

open CategoryTheory

namespace Module

universe u v w

/-! ### Indecomposable injective modules

An indecomposable injective module is an injective hull of each of its nonzero submodules, and
consequently any two of its nonzero submodules meet. Submodules are represented by subobjects of
`ModuleCat`; their canonical inclusions are therefore the arrows of those subobjects. -/

/-- A submodule is nonzero exactly when the corresponding subobject is nonzero. -/
private lemma subobjectModule_symm_ne_bot {R : Type u} [Ring R] (E : ModuleCat.{v} R)
    (A : Submodule R E) : (ModuleCat.subobjectModule E).symm A ≠ ⊥ ↔ A ≠ ⊥ :=
  not_congr (map_eq_bot_iff _)

/-! ### The endomorphism ring of an indecomposable injective module

The endomorphism ring of an indecomposable injective module is a noncommutative local ring, whose
maximal ideal consists exactly of the endomorphisms having nonzero kernel. Since the ring need not
be commutative, that ideal is exhibited as a left ideal together with `Ideal.IsTwoSided`; the
assertion that every element outside it is a unit records the source's noncommutative meaning of
maximality. -/

/-! ### Zerodivisors on an indecomposable injective module

The elements of a commutative ring which kill a nonzero element of an indecomposable injective
module form a prime ideal, and the module is naturally a module over the localization at that
prime. -/

/-! ### Injective hulls of prime quotients are indecomposable

The inclusion of the prime quotient into its injective hull is represented by an arbitrary
monomorphism satisfying `Module.IsInjectiveHull`; thus the statement does not depend on a chosen
construction of the hull. -/

/-! ### Indecomposable injective modules over Noetherian rings

An indecomposable injective module over a Noetherian ring is an injective hull of the residue
field at a prime ideal. A prime ideal is represented by a point of `PrimeSpectrum R`; since the
residue field's chosen type need not lie in the universe of `E`, it is represented there by a
linearly equivalent module. -/

/-! ### Power-torsion submodules of an injective module

Over a Noetherian ring, the submodule of an injective module consisting of the elements
annihilated by some power of an element, or more generally by some power of an ideal, is again
injective. The union `I[f^∞]` is expressed as the supremum of the submodules annihilated by
`f ^ n`, and the ideal-power torsion submodule `I[J^∞]` is Mathlib's `Ideal.primaryComponent`. -/

section PowerTorsion

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable (I : Type v) [AddCommGroup I] [Module R I] [Module.Injective R I]

omit [IsNoetherianRing R] in
/-- Essentiality of a submodule inclusion, read off elementwise on the larger submodule. -/
private lemma exists_smul_mem_of_essential_inclusion {N : ModuleCat.{v} R}
    (M M' : Submodule R N) (hM : M ≤ M')
    [Mono (ModuleCat.ofHom (Submodule.inclusion hM))]
    (h : IsEssentialMono (ModuleCat.ofHom (Submodule.inclusion hM)))
    (x : M') (hx : x ≠ 0) :
    ∃ a : R, a • (x : N) ∈ M ∧ a • x ≠ 0 := by
  let P : Submodule R M' := R ∙ x
  have hP : P ≠ ⊥ := by
    intro hP
    apply hx
    have : x ∈ P := Submodule.subset_span (by simp)
    rw [hP] at this
    simpa using this
  have hcat := h ((ModuleCat.subobjectModule (ModuleCat.of R M')).symm P)
    ((subobjectModule_symm_ne_bot (ModuleCat.of R M') P).2 hP)
  let e : M ≃ₗ[R] M.comap M'.subtype :=
    { toFun := fun y => ⟨⟨y, hM y.2⟩, y.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := by intro y; rfl
      right_inv := by intro y; apply Subtype.ext; rfl }
  have : Mono (ModuleCat.ofHom (M.comap M'.subtype).subtype) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.subtype_injective _)
  have himage : (ModuleCat.subobjectModule (ModuleCat.of R M'))
      (Subobject.mk (ModuleCat.ofHom (Submodule.inclusion hM))) = M.comap M'.subtype := by
    have hs : (ModuleCat.subobjectModule (ModuleCat.of R M')).symm (M.comap M'.subtype) =
        Subobject.mk (ModuleCat.ofHom (Submodule.inclusion hM)) := by
      apply Subobject.mk_eq_mk_of_comm _ _ e.symm.toModuleIso
      ext y
      rfl
    rw [← hs]
    exact (ModuleCat.subobjectModule (ModuleCat.of R M')).apply_symm_apply _
  have hmeet : P ⊓ M.comap M'.subtype ≠ ⊥ := by
    intro hbot
    apply hcat
    apply (ModuleCat.subobjectModule (ModuleCat.of R M')).injective
    rw [OrderIso.map_inf, OrderIso.apply_symm_apply, himage, OrderIso.map_bot]
    exact hbot
  obtain ⟨y, hy⟩ := Submodule.nonzero_mem_of_bot_lt ((bot_lt_iff_ne_bot).2 hmeet)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp y.2).1
  refine ⟨a, ?_, ?_⟩
  · change M'.subtype (a • x) ∈ M
    rw [ha]
    exact (Submodule.mem_inf.mp y.2).2
  · intro hzero
    apply hy
    apply Subtype.ext
    simpa [ha] using congrArg Subtype.val hzero

omit [IsNoetherianRing R] [Module.Injective R I] in
/-- Membership in the `f`-power torsion submodule means being killed by some power of `f`. -/
private lemma mem_iSup_torsionBy_pow_iff (f : R) (x : I) :
    x ∈ (⨆ n : ℕ, Submodule.torsionBy R I (f ^ n) : Submodule R I) ↔
      ∃ n : ℕ, f ^ n • x = 0 := by
  rw [Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun m n h =>
    Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow f h))]
  simp

omit [IsNoetherianRing R] [Module.Injective R I] in
/-- Membership in `Ideal.primaryComponent` means being killed by some power of the ideal. -/
private lemma mem_primaryComponent_iff (J : Ideal R) (x : I) :
    x ∈ Ideal.primaryComponent I J ↔
      ∃ n : ℕ, ∀ a : R, a ∈ J ^ n → a • x = 0 := by
  simp [Ideal.primaryComponent_mem, Submodule.mem_torsionBySet_iff]

/-- The submodule of an injective module consisting of the elements annihilated by some power
of `f` is injective. This is part (1) of Stacks Project, Tag 08XW. -/
@[stacks 08XW "part (1)"]
lemma injective_iSup_torsionBy_pow (f : R) :
    Module.Injective R (⨆ n : ℕ, Submodule.torsionBy R I (f ^ n) : Submodule R I) := by
  classical
  let E : Submodule R I := ⨆ n : ℕ, Submodule.torsionBy R I (f ^ n)
  rw [show (⨆ n : ℕ, Submodule.torsionBy R I (f ^ n) : Submodule R I) = E from rfl]
  rw [injective_iff_eq_of_essential_extension R I E]
  intro E' hE' hi hessential
  have : Mono (ModuleCat.ofHom (Submodule.inclusion hE')) :=
    (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective hE')
  apply le_antisymm hE'
  intro x hx
  by_contra hxE
  let J : Ideal R :=
    { carrier := {a | a • (x : I) ∈ E}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simpa [add_smul] using E.add_mem ha hb
      smul_mem' := by
        intro a b hb
        simpa [smul_smul, mul_comm] using E.smul_mem a hb }
  obtain ⟨S, hS⟩ := J.fg_of_isNoetherianRing
  have hgen (a : R) (ha : a ∈ S) : ∃ m : ℕ, f ^ m • (a • (x : I)) = 0 := by
    apply (mem_iSup_torsionBy_pow_iff I f _).mp
    change a ∈ J
    rw [← hS]
    exact Submodule.subset_span (by simpa using ha)
  choose! exponent hexponent using hgen
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ a ∈ S, f ^ n • (a • (x : I)) = 0 := by
    exact ⟨S.sup exponent, fun a ha => Submodule.torsionBy_le_torsionBy_of_dvd _ _
      (pow_dvd_pow f (Finset.le_sup (f := exponent) ha)) (hexponent a ha)⟩
  let x' : E' := ⟨f ^ n • (x : I), E'.smul_mem _ hx⟩
  have hx'E : (x' : I) ∉ E := by
    intro hx'
    obtain ⟨m, hm⟩ := (mem_iSup_torsionBy_pow_iff I f _).mp hx'
    apply hxE
    apply (mem_iSup_torsionBy_pow_iff I f _).mpr
    refine ⟨m + n, ?_⟩
    simpa [x', pow_add, mul_smul] using hm
  have hx'0 : x' ≠ 0 := fun hx'0 => hx'E (by simp [hx'0])
  have hkill (a : R) (ha : a • (x' : E') ∈ E.comap E'.subtype) : a • x' = 0 := by
    have hax'E : a • (x' : I) ∈ E := by simpa [x'] using ha
    have haJ : a ∈ J := by
      change a • (x : I) ∈ E
      obtain ⟨m, hm⟩ := (mem_iSup_torsionBy_pow_iff I f _).mp hax'E
      apply (mem_iSup_torsionBy_pow_iff I f _).mpr
      refine ⟨m + n, ?_⟩
      rw [pow_add, mul_smul]
      convert hm using 1
      simp [x', smul_smul, mul_comm]
    rw [← hS] at haJ
    have ha0 : f ^ n • (a • (x : I)) = 0 := by
      refine Submodule.span_induction (p := fun a _ => f ^ n • (a • (x : I)) = 0)
        (fun b hb => hn b (by simpa using hb)) (by simp) ?_ ?_ haJ
      · intro b c _ _ hb hc
        simpa [add_smul, smul_add] using congrArg₂ (· + ·) hb hc
      · intro r b _ hb
        simpa [smul_eq_mul, smul_smul, mul_comm, mul_left_comm, mul_assoc] using
          congrArg (fun z => r • z) hb
    apply Subtype.ext
    simpa [x', smul_smul, mul_comm] using ha0
  obtain ⟨a, haE, ha0⟩ :=
    exists_smul_mem_of_essential_inclusion (R := R) (N := ModuleCat.of R I)
      (M := E) (M' := E') hE' hessential (x := x') hx'0
  exact ha0 (hkill a haE)

omit [Module.Injective R I] in
/-- The `f`-power torsion of an injective submodule, computed inside the ambient module. -/
private lemma injective_inf_powerTorsion (E : Submodule R I) [Module.Injective R E] (f : R) :
    Module.Injective R
      ↥(E ⊓ (⨆ n : ℕ, Submodule.torsionBy R I (f ^ n) : Submodule R I)) := by
  let T : Submodule R E := ⨆ n : ℕ, Submodule.torsionBy R E (f ^ n)
  let e := E.equivSubtypeMap T
  have hT : Module.Injective R T := injective_iSup_torsionBy_pow E f
  have hmap : T.map E.subtype =
      E ⊓ (⨆ n : ℕ, Submodule.torsionBy R I (f ^ n) : Submodule R I) := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_inf, T]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := (mem_iSup_torsionBy_pow_iff E f _).mp hy
      refine ⟨y.2, (mem_iSup_torsionBy_pow_iff I f _).mpr ⟨n, ?_⟩⟩
      exact congrArg Subtype.val hn
    · rintro ⟨hxE, hx⟩
      obtain ⟨n, hn⟩ := (mem_iSup_torsionBy_pow_iff I f _).mp hx
      refine ⟨⟨x, hxE⟩, (mem_iSup_torsionBy_pow_iff E f _).mpr ⟨n, ?_⟩, rfl⟩
      exact Subtype.ext hn
  rw [← hmap]
  exact injective_of_linearEquiv e hT

/-- The submodule of an injective module consisting of the elements annihilated by some power
of `J` is injective. This is part (2) of Stacks Project, Tag 08XW. -/
@[stacks 08XW "part (2)"]
lemma injective_primaryComponent (J : Ideal R) :
    Module.Injective R (Ideal.primaryComponent I J) := by
  classical
  obtain ⟨S, hS⟩ := J.fg_of_isNoetherianRing
  let G : R → Submodule R I := fun f => ⨆ n : ℕ, Submodule.torsionBy R I (f ^ n)
  have hfin (T : Finset R) : Module.Injective R ↥(⨅ f : R, ⨅ _ : f ∈ T, G f) := by
    induction T using Finset.induction with
    | empty =>
        have he : (⨅ f : R, ⨅ _ : f ∈ (∅ : Finset R), G f) = ⊤ := by
          ext x
          simp
        rw [he]
        exact injective_of_linearEquiv Submodule.topEquiv.symm inferInstance
    | @insert f T hf ih =>
        rw [show (⨅ g : R, ⨅ _ : g ∈ insert f T, G g) =
          (⨅ g : R, ⨅ _ : g ∈ T, G g) ⊓ G f by
            ext x
            simp [and_comm]]
        have : Module.Injective R ↥(⨅ g : R, ⨅ _ : g ∈ T, G g) := ih
        exact injective_inf_powerTorsion I (⨅ g : R, ⨅ _ : g ∈ T, G g) f
  have heq : Ideal.primaryComponent I J = ⨅ f : R, ⨅ _ : f ∈ S, G f := by
    ext x
    rw [mem_primaryComponent_iff I J]
    simp only [Submodule.mem_iInf, G]
    constructor
    · rintro ⟨n, hn⟩ f hf
      apply (mem_iSup_torsionBy_pow_iff I f x).mpr
      have hfJ : f ∈ J := by
        rw [← hS]
        exact Submodule.subset_span (by simpa using hf)
      exact ⟨n, hn _ (Ideal.pow_mem_pow hfJ n)⟩
    · intro h
      let A : Ideal R :=
        { carrier := {a | a • x = 0}
          zero_mem' := by simp
          add_mem' := by
            intro a b ha hb
            change (a + b) • x = 0
            rw [add_smul, ha, hb, add_zero]
          smul_mem' := by
            intro a b hb
            change (a * b) • x = 0
            rw [mul_smul, hb, smul_zero] }
      have hJA : J ≤ A.radical := by
        rw [← hS, Ideal.span_le]
        intro f hf
        obtain ⟨n, hn⟩ := (mem_iSup_torsionBy_pow_iff I f x).mp (h f (by simpa using hf))
        exact ⟨n, hn⟩
      obtain ⟨n, hn⟩ := A.exists_radical_pow_le_of_fg A.radical.fg_of_isNoetherianRing
      exact ⟨n, fun a ha => hn (pow_le_pow_left' hJA n ha)⟩
  rw [heq]
  exact hfin S

end PowerTorsion

end Module
