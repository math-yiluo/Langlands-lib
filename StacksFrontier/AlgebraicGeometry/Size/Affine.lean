module

public import StacksFrontier.AlgebraicGeometry.Size.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Size of an affine scheme (Stacks 000P)

For an affine scheme `S` with global sections `R = Γ(S, 𝒪_S)`, the size of `S` in the
sense of Stacks Sets, Section 3.9 — the maximum of `ℵ₀`, the number of affine opens of
`S`, and the supremum of `#Γ(S, U)` over affine opens `U` — is exactly `max ℵ₀ #R`.

The inequality `max ℵ₀ #R ≤ size S` is immediate: `⊤` is itself an affine open. The
other direction rests on two bounds, both proved by reducing an arbitrary affine open
to finitely many basic opens `D(f)`, `f ∈ R`:

* every affine open of `S` is quasi-compact, hence a *finite* union of basic opens
  (`Scheme.exists_finset_basicOpen_iSup_of_isAffine`), so `U ↦ {f : D(f) ⊆ U}` gives a
  surjection from `Finset R` onto the affine opens and `#S.affineOpens ≤ max ℵ₀ #R`;
* `Γ(S, D(f))` is the localization `R_f` (`IsAffineOpen.isLocalization_basicOpen`), so
  it is the image of `R × (powers f)` and has cardinality at most `max ℵ₀ #R`; the sheaf
  condition on the finite cover `U = ⋃_{f ∈ s} D(f)` then embeds `Γ(S, U)` into the
  finite product `∏_{f ∈ s} Γ(S, D(f))`, which is again bounded by `max ℵ₀ #R`.
-/

@[expose] public section

open Cardinal CategoryTheory Opposite TopologicalSpace

universe u

namespace Cardinal

/-- A finite product of cardinals, each bounded by an infinite cardinal `κ`, is bounded
by `κ`. -/
lemma prod_le_of_le_of_aleph0_le
    {ι : Type u} (s : Finset ι) (c : ι → Cardinal.{u}) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (h : ∀ i ∈ s, c i ≤ κ) :
    ∏ i ∈ s, c i ≤ κ := by
  classical
  revert h
  refine s.induction_on (fun _ => by simpa using one_le_aleph0.trans hκ) ?_
  intro a t ha ih h
  rw [Finset.prod_insert ha]
  exact (mul_le_mul' (h a (Finset.mem_insert_self a t))
    (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).trans_eq (mul_eq_self hκ)

end Cardinal

namespace AlgebraicGeometry

/-- **Sheaf separatedness on a finite cover.** If the open `V` of a scheme `S` is a
finite union `V = ⨆ i ∈ s, U i`, then restriction `Γ(S, V) → (i : s) → Γ(S, U i)` is
injective. -/
lemma Scheme.sections_restrict_injective_of_iSup
    (S : Scheme.{u}) {ι : Type u} (s : Finset ι) (U : ι → S.Opens)
    (V : S.Opens) (hV : V = ⨆ i ∈ s, U i) :
    Function.Injective
      (fun (x : Γ(S, V)) =>
        fun (i : s) => S.presheaf.map
          (op (homOfLE
            (hV ▸ le_iSup₂ (f := fun j _ => U j) i.1 i.2 : U i.1 ≤ V))) x) := by
  intro x y h
  apply S.IsSheaf.section_ext
  intro p hp
  simp only [hV, Opens.mem_iSup] at hp
  obtain ⟨i, hi, hpi⟩ := hp
  exact ⟨U i, hV ▸ le_iSup₂ (f := fun j _ => U j) i hi, hpi, congrFun h ⟨i, hi⟩⟩

/-- Injectivity of restriction on a finite cover `V = ⨆ i ∈ s, U i` bounds `#Γ(S, V)` by
the finite product `∏ i ∈ s, #Γ(S, U i)`. -/
lemma Scheme.mk_sections_le_prod_of_iSup
    (S : Scheme.{u}) {ι : Type u} (s : Finset ι) (U : ι → S.Opens)
    (V : S.Opens) (hV : V = ⨆ i ∈ s, U i) :
    #Γ(S, V) ≤ ∏ i ∈ s, #Γ(S, U i) := by
  refine (mk_le_of_injective (S.sections_restrict_injective_of_iSup s U V hV)).trans ?_
  rw [mk_pi, prod_eq_of_fintype, lift_id,
      ← Finset.prod_attach (s := s) (f := fun i => #Γ(S, U i))]
  rfl

end AlgebraicGeometry
