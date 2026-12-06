module

public import StacksFrontier.AlgebraicGeometry.Constructions.MorphismToProjFromSections
public import StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Basic
public import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.Power

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The ratios `ψ(a)/ψ(f)^n`, and the chart they build

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, let `d > 0`, let `Y` be a scheme and `L` an invertible
`𝒪_Y`-module. The first step of the proof of [Stacks, Tag 01N8] takes a graded ring map
`ψ : A^{(d)} → Γ_*(Y, L)`, fixes `f ∈ 𝒜 d`, puts `s = ψ(f)`, and produces the ring map

  `ψ_{(f)} : A_{(f)} → Γ(Y_s, 𝒪_Y)`,  `a / f ^ n ↦ ψ(a) / s ^ n`,

well defined because `s` trivializes `L` over `Y_s` ([Stacks, Tag 01CY]). This file produces it,
as a `Stacks.MorphismToProj.HomogeneousRatios`, and hence the chart morphism
`Y_s ⟶ D₊(f) ⊆ U_d` of the sibling file.

## Main definitions

* `Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections`: the product of two global sections
  of tensor powers of `L`, on honest sections.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`: **the input datum `ψ`** — a
  degreewise additive family `𝒜 (n * d) →+ Γ(L ^⊗ n, ⊤)` that is multiplicative across degrees.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.pow`: the section `s ^ n`,
  *defined as* `ψ(f ^ n)`; see the implementation notes.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.ratio`: **the ratio `x / s ^ n`**
  of a global section of `L ^⊗ n` by the `n`-th power, over an open inside `Y_s`.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.homogeneousRatios`: **the family
  of homogeneous ratios `a / f ^ n ↦ ψ(a) / s ^ n`**, which is the ring map `A_{(f)} → Γ(Y_s, 𝒪_Y)`
  of the source through `Stacks.MorphismToProj.HomogeneousRatios.lift`.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.chart` and
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.toDegreeOpen`: **the chart
  morphism** `Y_s ⟶ D₊(f)`, and the same read into `U_d`.

## Main results

* `Stacks.AlgebraicGeometry.ProjChartFromRatios.nonvanishingOpen_mulSections`: `Y_{st} = Y_s ⊓ Y_t`
  on honest sections, and `Stacks.AlgebraicGeometry.ProjChartFromRatios.mulSections_comm` the
  commutativity of the product up to the transport the grading forces.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.resTop_mulSections_smul_right` and
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.resTop_mulSections_smul_left`: **the ratio is
  multiplicative**, one factor at a time. These two are the whole computational content of
  `map_mul` below.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.le_nonvanishingOpen_pow`:
  **`Y_s ⊆ Y_{s^n}` for every `n`, including `n = 0`.** One open serves every degree at once.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.resTop_eq_ratio_smul`:
  **the degreewise identity `ψ(a)|_{Y_s} = (a/f^n) · (s^n)|_{Y_s}`** — clause (b) of
  [Stacks, Tag 01N8] — and
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.resTop_eq_lift_smul` the same
  with the scalar named as the value of the lifted ring map on the fraction `a/f^n`.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.ratio_res`,
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.lift_mk_res` and
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.lift_res`: **the ratios, and the
  ring map they induce, are compatible with restriction.**
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.homOfLE_chart` and
  `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.homOfLE_toDegreeOpen`: **the
  chart over `W` restricts to the chart over a smaller open.** This is the input the gluing step
  of [Stacks, Tag 01N8] consumes: on the overlap `Y_{ψ(f)} ⊓ Y_{ψ(f')}` both charts are the
  restrictions of the charts of `f` and of `f'`, so their agreement is an identity of ring maps
  out of `A_{(f)}`, checkable on the fractions `a / f ^ n` alone.
* `Stacks.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections.preimage_basicOpen_toDegreeOpen`:
  clause (a) of [Stacks, Tag 01N8] on this one chart.

## Implementation notes

**The `Γ_*` spelling, and the bridge.** Everything here is in the *sections* spelling: a global
section of `L ^⊗ n` is an element of `Γ(L ^⊗ n, ⊤)`, as in
`Stacks.AlgebraicGeometry.MorphismsIntoProj.psiPullbackVeroneseHom` and in the uniqueness half
`StacksFrontier/AlgebraicGeometry/Constructions/ProjSectionsUniqueness.lean`. The reusable
sheaf-side
facts about products of sections live in the `Stacks.GradedSections` spelling, where a section is
a morphism `𝟙 ⟶ L ^⊗ n`; `Stacks.AlgebraicGeometry.ProjChartFromRatios.secOf` and
`Stacks.SectionProduct.globalSection` are the two directions of the carrier bridge, and
`mulSections` is the only definition that crosses it. Exactly four imported facts are used
through it: `Stacks.SectionProduct.globalSection`, `Stacks.SectionProduct.globalSection_mul`,
`Stacks.SectionProduct.nonvanishingOpen_mul` and `Stacks.GradedSections.mul_comm'`.

**`s ^ n` is `ψ(f ^ n)`, deliberately, and
`Stacks.TensorPowerTrivialize.sectionPow` is not used.** The powers of the trivializing section
are *values of `ψ`*, not iterated products formed on the sheaf side, so `powDeg`, `sectionPow`,
`trivializationPow` and `resTop_sectionPow` of
`StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Power.lean` are all avoided. Three things
follow, and a reader tempted to reintroduce that bridge should weigh them.

* No degree transport. `sectionPow L u k` has degree `powDeg n k`, and the grading of
  `Stacks.GradedSections.mul` forces a `powCongr` wherever two such powers meet; here the degree
  of `pow ψ n` is `n` on the nose and the degree of a product is `n + m` on the nose.
* The multiplicativity `s ^ n · s ^ m = s ^ (n + m)` is an instance of `ψ`'s own multiplicativity
  (`f ^ n · f ^ m = f ^ (n + m)` in `A`), not a lemma about iterated products.
* **Degree `0` is not a special case.** `sectionPow` is indexed from the *first* power precisely
  because the zeroth would be the unit section of the section ring, and nothing in the imported
  files identifies the nonvanishing locus of that unit with all of `Y` — their own "What is not
  done" records the gap. Here `pow ψ 0 = ψ(1)` is just another value of `ψ`, and
  `le_nonvanishingOpen_pow` covers `n = 0` by the same induction as every other degree, off
  `Stacks.SectionProduct.nonvanishingOpen_mul` applied to `s = ψ(1) · s`.

**The unit axiom is not assumed.** `VeroneseSections` requires additivity in each degree and
multiplicativity across degrees, but *not* `ψ(1) = 1`. A graded ring map of course satisfies it;
it is omitted because nothing below needs it — `pow ψ 0 = ψ(1)` serves as the basis section in
degree `0` whether or not it is the unit — and leaving it out keeps the datum as weak as the
construction permits.

**The local monoidal instances.** The monoidal structure on `Y.Modules`, and hence `L ^⊗ n`
itself, is available only through the local instances of `Stacks.SheafInternalHom`; they are
reintroduced here with `attribute [local instance]`, exactly as
`StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Power.lean` does. A downstream file that
wants to *state* anything below must do the same. The transported ring structure
`Stacks.SectionRingGeometric.gradedGlobalSectionsCommRing` is deliberately never brought into
scope: its addition is not the direct sum's own instance, which is the elaboration failure its
docstring warns about.

**`W` is a hypothesis, not `Y_s` itself.** The construction needs only an open `W` inside
`Y_{ψ(f)}`, so that is what is assumed. Taking `W = Y_{ψ(f)}` gives the source's chart; leaving it
free lets a caller use the nonvanishing open of a section of `L` rather than of `L ^⊗ 1` — the two
differ by the left unitor `𝟙 ⊗ L ≅ L`, and deferring that transport to the caller keeps it out of
every statement here.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open Stacks.SheafOfModules.TensorSheafification
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powSections mul mulMap powCongr)
open Stacks.SectionProduct (globalSection)
open Stacks.TensorPowerTrivialize (resTop trivEquiv)
open Stacks.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace Stacks.AlgebraicGeometry.ProjChartFromRatios

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso Stacks.SheafInternalHom.isLocalization_sheafify
  Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

/-! ### The product of global sections of tensor powers, on honest sections -/

section Bridge

variable {Y : Scheme.{u}} (L : Y.Modules)

/-- Restriction of global sections to an open, as an additive map. -/
def resTopHom (M : Y.Modules) (V : Y.Opens) : Γ(M, ⊤) →+ Γ(M, V) :=
  AddMonoidHom.mk' (fun x => resTop M x V) fun x y => map_add _ x y

/-- The map `resTopHom M V` sends a global section `x` to its restriction `x|_V`. -/
@[simp] theorem resTopHom_apply (M : Y.Modules) (V : Y.Opens) (x : Γ(M, ⊤)) :
    resTopHom M V x = resTop M x V := rfl

/-- A global section of a tensor power, read as a morphism out of the monoidal unit. This is the
inverse of `Stacks.SectionProduct.globalSection`, and the two are the carrier bridge between the
sections spelling used here and the `Stacks.GradedSections` spelling of the imported facts. -/
def secOf {n : ℕ} (s : Γ(natTensorPow L n, ⊤)) : powSections L n :=
  (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y (natTensorPow L n)).symm s

/-- The map `Stacks.SectionProduct.globalSection` is a left inverse of `secOf`. -/
@[simp] theorem globalSection_secOf {n : ℕ} (s : Γ(natTensorPow L n, ⊤)) :
    globalSection Y (natTensorPow L n) (secOf L s) = s :=
  (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y
    (natTensorPow L n)).apply_symm_apply s

/-- The map `secOf` is a left inverse of `Stacks.SectionProduct.globalSection`. -/
@[simp] theorem secOf_globalSection {n : ℕ} (s : powSections L n) :
    secOf L (globalSection Y (natTensorPow L n) s) = s :=
  (Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv Y
    (natTensorPow L n)).symm_apply_apply s

/-- **The product of two global sections of tensor powers, on honest sections**: multiplication by
the first factor, which is a morphism of sheaves of modules and so acts on sections over every
open, applied to the second. The degree is `n + m` on the nose. -/
def mulSections {n m : ℕ} (s : Γ(natTensorPow L n, ⊤)) (t : Γ(natTensorPow L m, ⊤)) :
    Γ(natTensorPow L (n + m), ⊤) :=
  (mulMap (secOf L s) m).app ⊤ t

/-- The product on honest sections is the product of the section ring of [Stacks, Tag 01CV]. -/
theorem mulSections_globalSection {n m : ℕ} (s : powSections L n) (t : powSections L m) :
    mulSections L (globalSection Y _ s) (globalSection Y _ t)
      = globalSection Y _ (mul s t) := by
  rw [Stacks.SectionProduct.globalSection_mul, mulSections, secOf_globalSection]

/-- **The product restricts to multiplication by the first factor**, over any open. -/
theorem resTop_mulSections {n m : ℕ} (s : Γ(natTensorPow L n, ⊤)) (t : Γ(natTensorPow L m, ⊤))
    (V : Y.Opens) :
    resTop (natTensorPow L (n + m)) (mulSections L s t) V
      = (mulMap (secOf L s) m).app V (resTop (natTensorPow L m) t V) :=
  Stacks.TensorPowerTrivialize.resTop_app _ _ _

variable [Stacks.Ample.IsInvertibleModule Y L]

/-- **`Y_{st} = Y_s ⊓ Y_t`** on honest sections: `Stacks.SectionProduct.nonvanishingOpen_mul`
through the carrier bridge. -/
theorem nonvanishingOpen_mulSections {n m : ℕ} (s : Γ(natTensorPow L n, ⊤))
    (t : Γ(natTensorPow L m, ⊤)) :
    nonvanishingOpen Y (natTensorPow L (n + m)) (mulSections L s t)
      = nonvanishingOpen Y (natTensorPow L n) s ⊓ nonvanishingOpen Y (natTensorPow L m) t := by
  have h := Stacks.SectionProduct.nonvanishingOpen_mul L n m (secOf L s) (secOf L t)
  rwa [← mulSections_globalSection, globalSection_secOf, globalSection_secOf] at h

/-- **The product of global sections of tensor powers is commutative**, up to the transport
`Stacks.GradedSections.powCongr` that the grading forces. The braiding of an invertible module
with itself is trivial (`Stacks.SectionRingGeometric.schemeHasTrivialSelfBraiding`), which is
what `Stacks.GradedSections.mul_comm'` needs. -/
theorem mulSections_comm {n m : ℕ} (s : Γ(natTensorPow L n, ⊤)) (t : Γ(natTensorPow L m, ⊤)) :
    (powCongr L (Nat.add_comm n m)).app ⊤ (mulSections L s t) = mulSections L t s := by
  rw [← globalSection_secOf L s, ← globalSection_secOf L t, mulSections_globalSection,
    mulSections_globalSection, ← Stacks.SectionProduct.globalSection_comp,
    Stacks.GradedSections.mul_comm']

omit [Stacks.Ample.IsInvertibleModule Y L] in
/-- **The ratio is multiplicative in the second factor.** If the restriction of `t` is `y` times
the restriction of `u`, then the same holds for the products with a fixed `s`. One application of
`Scheme.Modules.Hom.app_smul`: multiplication by `s` is a morphism of sheaves of modules. -/
theorem resTop_mulSections_smul_right {n m : ℕ} (s : Γ(natTensorPow L n, ⊤))
    {t u : Γ(natTensorPow L m, ⊤)} {V : Y.Opens} {y : Γ(Y, V)}
    (h : resTop (natTensorPow L m) t V = y • resTop (natTensorPow L m) u V) :
    resTop (natTensorPow L (n + m)) (mulSections L s t) V
      = y • resTop (natTensorPow L (n + m)) (mulSections L s u) V := by
  rw [resTop_mulSections, resTop_mulSections, h, Scheme.Modules.Hom.app_smul]

/-- **The ratio is multiplicative in the first factor.** The companion of
`resTop_mulSections_smul_right`, obtained from it by commuting the product; this is the only place
`Stacks.GradedSections.mul_comm'` is used, and the transport it introduces is `Γ(Y, V)`-linear, so
it passes the scalar through. -/
theorem resTop_mulSections_smul_left {n m : ℕ} {s u : Γ(natTensorPow L n, ⊤)}
    (t : Γ(natTensorPow L m, ⊤)) {V : Y.Opens} {x : Γ(Y, V)}
    (h : resTop (natTensorPow L n) s V = x • resTop (natTensorPow L n) u V) :
    resTop (natTensorPow L (n + m)) (mulSections L s t) V
      = x • resTop (natTensorPow L (n + m)) (mulSections L u t) V := by
  have key : ∀ v : Γ(natTensorPow L n, ⊤),
      resTop (natTensorPow L (n + m)) (mulSections L v t) V
        = (powCongr L (Nat.add_comm m n)).app V
            (resTop (natTensorPow L (m + n)) (mulSections L t v) V) := fun v => by
    rw [← Stacks.TensorPowerTrivialize.resTop_app, mulSections_comm]
  rw [key s, key u, resTop_mulSections_smul_right L t h, Scheme.Modules.Hom.app_smul]

end Bridge

/-! ### The input datum: a degreewise multiplicative family of sections -/

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]

namespace VeroneseSections

variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
 {f : A}

variable [Stacks.Ample.IsInvertibleModule Y L]

/-! ### The ratio by a power of the trivializing section -/

section Ratio

variable (hf : f ∈ 𝒜 d) {W : Y.Opens}


/-! ### The homogeneous ratios, and the chart -/

end Ratio

end VeroneseSections

end Stacks.AlgebraicGeometry.ProjChartFromRatios

end
