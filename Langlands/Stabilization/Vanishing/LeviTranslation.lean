import Langlands.Stabilization.Vanishing.LeviRestriction

/-! # Translation of the canonical transfer on a fixed endoscopic Levi -/

noncomputable section
open Langlands.Global Langlands.Stabilization.Geometric Langlands.Endoscopy.Global
open scoped Classical

namespace Langlands.Stabilization.Vanishing

variable {F : Type} [Field F] [NumberField F] {S : Setting F}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
  {L : LeviRows S V} {A B : Ambient S ζ}

/-- The three local terms evaluated on the endoscopic Levi with its
fixed embedding, independent of any ambient lift. -/
abbrev LeviTerms (L : LeviRows S V) :=
  ∀ (i : V) (q : (L.atPlace i).Row) (p : SourcePoint S i.val),
    (L.atPlace i).Matches q p → Fin 3 → ℂˣ

namespace Restriction

/-- Local restriction of I, II, and III₂ at the input pair. The
change-of-embedding character occurs only in III₂. -/
def Restricts (X : Restriction L A) (N : LeviTerms L) {C : ZCover S}
    (P : CanonicalData C A.data) (q : L.Row) (p : LeviRows.Points S V) (h : L.Matches q p) : Prop :=
  ∀ i k, P.numerator (X.pairs q p h) (X.correction q) i k = N i (q i) (p i) (h i) k

end Restriction

/-- The relative and absolute pairings needed for one matching pair and
two global data related by a shift on the dual side. -/
structure ShiftPair (C : ZCover S) (N : LeviTerms L)
    (X : Restriction L A) (Y : Restriction L B)
    {U : V → Type} [∀ i, CommGroup (U i)] (χ : ∀ i, U i →* ℂˣ) (z : ∀ i, U i)
    (q : L.Row) (p : LeviRows.Points S V) (h : L.Matches q p) where
  first : CanonicalData C A.data
  second : CanonicalData C B.data
  first_levi : X.Restricts N first q p h
  second_levi : Y.Restricts N second q p h
  between : V → ℂˣ
  atPlace : ∀ i : V, LocalComparison (Field.absoluteGaloisGroup (AtPlace F i.val)) (z i) (χ i)
    (first.pieces.inv i.val (first.lift i.val (X.pairs q p h i))
      (first.lift i.val (first.base.atPlace i.val)))
    (second.pieces.inv i.val (second.lift i.val (Y.pairs q p h i))
      (second.lift i.val (second.base.atPlace i.val))) (between i)
  outside : ∀ v ∉ V, OutsideComparison.{0} (first.baseTerms v 0) (first.compactI v)
    (second.baseTerms v 0) (second.compactI v)
  adelic : ∀ O, first.Complete V O → second.Complete V O →
    AdelicComparison.{0} (first.law.pairing first.base) (second.law.pairing second.base)
      ((∏ i, between i) * ∏ o : O, first.absolute o.val / second.absolute o.val)

/-- Comparison data are required only on the common matching locus. -/
def Shift (C : ZCover S) (N : LeviTerms L)
    (X : Restriction L A) (Y : Restriction L B)
    {U : V → Type} [∀ i, CommGroup (U i)] (χ : ∀ i, U i →* ℂˣ) (z : ∀ i, U i) : Prop :=
  ∀ q p (h : L.Matches q p), Nonempty (ShiftPair C N X Y χ z q p h)

/-- Factor comparison on all strongly regular pairs and equality on tests. -/
def Transforms (J : SourceTests S ζ V) (X : Restriction L A) (Y : Restriction L B)
    (a : ℂˣ) : Prop :=
  (∀ q p, Y.factor q p = a.val * X.factor q p) ∧
    Y.transfer J = a.val • X.transfer J

/-- Lemma 9.2 with both orientations of translation. In the order of
(9.9) the inverse shift gives the positive exponent. -/
def LeviTranslationStatement {F : Type} [Field F] [NumberField F] {S : Setting F}
    {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {V : Finset (Place F)}
    (J : SourceTests S ζ V) (L : LeviRows S V) (C : ZCover S) (N : LeviTerms L)
    {A B : Ambient S ζ} (X : Restriction L A) (Y : Restriction L B)
    {U : V → Type} [∀ i, CommGroup (U i)] (χ : ∀ i, U i →* ℂˣ) (z : ∀ i, U i) : Prop :=
  (Shift C N X Y χ z → Transforms J X Y (∏ i, χ i (z i))⁻¹) ∧
  (Shift C N X Y χ z⁻¹ → Transforms J X Y (∏ i, χ i (z i)))

end Langlands.Stabilization.Vanishing
