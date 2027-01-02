-- Adapted for Lean 4.35.0 from AxiomMath/Stacks@d759079eeb1f37f8ae49e7c725b6b6838ac64a9e (StacksCore.Tactic.EgaSgaAttribute).
module

public import Lean.Data.Name

/-! # Bibliographic data for EGA and SGA

References associated with declarations are recorded in the corresponding module notes.
This module provides reference data types and pure parsers. -/

@[expose] public section

open Lean

namespace Stacks.EgaSga

/-- The two collections. -/
inductive Work where
  | ega
  | sga
  deriving BEq, Hashable, Inhabited, Repr

/-- A recorded reference: `ref` is the validated reference string, e.g. `"IV 5.8.6"`. -/
structure Ref where
  /-- The declaration carrying the reference. -/
  declName : Name
  /-- EGA or SGA. -/
  work : Work
  /-- The validated reference, e.g. `"IV 5.8.6"` or `"4 IV 4.9.4"`. -/
  ref : String
  /-- What the declaration covers when it is not the whole item, e.g. `"(ii)"`. -/
  comment : String
  deriving BEq, Hashable, Inhabited, Repr

/-- A printed number: positive integers separated by dots, e.g. `5.8.6` or `23.1.1.2`. -/
def isNumber (s : String) : Bool :=
  let parts := s.splitOn "."
  parts.length ≥ 2 && parts.all fun p => !p.isEmpty && p.all Char.isDigit

/-- The installment of EGA in which section `sec` of volume `vol` is printed.  EGA IV₁
(Publ. Math. IHÉS 20) holds Chapter 0, §§14–23, and Chapter IV, §1 only; IV₂ starts at §2. -/
def egaPart (vol : String) (sec : Nat) : Option String :=
  match vol with
  | "0" =>
    if sec ≤ 7 then some "0_I (in EGA I)"
    else if sec ≤ 13 then some "0_III (in EGA III₁)"
    else if sec ≤ 23 then some "0_IV (in EGA IV₁)" else none
  | "I" => if 1 ≤ sec ∧ sec ≤ 10 then some "I" else none
  | "II" => if 1 ≤ sec ∧ sec ≤ 8 then some "II" else none
  | "III" =>
    if 1 ≤ sec ∧ sec ≤ 5 then some "III₁"
    else if sec ≤ 7 then some "III₂" else none
  | "IV" =>
    if sec = 1 then some "IV₁"
    else if 2 ≤ sec ∧ sec ≤ 7 then some "IV₂"
    else if sec ≤ 15 then some "IV₃"
    else if sec ≤ 21 then some "IV₄" else none
  | _ => none

/-- Validate an EGA reference `"VOL NUMBER"` and render it for the docstring. -/
def parseEga (ref : String) : Except String String := do
  let [vol, num] := (ref.splitOn " ").filter (· ≠ "") |
    throw s!"expected \"VOLUME NUMBER\", e.g. \"IV 5.8.6\", got \"{ref}\""
  unless isNumber num do throw s!"\"{num}\" is not a printed number such as 5.8.6"
  let sec := ((num.splitOn ".").headD "0").toNat!
  let some part := egaPart vol sec |
    throw s!"EGA {vol} has no section {sec} (volumes: 0, I, II, III, IV)"
  return s!"EGA {part}, §{sec}, ({num})"

/-- SGA volumes. -/
def sgaVolumes : List String := ["1", "2", "3", "4", "4½", "5", "6", "7"]

/-- An exposé: a Roman numeral, possibly with a suffix as in `Vbis` or `VIIB`, or `0`
(the introductory exposé of SGA 6). -/
def isExposé (s : String) : Bool :=
  s == "0" || (s.front ∈ ['I', 'V', 'X'] && s.all Char.isAlpha)

/-- An SGA number: dot-separated components of letters and digits, since some items are
numbered inside appendices (`App.1.1`) or by clause (`1.1(a)`). -/
def isSgaNumber (s : String) : Bool :=
  let parts := s.splitOn "."
  let allowed (c : Char) : Bool := c.isAlphanum || c == '(' || c == ')'
  parts.all (fun p => !p.isEmpty && p.all allowed) && s.any Char.isDigit

/-- Validate an SGA reference `"VOL EXPOSÉ NUMBER"` and render it for the docstring.
SGA 4½ has named parts instead of numbered exposés; they are written as one word with
underscores for spaces (`Th_finitude`). -/
def parseSga (ref : String) : Except String String := do
  let [vol, exp, num] := (ref.splitOn " ").filter (· ≠ "") |
    throw s!"expected \"VOLUME EXPOSÉ NUMBER\", e.g. \"4 IV 4.9.4\", got \"{ref}\""
  unless vol ∈ sgaVolumes do throw s!"SGA has no volume {vol} (volumes: {sgaVolumes})"
  unless vol == "4½" || isExposé exp do throw s!"\"{exp}\" is not an exposé numeral"
  unless isSgaNumber num do throw s!"\"{num}\" is not a printed number such as 4.9.4"
  let exposé := if vol == "4½" then exp.replace "_" " " else s!"Exp. {exp}"
  return s!"SGA {vol}, {exposé}, ({num})"

/-- A comment as it appears after a reference: clauses such as `(ii)` keep their own
parentheses, anything else is parenthesized. -/
def commentSuffix (comment : String) : String :=
  if comment.isEmpty then "" else if comment.startsWith "(" then s!" {comment}" else
    s!" ({comment})"

/-- The longest comment accepted: a clause marker, not an explanation. -/
def maxCommentLength : Nat := 24

end Stacks.EgaSga
