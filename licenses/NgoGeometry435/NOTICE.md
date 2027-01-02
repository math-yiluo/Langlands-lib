# Selected geometry modules for Lean 4.35.0

This collection contains adaptations of Apache-2.0 sources. Original author and copyright notices are retained where present. File headers identify the respective inputs. See the accompanying source table for the exact path, revision and contents of every source.

- AxiomMath/Stacks at d759079eeb1f37f8ae49e7c725b6b6838ac64a9e. Selected modules and additional declarations were separated from the existing extracts.
- n-yamaguchi-0729/EtaleCohomology at c89d2c5ce20c8398c2e68c5c159291a934093df9. The selection covers coefficient, descent and cohomological prerequisites.
- formal-arithmetic-geometry/weil-conjectures at 87f502c3c4df317abcd36def111a6a5e41bb1cd3. Modules were moved into a separate source tree with local options and three supplemental extracts.
- leanprover-community/mathlib4 at b19a33db3379b26e9dd8e640ee93c4f0548fca0a. Only the selected Yoneda cocones were ported into the compatibility module.

The installed compiler, Mathlib revision and Weil package are unchanged. This collection does not transfer ownership of existing modules.

The EGA and SGA bibliography and supplemental Stacks references are in the module notes. The two citation helper modules retain the pure parsers and the standard Mathlib reference mechanism. The custom environment extensions and commands are omitted.
