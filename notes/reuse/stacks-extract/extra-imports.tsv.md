# `extra-imports.tsv`

This page holds the table `extra-imports.tsv` as it is, in the code block below. To use it, save the content of the block under that name.

```text
# Imports that a file of the extract needs beyond the modules whose constants its kept terms use
# or its kept text names, found by compiling: module of the extract<TAB>imported module<TAB>why.
StacksFrontier.Homology.DerivedCategory.Monoidal.Invertible	Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90	line 401 elaborates only when an instance on the carrier of an object of a module category is in scope: with groupCohomology.H1ofAutOnUnitsUnique the search for Subsingleton of the carrier of an unknown object waits until the object is known, without it the search fails at once; the uncut file has the module in its import closure (probe of 4 December 2026)
```
