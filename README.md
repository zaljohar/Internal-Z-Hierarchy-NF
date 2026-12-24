# Internally integer-indexed coherent power hierarchy and NF

A Lean 4 formalization of the equiconsistency of Quine's **NF** with the theory **H_Z** of a
power hierarchy indexed by an internal two-sided chain of singletons, with an external
coherent shift. It accompanies the paper *An Internally Integer-Indexed Coherent Power
Hierarchy Equiconsistent with New Foundations*.

## Main theorem

`IZ.main` in [InternalZ/Main.lean](InternalZ/Main.lean): the following are equivalent.

- `H_Z` has a model.
- The tier-bounded fragment `H_Z^-` has a model.
- `NF` has a model.

The syntactic form is also formalized, in [Theories](InternalZ/Theories.lean) and
[Interpretability](InternalZ/Interpretability.lean). There the three theories are explicit sets
of first-order formulas with a natural deduction system, whose completeness is proved in
[Logic](InternalZ/Logic.lean).

- `IZ.con_main`: Con(H_Z) ⇔ Con(NF) and Con(H_Z^-) ⇔ Con(NF).
- `IZ.nf_interprets_hz`: a parameter-free translation takes theorems of H_Z to theorems of NF.
- `IZ.hzb_interprets_nf`: H_Z^- proves every theorem of NF relativized to P(a), for all a ∈ J.
- `IZ.nf_to_hz`: every model of NF carries a model of H_Z on the same universe.
- `IZ.isNF_tier`: in every model of H_Z^-, each tier P(a) with `x E y ↔ x ∈ F(y)` is a model of NF.

No infinity assumption is made about NF. `IZ.infinity` proves it inside NF, by a parity argument.

## The axioms

They are stated in [InternalZ/Theory.lean](InternalZ/Theory.lean), in the language
∈, =, ∅, J, P, e, F.

| Axiom | Content |
|---|---|
| A1–A4 | Extensionality for sets, Empty Set, Pairing, Union, Power Set, Infinity |
| A5, A6 | Separation and Replacement for all stratified formulas of ∈, =, with arbitrary parameters; F is excluded |
| H1 | J is a nonempty set of singletons, closed under a ↦ {a} and under predecessor |
| H2 | J has no proper nonempty subset closed both ways, and J is not finite |
| H3 | e is an injective set function on J whose values are exactly the urelements |
| H4 | P is a set function on J, and P({a}) = {nonempty subsets of P(a)} ∪ {e(a)} |
| H5 | The tiers are pairwise disjoint and contain neither ∅ nor an index |
| H6 | F maps P(a) bijectively onto P({a}), and F(x) = F[x] on the hierarchy |
| H7 | F(x) = x outside the hierarchy |

H_Z^- restricts A5 and A6 to formulas whose quantifiers are bounded by tiers and whose
parameters are elements of the hierarchy.

## Further results

| Theorem | Content |
|---|---|
| `hartogs`, `no_full_schemata` | With Separation and Replacement for all formulas, H1, H4 and "each e(a) has no elements" are inconsistent |
| `degenerate` | Without "e(a) has no elements", H4 has the solution P(a) = e(a) = {a} |
| `no_cycle` | The chain of indices has no cycle |
| `F_perm` | F is a permutation of the universe, in every model of the hierarchy axioms |
| `union_inter` | The set of tiers, its union and its intersection exist; the intersection is ∅; the union is not its own power set |
| `shared_empty`, `no_self_power` | With a shared empty set the intersection would be its own power set, which full Separation refutes |
| `sep_tier` | In H_Z^-, Separation on a tier does not need the stratification requirement |
| `F_restr`, `F_set_iff` | In the model, F restricted to a tier is a set, and F is a set iff the Axiom of Counting holds |
| `tiers_equinumerous` | In the model, any two tiers are equinumerous |

## Files

| File | Content |
|---|---|
| `Syntax` | Formulas, satisfaction, stratification, models of NF |
| `Def`, `Terms` | Calculus of stratified definability; the tactic `strat` |
| `Sets`, `Cardinals` | Pairs, Frege numbers, the operation T, doubling, order |
| `Infinity` | NF proves that the universe is infinite |
| `Chain` | The integers, S(z) = T(z) + 1, and connectedness of the chain |
| `Membership` | The function g that defines the new membership |
| `Theory` | The axioms of H_Z and H_Z^- |
| `Model` | NF ⇒ H_Z |
| `Interpretation` | H_Z^- ⇒ NF |
| `Main` | The main theorem, for models |
| `Pairs`, `Tiers` | General facts about the hierarchy axioms |
| `Uniform` | First-order definability, uniform in a family of structures |
| `Hartogs` | The obstruction for unrestricted schemata |
| `Shift` | The shift F in the model |
| `Logic` | Natural deduction, soundness, completeness |
| `Theories` | NF, H_Z, H_Z^- as explicit theories; equiconsistency |
| `Interpretability` | Mutual interpretability |
| `Results` | One theorem, `IZ.results`, collecting the results of the paper |

## Verification

```bash
bash scripts/verify.sh
```

The script rebuilds everything, replays all declarations in a fresh Lean kernel
(`leanchecker --fresh`), checks all endpoints with the independent checker nanoda if the toolchain ships it, runs the semantic tests in `Tests.lean`, and checks that the
endpoints use only `propext`, `Classical.choice` and `Quot.sound`. Logs are in `verification/`.
There are no dependencies besides Lean itself; Mathlib is not used.

## Dependency graph

[site/index.html](site/index.html) is an interactive explorer of the proof, in one self-contained
file that opens directly in a browser. It has five views.

- *Overview*: the main results and what they rest on. A dashed arrow passes through declarations
  that are not shown.
- *Modules*: the Lean files, with their theorems.
- *Dependencies* and *Used by*: the direct references of any declaration.
- *Foundations*: a shortest path to each axiom.

Clicking a box shows its exact Lean type, hypotheses and axioms, and the source. The data come
from the compiled environment, not from the text of the files. The generator computes the axioms
of every project theorem from the graph and stops if they differ from Lean's own answer. The parser
and macro declarations of the project's tactics are omitted. Static versions are
`site/overview.svg`, `site/modules.svg` and `site/foundations.svg`. To regenerate, after a build
(needs Node and npm):

```bash
bash scripts/proofgraph/build.sh
```

The GitHub workflow regenerates the graph, tests it in a browser and uploads it as the artifact
`internal-z-hierarchy-proof-graph`. If the repository variable `PUBLISH_PROOF_GRAPH` is `true` and
the Pages source is GitHub Actions, it also publishes the graph from `main`.

## Scope

All theorems and propositions of the paper are formalized. Con(NF) itself is not proved here;
it is only used as a hypothesis. The differences between the formal proofs and the text are
listed in the section on formal verification of the paper.
