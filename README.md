# Internally integer-indexed coherent power hierarchy, with acyclicity

A Lean 4 formalization of a set theory without Foundation in which a coherent power hierarchy is
indexed by an internal two-sided chain of singletons, and **every set is acyclic**. The theory has
a model if and only if Quine's **NF** has one. It has no universal set. It carries the internally
indexed ascending hierarchy of
[coherent-internal-ascending-hierarchy](https://github.com/zaljohar/coherent-internal-ascending-hierarchy/tree/version3)
(version 3) over to the integers.

The earlier version, without acyclicity, is on the branch
[without-acyclicity](https://github.com/zaljohar/Internal-Z-Hierarchy-NF/tree/without-acyclicity).
Its results are also contained here, since the new proof uses them.

## The acyclicity theorem

Define, for a transitive set t meaning that every member of t is a subset of t:

- **x D y** iff x ∈ t for every transitive set t with y ⊆ t.
- **x is acyclic** iff for all y, y D x implies not y D y.

`IZ.acyclic_iff_nf` in [InternalZ/Acyclic.lean](InternalZ/Acyclic.lean): the acyclic theory has a
model iff NF has a model. The axioms (`IZ.IsHZA`) are:

| Axiom | Content |
|---|---|
| Ambient | Extensionality for sets, Empty Set, Pairing, Union, Power Set |
| Schemata | Separation and Replacement for all stratified formulas of ∈, =, with arbitrary parameters; F is excluded |
| Hierarchy | H1–H7 below: J, P and e are sets, J is an infinite two-sided chain, F is the coherent external shift |
| **Acyclicity** | Every object is acyclic |
| **Transitive exclusion** | If x ∈ P(a) and y D x, then y ∉ P(a) |

| Theorem | Content |
|---|---|
| `acyclic_iff_nf` | The acyclic theory has a model iff NF has a model |
| `no_univ`, `no_self`, `no_pow` | There is no universal set, no x ∈ x, and no set that contains all its subsets |
| `acyc_iff` | All objects are acyclic iff each is included in a transitive set that omits it |
| `acyc_iff'` | All objects are acyclic iff there are no x, y with x D y and y D x |
| `hza_to_nf` | In every model, a tier P(a) with `x E y ↔ x ∈ F(y)` is a model of NF |
| `Sm.isHZA_strU` | The model built from a model of NF |
| `Sm.elem` | Stratified formulas do not distinguish the small structure from the large one |

**Proof idea.** Inside a model of NF, a new membership is defined whose sets are the subsets of a
definable ideal. The integer chain and its tiers, built with the step S(z) = T(z) + 1, form the
bottom level. The model consists of the objects of finite rank over this level. Type-level
bijections move any bounded set into a low level and fix the parameters, so the model is
elementary for stratified formulas. This gives Separation and Replacement.

**Limits.**

- Infinity is present only in the form "there is an infinite set", namely J. The axiom that some
  set contains ∅ and is closed under x ∪ {x} (axiom 7 of version 3) is not part of the theory and
  fails in this model. Whether it can be added, assuming only Con(NF), is open.
- Foundation and the full schemata of version 3 cannot be kept: Foundation contradicts the
  two-sided chain, and `hartogs` refutes unrestricted Separation and Replacement.
- The theorem is proved for the existence of models.
- The paper in `paper/` describes the version without acyclicity.

# The theory H_Z, without acyclicity

H_Z does not require acyclicity, and it includes Infinity in the usual form. This part accompanies
the paper *An Internally Integer-Indexed Coherent Power Hierarchy Equiconsistent with New
Foundations*.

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
| `Small` | A type-level pair; the membership whose sets are the subsets of an ideal |
| `Levels` | Finite ranks; elementarity for stratified formulas |
| `Acyclic` | The acyclic theory, its model, and the acyclicity theorem |
| `Results` | One theorem, `IZ.results`, collecting the acyclicity theorem and the results of the paper |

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
of every project theorem from the graph and stops if they differ from a separate traversal in Lean. The parser
and macro declarations of the project's tactics are omitted. Static versions are
`site/overview.svg`, `site/modules.svg` and `site/foundations.svg`. To regenerate, after a build
(needs Node and npm):

```bash
bash scripts/proofgraph/build.sh
```

The GitHub workflow regenerates the graph, tests it in a browser and uploads it as the artifact
`internal-z-hierarchy-proof-graph`. From `main` it also publishes the graph at
<https://zaljohar.github.io/Internal-Z-Hierarchy-NF/> (the Pages source must be GitHub Actions).

## Scope

All theorems and propositions of the paper are formalized. Con(NF) itself is not proved here;
it is only used as a hypothesis. The differences between the formal proofs and the text are
listed in the section on formal verification of the paper.
