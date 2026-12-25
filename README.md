# The integer-indexed coherent power hierarchy with acyclic sets, from stratified Boffa-ZF

A Lean 4 formalization. It modifies version 3 of the
[coherent internal ascending hierarchy](https://github.com/zaljohar/coherent-internal-ascending-hierarchy/tree/version3):
the base tier is taken out, so that the hierarchy is indexed by an internal two-sided chain J, a
**ℤ-sequence**. Every set is ∈-acyclic. The proof starts from Boffa set theory with an automorphism
j, with stratified Separation and Replacement and **without Foundation**.

**This branch, `boffa-stratified`, contains the direct proof. It does not start from a model of NF.**
The earlier proof, which does, is on
[main](https://github.com/zaljohar/Internal-Z-Hierarchy-NF/tree/main). Its files are still here and
are described [below](#earlier-results-from-nf).

## Main theorem

`IZ.Dir.boffa_to_hza` in [InternalZ/Direct/Shift.lean](InternalZ/Direct/Shift.lean):

> Every model of stratified Boffa set theory with j yields a model of the acyclic ℤ-sequence theory.

So if the starting theory is consistent, the ℤ-sequence theory is consistent.

The starting theory is in turn consistent if the theory that version 3 starts from is. That theory is
ZF, with Foundation and with the full schemata, together with an automorphism j and a cardinal κ with
j(κ) = 2^κ. In [InternalZ/Direct/Source.lean](InternalZ/Direct/Source.lean):

| Theorem | Content |
|---|---|
| `IZ.Dir.zf_boffa` | Every model of the theory of version 3 is a model of the starting theory, with the same ∈ and the same j |
| `IZ.Dir.zf_to_hza` | Every model of the theory of version 3 yields a model of the ℤ-sequence theory |

By a theorem of [HANSON-PROOF](https://github.com/zaljohar/HANSON-PROOF/tree/complete), Con(ZF) gives
a model of the theory of version 3. The project in [link/](link/Link.lean) imports both developments
and checks the whole chain as one theorem, `Link.hza_of_conZF`: **Con(ZF) implies that the ℤ-sequence
theory has a model.**

The ℤ-sequence is still constructed in the starting theory, without Foundation and with stratified
schemata only.

## The starting theory

`IZ.IsBoffa` in [InternalZ/Direct/Theory.lean](InternalZ/Direct/Theory.lean), in the language
∈, =, Set, j. Here **x D y** means that x belongs to every transitive set t with y ⊆ t.

| Axiom | Content |
|---|---|
| Extensionality | For sets only; every nonempty object is a set. There may be many empty objects that are not sets |
| Empty Set, Pairing, Union, Power Set | As usual |
| Separation, Replacement | For stratified formulas of ∈, =, with arbitrary parameters; j is excluded |
| Transitive sets | Every object is a subset of a transitive set |
| Acyclicity | If y D x, then not y D y |
| Automorphism | j is a bijection of the universe that preserves ∈ and Set |
| Boffa's shift | There is a set X and a set-coded bijection from j(X) onto the power set of X |
| Infinity | Some set-coded injection of X into itself misses a point |

Foundation is not assumed. The schemata need not mention Set, since x is a set iff it is nonempty or
equal to the parameter ∅.

## The ℤ-sequence theory

`IZ.IsHZA` in [InternalZ/AcyclicTheory.lean](InternalZ/AcyclicTheory.lean), with the axioms `Core` of
[InternalZ/Theory.lean](InternalZ/Theory.lean), in the language ∈, =, ∅, J, P, e, F. The membership of
the hierarchy is ∈ itself, the only membership of the theory. An object is a set if it is ∅ or nonempty.

| Axiom | Content |
|---|---|
| Ambient | Extensionality for sets, Empty Set, Pairing, Union, Power Set |
| Schemata | Separation and Replacement for all stratified formulas of ∈, =, with arbitrary parameters; F is excluded |
| Indices | J is a nonempty set of singletons, closed under a ↦ {a} and under predecessor, with no proper nonempty subset closed both ways; J is infinite |
| Urelements | e is a one-to-one set function on J whose values are exactly the objects that are not sets |
| Powers | P is a set function on J, and P({a}) = {nonempty subsets of P(a)} ∪ {e(a)} |
| Disjointness | The tiers P(a) are pairwise disjoint and contain neither ∅ nor an index |
| Shift | F maps P(a) one-to-one onto P({a}), F(x) = F[x] on the tiers, and F(x) = x outside them |
| Acyclicity | Every object is acyclic: if y D x, then not y D y |
| Transitive exclusion | If x ∈ P(a) and y D x, then y ∉ P(a) |

F is a primitive symbol for an external function, as j is in the starting theory.

## How the proof works

1. **The set X.** Boffa's shift passes from a set to its power set and to its set of singletons. This
   gives an X with a set-coded pairing function. The shift assigns to each x ∈ X, through j(x), a
   subset s(x) of X, and every subset of X is s(x) for exactly one x.
2. **The chain.** The natural numbers coded in X have an automorphism θ induced by j. The step of the
   integers is S(z) = θ(z) + 1. It has no fixed point, by parity, and no set splits the chain.
3. **The tiers.** The tier with label z consists of the objects t(x, z), x ∈ X. The members of
   t(x, S(z)) are the t(w, z) with w ∈ s(x). The index with label S(z) is the singleton of the index
   with label z.
4. **The shift F.** F(t(x, z)) = t(x, S(z)), and F(v) = v for all other objects.
5. **The other sets.** They are added in levels over the tiers. For such an object v, the members are
   the elements of j(v) other than a fixed marker.
6. **Separation and Replacement.** Set-coded permutations move any object into a low level and fix the
   parameters, so quantifiers can be bounded by a level. Applying jⁱ to the variables of type i then
   removes j from the formula, and stratified Separation in the starting model suffices.
7. **Acyclicity.** For every object x there is a transitive set t with x ⊆ t and x ∉ t. For x in a
   tier, t consists of tier objects and indices with other labels.

Taken from version 3 are Boffa's shift, the recoding of membership by a definable map, induction inside
the model, and the transitive sets of step 7. Version 3 obtains F from a saturated model; here F comes
directly from the shift.

## Why the starting theory is consistent relative to version 3

- **Transitive sets, acyclicity.** In ZF with Foundation, every set is a subset of a transitive set,
  and every set is acyclic.
- **The shift.** If a ∈ κ, then j(κ) = 2^κ says that j(a) and the power set of a are equinumerous.
- **Infinity.** If every natural number injects into a, then the set of the subsets of the power set
  of a is infinite, and it also has a shift. Otherwise a is finite. Then let m be the largest of the
  sets ∅, P(∅), P(P(∅)), … that injects into a. The shift makes j(m) = P(m). This contradicts parity:
  j maps the even members of this sequence to even ones.

## Infinity follows from the shift

The last axiom of the starting theory, that X is infinite, is redundant. `IZ.Dir.Sh.inf` in
[InternalZ/Direct/Infinite.lean](InternalZ/Direct/Infinite.lean) proves that if some set has a shift,
then some infinite set has one. `IZ.Dir.sh_to_hza` obtains the ℤ-sequence without that axiom.

The proof uses stratified conditions only. For a finite set, consider the parity of the number of
times that the logarithm of its size can be taken. It is the same for X, for j(X) and for the set of
singletons of X. It is different for the power set of X. But j(X) and the power set of X have the same
size, so X, its set of singletons and its power set cannot all be finite.

## What is and is not proved

- The theorem is about models. In the ℤ-sequence theory the membership is ∈ itself. In the model that
  is constructed, the relation that interprets ∈ is defined from the ∈ and j of the starting model, as
  in version 3. The theorem does not say that the starting model contains the sequence under its own ∈.
- The relation of the constructed model is acyclic. With the labels z removed, "w ∈ s(x)" would be a
  relation of the type of NF. It is used only to define membership between tiers with consecutive labels.
- NF is an outcome, not a hypothesis. In every model of the ℤ-sequence theory, a tier P(a) with
  `x E y ↔ x ∈ F(y)` is a model of NF (`IZ.hza_to_nf` in [InternalZ/Acyclic.lean](InternalZ/Acyclic.lean)).
- In the main development the consistency of the theory of version 3 is a hypothesis. It is derived from
  Con(ZF) only in `link/`, by the theorem of HANSON-PROOF. `IZ.IsBoffaZF` in
  [InternalZ/Direct/BoffaZF.lean](InternalZ/Direct/BoffaZF.lean) restates the theory of version 3 here;
  this repository and that of version 3 are not linked by a formal proof.
- Infinity holds in the form "J is infinite". The axiom that some set contains ∅ and is closed under
  x ∪ {x} (axiom 7 of version 3) is not part of the ℤ-sequence theory.

## Paper

*A Coherent Power Hierarchy Indexed by the Integers in which Every Set is Acyclic*:
[PDF](paper/acyclic-z-hierarchy.pdf), [LaTeX](paper/acyclic-z-hierarchy.tex). It contains the axioms
and the full proofs of the results above.

## Files of the direct proof

| File | Content |
|---|---|
| `Direct/Theory` | The starting theory; iterates of j |
| `Direct/Calc`, `Direct/Emb` | Stratified definability; set-coded relations and injections |
| `Direct/Chain` | The integers over an abstract model of the numbers; no set splits the chain |
| `Direct/Frame` | The numbers in X and the automorphism θ |
| `Direct/Levels` | The levels above the tiers, and permutations of the structure |
| `Direct/Schemata` | Removal of j; stratified Separation and Replacement |
| `Direct/Base` | The tier objects, the indices and their membership |
| `Direct/Hier` | J, P, e, F and all axioms of the ℤ-sequence theory |
| `Direct/Shift` | X and its pairing function from Boffa's shift; the main theorem |
| `Direct/Full` | Definability without stratification |
| `Direct/BoffaZF` | The theory of version 3; iteration, transitive sets and acyclicity in it |
| `Direct/Source` | The set of the shift can be taken infinite; version 3's theory gives the starting theory |
| `Direct/Size` | Sizes of finite sets and 2^m ≤ n, by type-level conditions |
| `Direct/Infinite` | Infinity follows from the shift |
| `AcyclicTheory` | The ℤ-sequence theory; facts on acyclicity |

None of these files imports the files on NF.

## Checking the direct proof

```bash
lake build InternalZ.Direct.Infinite
```

```bash
lake env leanchecker --fresh InternalZ.Direct.Infinite
```

The first command compiles the proof, the second replays it in a fresh Lean kernel. The theorems use
only the axioms `propext`, `Classical.choice` and `Quot.sound`. Mathlib is not used. The script
`scripts/verify.sh` and the GitHub workflow check the direct proof together with the earlier results.
The overview of the dependency graph shows the earlier results only.

The link to HANSON-PROOF is a separate project, since it needs Mathlib and Lean 4.36.0. The files of
this repository are compiled there with that version. It is not part of `scripts/verify.sh`:

```bash
cd link && lake exe cache get && lake build && lake env lean Audit.lean
```

# Earlier results, from NF

The rest of this file describes the earlier development, in which the same ℤ-sequence theory is
obtained from a model of NF. The direct proof above does not use it.

## The acyclicity theorem

`IZ.acyclic_iff_nf` in [InternalZ/Acyclic.lean](InternalZ/Acyclic.lean): the ℤ-sequence theory has a
model iff NF has a model.

| Theorem | Content |
|---|---|
| `acyclic_iff_nf` | The acyclic theory has a model iff NF has a model |
| `no_univ`, `no_self`, `no_pow` | There is no universal set, no x ∈ x, and no set that contains all its subsets |
| `acyc_iff` | All objects are acyclic iff each is a subset of a transitive set that does not have it as a member |
| `acyc_iff'` | All objects are acyclic iff there are no x, y with x D y and y D x |
| `hza_to_nf` | In every model, a tier P(a) with `x E y ↔ x ∈ F(y)` is a model of NF |
| `Sm.isHZA_strU` | The model built from a model of NF |
| `Sm.elem` | Stratified formulas do not distinguish the small structure from the large one |

**Idea of the proof from NF.** Inside a model of NF, a new membership is defined whose sets are the subsets of a
definable ideal. The integer chain and its tiers, built with the step S(z) = T(z) + 1, form the
bottom level. The model consists of the objects of finite rank over this level. Type-level
bijections move any bounded set into a low level and fix the parameters, so the model is
elementary for stratified formulas. This gives Separation and Replacement.

**Limits.**

- Foundation and the full schemata of version 3 cannot be kept: Foundation contradicts the
  two-sided chain, and `hartogs` refutes unrestricted Separation and Replacement.
- The theorem is proved for the existence of models.
- The paper `paper/internal-z-hierarchy.tex` describes the version without acyclicity.

## The theory H_Z, without acyclicity

H_Z does not require acyclicity, and it includes Infinity in the usual form. This part accompanies
the paper *An Internally Integer-Indexed Coherent Power Hierarchy Equiconsistent with New
Foundations*.

### Main theorem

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

### The axioms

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

### Further results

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

### Files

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
| `Acyclic` | The model of the acyclic theory built from NF, and the acyclicity theorem |
| `Results` | One theorem, `IZ.results`, collecting the acyclicity theorem and the results of the paper |

### Verification

```bash
bash scripts/verify.sh
```

The script rebuilds everything, replays all declarations in a fresh Lean kernel
(`leanchecker --fresh`), checks all endpoints with the independent checker nanoda if the toolchain ships it, runs the semantic tests in `Tests.lean`, and checks that the
endpoints use only `propext`, `Classical.choice` and `Quot.sound`. Logs are in `verification/`.
There are no dependencies besides Lean itself; Mathlib is not used.

### Dependency graph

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

### Scope

All theorems and propositions of the paper are formalized. Con(NF) itself is not proved here;
it is only used as a hypothesis. The differences between the formal proofs and the text are
listed in the section on formal verification of the paper.
