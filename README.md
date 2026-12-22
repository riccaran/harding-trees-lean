# Harding trees maximize tie-permitting labeled histories

[![Verify](https://github.com/riccaran/harding-trees-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/riccaran/harding-trees-lean/actions/workflows/verify.yml)

A complete Lean 4 proof of Conjecture 14(ii) of E. H. Dickey and N. A. Rosenberg
([Discrete Applied Mathematics 391 (2026) 192–203](https://doi.org/10.1016/j.dam.2026.04.032),
[arXiv:2511.16799](https://arxiv.org/abs/2511.16799)), with a paper that explains the argument.

## The result

Take a rooted binary tree shape with `n` leaves. A *tie-permitting labeled history* with `z` events
assigns one of `z` event times to every internal node, so that every time is used and times strictly
increase from the root towards the leaves. Nodes that are not ancestors of one another may share a
time. In biology, these are the possible orders of the divergence events of an evolutionary tree when
simultaneous events are allowed.

**Theorem.** For every `n` and every `z`, no shape with `n` leaves has more histories with exactly `z`
events than the Harding tree with `n` leaves.

In Lean ([`lean/Prova_completa.lean`](lean/Prova_completa.lean)):

```lean
theorem dr14_ii :
    ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, T.storie z ≤ (harding n).storie z
```

`Forma` is a shape, `foglie` its number of leaves, `storie z` its number of histories with `z` events.
Identifiers are in Italian; [`lean/README.md`](lean/README.md) has a glossary.

## Status: what is checked and what is not

- **Formal proof: complete.** There is no `sorry`, and only the standard axioms `propext`,
  `Classical.choice` and `Quot.sound` are used. Besides the Lean kernel, the checkers `nanoda`,
  `con-leche` and `con-ron` accept it (see [`lean/README.md`](lean/README.md)).
- **Definitions: compared with published values.** Lean's own evaluation of `storie` for the Harding
  trees with at most 8 leaves agrees with Table 3 of Dickey and Rosenberg. A separate Python
  computation agrees with all 44 values of that table for `n` from 2 to 12.
- **Not peer reviewed.** No independent human mathematician has checked the paper yet. To trust the
  result, read the definitions at the top of `Prova_completa.lean`, check that they say what the
  conjecture says, and compile the file.
- **Part (i) of the conjecture is not in the Lean files.** The paper deduces it in Corollary 10.3, from
  the theorem above and the classical uniqueness theorem for histories without simultaneous events.

## Use of AI

The proofs were found by AI systems, not by a human. The cut inequality and the reduction come from an
automated multi-agent system built by the author: language-model agents (OpenAI gpt-6-luna and
gpt-6.3-astra) propose lemmas and proofs, and a lemma is accepted only after Lean has checked it. The
recurrence for histories was formalized by Claude Opus 5.5 (Anthropic).

The statements given to the agents were written by Claude (Anthropic) and contained suggestions. They
proposed the reduction to the cut inequality from the first run on. From the second run on they also
split the conjecture into these parts and stated, without proof, the product formula for strict order
polynomials on which the main idea of the proof rests; the agents later proved in Lean the identity
behind it. The statement used in the final run is at the beginning of `lean/Prova_nucleo.lean`.

The paper was also drafted and checked with AI tools. The details are in the paper, under
"Declaration on the use of generative AI". The author takes full responsibility for the content.

The multi-agent system itself is not part of this repository.

## Check it yourself

Install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get   # downloads Mathlib and its compiled files (several GB)
lake build           # compiles the proof and checks its statement and axioms
```

The build must end without errors. `Check.lean` compiles only if `dr14_ii` has exactly the statement
above and depends on no other axioms. The same steps run on GitHub at every change (badge above).

The numerical checks need only Python 3: see [`numerical_checks/README.md`](numerical_checks/README.md).

## Contents

| Folder | Content |
|---|---|
| [`lean/`](lean) | the complete proof, its separate parts, the project files and the SHA-256 hashes |
| [`numerical_checks/`](numerical_checks) | exact integer checks in Python |
| [`paper/`](paper) | the paper, PDF and LaTeX source |

## Related work

- The Lean formalization of the paper of Dickey and Rosenberg in Google DeepMind's
  [formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025) (directory
  `arxiv/2511.16799`) states the conjecture as an open hypothesis and proves that part (ii) implies
  part (i).
- Z. He, *Unique maximizers for tie-permitting histories of full trees*, Zenodo, 4 December 2026,
  [doi:10.5281/zenodo.24803067](https://doi.org/10.5281/zenodo.24803067), announces a proof of part (i)
  and leaves part (ii) undecided. The record has since been removed from Zenodo; only its summary was
  read here. The proof in this repository was obtained without knowledge of it.

## Citation and license

To cite this work, use the "Cite this repository" button or [`CITATION.cff`](CITATION.cff).

Code (`lean/`, `numerical_checks/`): [Apache License 2.0](LICENSE). Paper (`paper/`):
[CC BY 4.0](paper/LICENSE).
