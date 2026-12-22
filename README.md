# Harding trees maximize tie-permitting labeled histories

[![Verify](https://github.com/riccaran/harding-trees-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/riccaran/harding-trees-lean/actions/workflows/verify.yml)

A complete Lean 4 proof of Conjecture 14(ii) of E. H. Dickey and N. A. Rosenberg
([Discrete Applied Mathematics 391 (2026) 192–203](https://doi.org/10.1016/j.dam.2026.04.032),
[arXiv:2511.16799](https://arxiv.org/abs/2511.16799)), with a [paper](paper/harding-trees.pdf) that
explains the argument.

In short: among all binary tree shapes with the same number of leaves, one explicit shape, the *Harding
tree*, has the largest number of possible orders of its branching events, for every fixed number of
distinct event times. The proof was found by AI systems and is checked by Lean. No independent human
mathematician has reviewed it yet.

**Contents:** [The result](#the-result) · [A small example](#a-small-example) ·
[How the proof works](#how-the-proof-works) · [How the proof was found](#how-the-proof-was-found-use-of-ai) ·
[What is checked and what is not](#what-is-checked-and-what-is-not) ·
[Check it yourself](#check-it-yourself) · [Files](#files) · [Related work](#related-work) ·
[Citation and license](#citation-and-license)

## The result

**Shapes.** A shape is either a single leaf $`\text{•}`$ or a pair $`(A,B)`$ of shapes joined below a
common root. We write $`\lvert T\rvert`$ for the number of leaves of $`T`$.

**Histories.** A *tie-permitting labeled history* of $`T`$ with $`z`$ events gives each internal node
one of the event times $`0,1,\dots,z-1`$, so that every time is used and times strictly increase from
the root towards the leaves. Two nodes may share a time if neither is an ancestor of the other. Let
$`V(T)`$ be the set of internal nodes of $`T`$. The number of these histories is

```math
s_T(z)=\bigl\lvert\{\,f:V(T)\to\{0,\dots,z-1\}\ :\ f \text{ surjective and increasing}\,\}\bigr\rvert ,
```

where *increasing* means that $`f(p) \lt f(q)`$ whenever $`p`$ is a proper ancestor of $`q`$.

In biology, these are the possible orders of the divergence events of an evolutionary tree when
simultaneous events are allowed.

**The Harding tree.** The Harding tree $`h_n`$ with $`n`$ leaves is built by cutting $`n`$ again and
again at a power of two:

```math
h_1=\text{•},\qquad h_n=\bigl(h_{\tau(n)},\,h_{n-\tau(n)}\bigr)\quad(n\ge 2),
```

where the cut is

```math
\tau(n)=
\begin{cases}
1, & n \lt 4,\\
2^{\lfloor \log_2((n-1)/3)\rfloor+1}, & n\ge 4.
\end{cases}
```

For $`n\ge 2`$, the cut $`\tau(n)`$ is the only power of two in the interval $`[n/3,\,2n/3)`$.

**Theorem.** For every $`n\ge 1`$, every shape $`T`$ with $`n`$ leaves and every $`z\ge 0`$,

```math
s_T(z)\le s_{h_n}(z).
```

In Lean ([`lean/Prova_completa.lean`](lean/Prova_completa.lean)):

```lean
theorem dr14_ii :
    ∀ (n : ℕ) (T : Forma), T.foglie = n →
      ∀ z : ℕ, T.storie z ≤ (harding n).storie z
```

`Forma` is a shape, `foglie` its number of leaves, `storie z` its number of histories with `z` events.
Identifiers are in Italian; [`lean/README.md`](lean/README.md) has a glossary.

## A small example

With $`n=4`$ leaves there are two shapes, up to exchanging children: the caterpillar
$`C=(((\text{•},\text{•}),\text{•}),\text{•})`$ and the balanced tree
$`h_4=((\text{•},\text{•}),(\text{•},\text{•}))`$. Both have three internal nodes.

- In $`C`$ the three nodes lie on one path, so they need three different times: one history, with
  $`z=3`$.
- In $`h_4`$ the two lower nodes may share a time (one history with $`z=2`$) or be ordered in two ways
  (two histories with $`z=3`$).

| Shape | $`z=2`$ | $`z=3`$ |
|---|---|---|
| Caterpillar $`C`$ | 0 | 1 |
| Harding tree $`h_4`$ | 1 | 2 |

The Harding tree wins, or ties, in every column. The theorem says that this happens for every $`n`$.

## How the proof works

The proof has six steps. The paper gives all the details.

**1. A recurrence for histories.** The root always takes the first event. The other $`z`$ events are
covered by the events used in $`A`$ and those used in $`B`$, which may overlap. Counting the possible
overlaps gives

```math
s_{(A,B)}(z+1)=\sum_{\substack{0\le a,b\le z\\ a+b\ge z}}
\binom{z}{a}\binom{a}{a+b-z}\,s_A(a)\,s_B(b).
```

**2. From histories to polynomials.** Let $`O_T(x)`$ count the maps from the internal nodes to
$`\{0,\dots,x-1\}`$ that strictly increase towards the leaves, without asking that every value is used.
This is the *strict order polynomial* of $`T`$. The numbers of histories are its coefficients in the
binomial basis, and the recurrence of step 1 becomes a simple product:

```math
O_T(x)=\sum_{z\ge 0}\binom{x}{z}\,s_T(z),
\qquad
O_\text{•}(x)=1,
\qquad
O_{(A,B)}(x)=\sum_{i=0}^{x-1}O_A(i)\,O_B(i).
```

So the theorem says that $`O_{h_n}-O_T`$ has no negative coefficient in the basis $`\binom{x}{z}`$. In
the example above,

```math
O_C(x)=\binom{x}{3},
\qquad
O_{h_4}(x)=\sum_{i=0}^{x-1}i^2=\binom{x}{2}+2\binom{x}{3}.
```

**3. A stronger form of positivity.** Inequalities between coefficients are hard to carry through an
induction. The proof uses functions of two variables and the differences

```math
DF(m,d)=F(m+1,d)-F(m,d),
\qquad
EF(m,d)=F(m,d+1)-F(m,d).
```

The class $`Q`$ contains the functions whose repeated differences are all non-negative:

```math
F\in Q
\iff
D^pE^qF(m,d)\ge 0\quad\text{for all } p,q,m,d\ge 0.
```

For polynomials this means that all coefficients in the basis $`\binom{m}{p}\binom{d}{q}`$ are
non-negative. The class $`Q`$ is closed under sums, products and the summations that build $`O_T`$.

**4. The Harding lemma.** Write $`O_n`$ for $`O_{h_n}`$. For $`1\le i\le j`$,

```math
\Bigl[(m,d)\mapsto O_i(m)\,O_j(m+d)-O_j(m)\,O_i(m+d)\Bigr]\in Q .
```

In words: of two Harding trees, it is better to put the smaller one where fewer event times are
available. For example, for $`i=1`$ and $`j=2`$ we have $`O_1(x)=1`$ and $`O_2(x)=x`$, and the
difference is $`(m+d)-m=d`$.

**5. Exchanges.** A pair of subtrees $`(A,B)`$ may be replaced by $`(X,Y)`$ when both $`\Delta_1`$ and
$`\Delta_1+\Delta_2`$ belong to $`Q`$, where

```math
\begin{aligned}
\Delta_1(m,d)&=O_{X}(m)\,O_{Y}(m+d)-O_A(m)\,O_B(m+d),\\
\Delta_2(m,d)&=O_{Y}(m)\,O_{X}(m+d)-O_B(m)\,O_A(m+d).
\end{aligned}
```

Such an exchange never decreases the number of histories,

```math
s_{(A,B)}(z)\le s_{(X,Y)}(z)\quad\text{for all } z,
```

and it remains valid when Harding trees $`h_i`$ and $`h_j`$ with $`i\le j`$ are attached to the first
and to the second subtree. By the Harding lemma, swapping $`(h_j,h_i)`$ into $`(h_i,h_j)`$ is such an
exchange: this is where the induction starts.

**6. From any tree to the Harding tree.** An induction on blocks between consecutive powers of two uses
these exchanges to turn every cut into the Harding cut. The result is the *cut inequality*, the core of
the proof:

```math
s_{(h_i,\,h_{n-i})}(z)\le s_{h_n}(z)
\qquad\text{for all } 1\le i \lt n \text{ and all } z.
```

The theorem follows by induction on the shape. If $`T=(A,B)`$ with $`\lvert A\rvert=i`$ and
$`\lvert B\rvert=n-i`$, then

```math
s_{(A,B)}(z)\;\le\; s_{(h_i,\,h_{n-i})}(z)\;\le\; s_{h_n}(z).
```

The first inequality holds because the recurrence of step 1 has only non-negative coefficients; the
second is the cut inequality.

| Step | Paper | Main Lean theorem in `Prova_completa.lean` |
|---|---|---|
| 1. Recurrence | Section 2 | `storie_nodo_succ` |
| 2. Order polynomials | Section 3 | `prec_a483edb8`, `prec_488a2274` |
| 3. The class $`Q`$ | Section 4 | `p3_lemma_4a036f2a…` |
| 4. Harding lemma | Section 5 | `p3_lemma_fb8810f8…` |
| 5. Exchanges | Sections 6 and 7 | `p3_lemma_b5cb1bfb…`, `p3_lemma_367e42d5…` |
| 6. Cut inequality | Sections 8 and 9 | `p3_lemma_95f85b01…`, `dr14_tagli_v` |
| 6. Induction on the shape | Section 10 | `dr14_riduzione_stanze`, `dr14_ii` |

The names ending in `…` are shortened: search for the part shown here.

## How the proof was found (use of AI)

The proofs were found by AI systems, not by a human.

1. **The statement.** The conjecture was written in Lean, with its definitions and without a proof.
2. **The search.** An automated multi-agent system built by the author worked on it in several runs.
   Language-model agents (OpenAI gpt-6-luna, and gpt-6.3-astra in the last 13 minutes of the final run)
   propose lemmas and proofs, and a lemma is accepted only after Lean has checked it. The system found
   the reduction of step 6 on 20 December 2026 and the cut inequality on 21 December 2026.
3. **The size of the result.** The accepted proof of the cut inequality rests on 44 lemmas: 31 written by
   gpt-6-luna agents and 13 by gpt-6.3-astra agents.
4. **The recurrence.** Claude Opus 5.5 (Anthropic) wrote the Lean proof of step 1 on 21 December 2026.
   With it, the theorem has no hypotheses left.
5. **The paper.** It was derived from the Lean proof, and drafted and checked with AI tools. So was this
   README.

**The agents did not start from nothing.** The statements given to the agents were written by Claude and
contained suggestions. From the first run on, those statements suggested the reduction to the cut
inequality. From the second run on, they also split the conjecture into parts and stated, without proof,
the product formula for $`O_{(A,B)}`$ of step 2, on which the main idea of the proof rests; the agents
later proved in Lean the identity behind it. The statement used in the final run is at the beginning of
[`lean/Prova_nucleo.lean`](lean/Prova_nucleo.lean).

The details are in the paper, under "Declaration on the use of generative AI". The author takes full
responsibility for the content. The multi-agent system itself is not part of this repository.

## What is checked and what is not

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

## Check it yourself

Install Lean with [elan](https://github.com/leanprover/elan), then:

```sh
cd lean
lake exe cache get   # downloads compiled Mathlib (several GB)
lake build           # checks proof, statement and axioms
```

The build must end without errors. `Check.lean` compiles only if `dr14_ii` has exactly the statement
above and depends on no other axioms. The same steps run on GitHub at every change (badge above).

The numerical checks need only Python 3: see [`numerical_checks/README.md`](numerical_checks/README.md).

## Files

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
