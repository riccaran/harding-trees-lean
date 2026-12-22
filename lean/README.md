# Lean files: Conjecture 14(ii) of Dickey and Rosenberg

Lean 4.36.0 (`lean-toolchain`) and Mathlib `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
`lake-manifest.json` pins the exact revisions of Mathlib and of its dependencies.

## Files

| File | Content |
|---|---|
| `Prova_completa.lean` | the complete, self-contained proof (3899 lines); final theorem `dr14_ii` |
| `Check.lean` | compiles only if `dr14_ii` has the expected statement and uses only the three standard axioms |
| `Prova_nucleo.lean` | the cut inequality `dr14_tagli`: the original statement with the lemmas and the proof accepted in the automated run (3675 lines) |
| `Prova_riduzione.lean` | the reduction `dr14_riduzione`, accepted in an earlier automated run (266 lines) |
| `Prova_ricorrenza.lean` | the recurrence for histories on its own (417 lines), theorem `Ricorrenza.storie_nodo_succ_cop` |
| `Valori_tabella3.lean` | the definitions and two `#eval` commands that compute `(harding n).storie z` for `n ≤ 8`, for comparison with Table 3 of Dickey and Rosenberg |
| `SHA256SUMS` | SHA-256 hashes of the Lean files: `sha256sum --check SHA256SUMS` |

Only `Prova_completa.lean` is needed to check the theorem. The other `Prova_*` files document where its
main parts come from. Comments such as "Board lemma ... (agente-09)" name the lemma and the
language-model agent that proposed it in the automated run.

## How to check

1. Install Lean with elan: https://github.com/leanprover/elan
2. In this folder, download Mathlib and its compiled files (several GB): `lake exe cache get`
3. Compile the proof and check its statement and axioms: `lake build`
4. Optional: replay the compiled proof through the Lean kernel: `lake env leanchecker Prova_completa`
5. Optional: compile the separate parts and the table of values: `lake build Parts`

Expected result: no errors. `Prova_completa.lean` gives 12 warnings (six uses of the deprecated name
`if_neg`, four tactics that are never executed or find no goals left, one unused `simp` argument, one
`Try this` suggestion), and `lake build` adds a notice that the file does not use Lean's module system.
They do not affect the proof.

## Other checkers

On 22 December 2026 the proof was also accepted by three other proof checkers distributed with Lean
4.36.0: `nanoda`, `con-leche` and `con-ron` (a port of `con-leche`). After `lake build`:

```sh
lake env leanexport Prova_completa -- dr14_ii > dr14_ii.ndjson
lake env con-leche dr14_ii.ndjson
lake env con-ron dr14_ii.ndjson
```

`nanoda_bin` takes a configuration file instead: see https://github.com/ammkrn/nanoda_lib

## Glossary (identifiers are in Italian)

`Forma` shape · `foglia` leaf · `nodo` node · `foglie` number of leaves · `interni` internal nodes ·
`storie` histories · `taglio` cut · `harding` Harding tree · `fusione` fusion (combines the history
counts of the two children of a node) · `coperture` coverings (pairs of sets of events whose union
is the set of all events) · `ricorrenza` recurrence · `riduzione` reduction · `tagli` cuts ·
`nucleo` core · `completa` complete · `prova` proof · `valori` values · `tabella` table ·
`agente` agent.
