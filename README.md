# Every gap brings a new pole

Paper, formal proofs and programs for

> Seth Marshall, *Every gap brings a new pole: why polyominoes counted by row gaps have no D-finite generating function* (2026).

Read the paper: [`paper/row-gaps.pdf`](paper/row-gaps.pdf), or on Zenodo: [doi.org/10.5281/zenodo.25785613](https://doi.org/10.5281/zenodo.25785613)

This is a preprint. It has not been peer reviewed.

A row of a polyomino with *b* separate bars has *b* − 1 gaps. The paper shows:

- For each number of gaps *k*, the generating function is rational, and the counts grow like c·nᵏ·3.2056ⁿ.
- Each *k* brings new poles, of order exactly 3, at the primitive (*k* + 1)-st roots of unity.
- So no D-finite formula, and no rational or algebraic one, can cover every *k* at once. This is proved impossible, not just unknown.
- A polyomino with *n* cells and *k* gaps exists exactly when *n* ≥ *k* + 1 + ⌈2√(2*k*)⌉.

The plain count of all polyominoes, without tracking gaps, is a different question and is still open.

## What is here

| Folder | Contents |
|---|---|
| `paper/` | The PDF and its LaTeX source (`row-gaps.tex` is the main file) |
| `lean/` | The Lean 4 proofs |
| `code/` | Programs that compute the exact formulas and compare them with a full listing of small polyominoes |
| `notes/` | Working notes, with longer versions of some proofs. The paper is the version to cite. |

## Checking the Lean proofs

Install [Lean](https://lean-lang.org/install/) (`elan`), then:

```
cd lean
lake exe cache get
lake build
lake env lean Check.lean
```

`Check.lean` prints the main statements and the axioms each one uses. These should only be `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.

- The build needs several GB of memory. If it runs out, set `LEAN_NUM_THREADS=2`.
- `SlowCheck.lean` is an optional extra check of all shapes with 6 cells. It needs about 5 GB.
- On Windows, an environment variable named `link` breaks Lean's linker. Unset it first.

| Result in the paper | Lean theorem | File in `lean/Gaps/` |
|---|---|---|
| Each L_k is rational | `theorem2_rational` | `Polyomino.lean` |
| Its poles at roots of unity have order at most k + 1 (as roots) | `Lk_orders` | `NotDFinite.lean` |
| New pole of order exactly 3 | `Lk_pole` | `Nonzero.lean` |
| Exact strength of that pole | `Lk_strength` | `Pole.lean` |
| Not D-finite in y | `not_dfinite` | `NotDFinite.lean` |
| Which sizes can have *k* gaps | `exists_iff`, `smallest_size` | `Smallest.lean` |

**Not checked in Lean:** the growth rate c·nᵏ·3.2056ⁿ, the counting argument behind the one-gap formula, and the exact formulas for two and three gaps. Section 10 of the paper has the full list.

## Running the programs

Run them from inside `code/`, with Python 3.

```
pip install python-flint mpmath sympy
python exact_gf.py 1
python exact_gf.py 2
python exact_gf.py 3
```

This computes the exact formula for 1, 2 or 3 gaps and compares it with the counts in `out20.txt`. `poly.c` is the program that made those counts (`gcc -O3 -DN=20 poly.c`).

## How to cite

> Seth Marshall, *Every gap brings a new pole: why polyominoes counted by row gaps have no D-finite generating function*, preprint, 2026. https://doi.org/10.5281/zenodo.25785613

```bibtex
@misc{Marshall2026,
  author = {Marshall, Seth},
  title  = {Every gap brings a new pole: why polyominoes counted by row gaps have no {D}-finite generating function},
  year   = {2026},
  note   = {Preprint},
  doi    = {10.5281/zenodo.25785613},
  url    = {https://doi.org/10.5281/zenodo.25785613}
}
```

## Use of AI

The framework, the guiding ideas and the direction of the research are the author's. Claude, a large language model made by Anthropic, worked out the theorems and proofs, wrote the Lean proofs and programs, and drafted the paper. The paper has a section with the details.

## Licence

- The Lean proofs and the programs: Apache License 2.0, see [`LICENSE`](LICENSE).
- The paper (everything in `paper/`) and the notes in `notes/`: [Creative Commons Attribution 4.0](https://creativecommons.org/licenses/by/4.0/) (CC BY 4.0).
