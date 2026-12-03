# crypto

LaTeX source recovered from `paper1.pdf`:

> **From 2^54.37 Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer–Wolf: Concrete
> Auxiliary-Input Cryptanalysis, Spectral Structure, and Cycle-Free GLV-Rho on secp256k1**
> — Cassandra A. Heart (Quilibrium, Inc.)

## Files

| File | Contents |
|---|---|
| `main.tex` | Front matter, Sections 1–7, Tables 1–5, bibliography |
| `appendix.tex` | Appendix A (proofs), B (curve parameters), C (Algorithms 1–3) |
| `figures/*.pdf` | Figures 1–4, cropped as vector PDF from the original |
| `original/paper1.pdf` | The source PDF, for comparison |
| `cheon_colab/` | Heterogeneous CUDA GPU + OpenMP CPU Colab Ultra replication of the live 147.92-bit Cheon crack (`cheon_148bit_colab_ultra.ipynb`) |

## Build

```
latexmk -pdf main.tex
```

Works on Overleaf with the default TeX Live (pdfLaTeX). Output is 19 pages, A4.

## Notes on the recovery

- The original was most likely set with the IACR Transactions class (`iacrtrans`, preprint
  mode). That class is not in TeX Live, so `main.tex` uses `article` with a look-alike
  layout (Latin Modern, sans-serif headings, the same running heads).
- Figures 1–4 were pgfplots in the original. The plot code is not stored in the PDF, so the
  figures are exact vector crops of the original pages, not editable plot source.
- Text, equations, tables, theorems, proofs, algorithms and references were retyped from the
  PDF text layer and checked against page renders.
