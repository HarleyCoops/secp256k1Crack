# SqDH Recovery Explorer

An interactive JSON Crack–style explorer for `cheon_colab/full-key-certificate.json`.

## Run

```sh
npm install
npm run dev
```

Create a production build with `npm run build` and run static checks with `npm run lint`.

## Features

- Expandable certificate graph with pan, zoom, and fit controls
- Search across keys, values, and JSON paths, including ancestor expansion
- Node inspector and per-stage query/runtime analysis
- Raw JSON view, JSON import, clipboard copy, and download
- Exact big-integer parsing and serialization: cryptographic integers remain unquoted JSON numbers without IEEE-754 rounding

The bundled certificate records a measured correctness-first recovery through the repository's sealed SqDH oracle. It is not a claim of arbitrary real-world key recovery and does not reproduce the paper's optimized 5,951-query addition chain.
