# EngFacts examples: certificate checking from any language

Every example follows the same pattern:

1. an **untrusted** solver computes a result (here: exact rational
   Gauss–Jordan elimination for a statically determinate Warren truss);
2. it writes a JSON **certificate** ([format](../docs/certificate-format.md),
   [schema](../schemas/truss-certificate.schema.json));
3. it calls `scripts/engfacts-check`, which verifies the certificate in Lean
   (exit status `0` verified, `1` rejected, `2` usage error; `--json` for
   machine-readable output);
4. it tampers with one force density and confirms the checker rejects it.

All four programs emit byte-identical certificates for the same truss.

| Directory | Language | Arithmetic | Run |
|---|---|---|---|
| `python/` | Python ≥ 3.9, stdlib only | `fractions.Fraction` | `python3 warren_truss.py 4` |
| `python/EngFacts_truss_certificates.ipynb` | Jupyter | numpy floats → rationals | open in Jupyter |
| `cpp/` | C++17 (GCC/Clang) | `int64` rationals, `__int128` overflow detection | `make run` |
| `java/` | Java ≥ 11 | `BigInteger` rationals | `java WarrenTruss.java 4` |
| `rust/` | Rust 2021, no crates | checked `i128` rationals | `cargo run --release -- 4` |
| `certificates/` | JSON | — | `../scripts/engfacts-check certificates/*.json` |

Run everything and check the expected outcomes:

```bash
examples/run_all.sh                 # SKIP="java rust" to skip languages
```

The examples locate the repository via `ENGFACTS_HOME` (default: `../..`
relative to the example directory).

## The certificate corpus

`certificates/valid_*.json` must verify (a triangle, a 4-panel Warren truss,
and a 3D tripod); each `certificates/invalid_*.json` exercises exactly one
rejection path (equilibrium, inadmissible reaction, self-loop, index out of
range, zero-length element, zero denominator, no supports, empty support,
wrong shape). They double as regression tests and as test vectors for anyone
writing a certificate producer.

## Writing your own producer

You need only:

* exact rationals (or integers) for every number (convert floats explicitly
  and let the checker arbitrate, as in the notebook);
* the JSON layout above;
* a subprocess call to `scripts/engfacts-check --json`.

Remember: verification means the **stated model** is consistent. It does not
mean the structure is safe. See [DISCLAIMER.md](../DISCLAIMER.md).

## Notebook

The notebook needs `numpy`, `matplotlib` and Jupyter. With conda:

```bash
conda create -n engfacts -c conda-forge python=3.12 numpy matplotlib nbconvert ipykernel
conda activate engfacts
jupyter lab examples/python/EngFacts_truss_certificates.ipynb
```

`make_notebook.py` regenerates the notebook from source.
