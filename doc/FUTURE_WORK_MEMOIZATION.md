# Future work: reusing repeated polyhedral computations

Status as of 2026-11-29. This note records what was measured and what was considered; none of the three options below except the first is implemented, and none is planned for the current release. Speed is not a claim of PolCert; the note exists so that the design space is not lost.

## What is in the tree

An oracle-only cache of `PedraQOracles.add` (the untrusted VPL step). A hit returns the answer the oracle gave earlier to the same question (same polyhedron object, same certificates, equal constraint lists compared structurally); every verified check of the frontend (`ConsSet.Cs.isContrad`, `ExactCs.checkCs`, `check_no_new_vars`, ...) still runs on each call, so a wrong cache entry would be caught and the proof confidence is unchanged. Switch: `POLCERT_ORACLE_CACHE` (unset: at most 100000 entries, all dropped when full; an integer n: at most n entries; 0 or `off`: no cache). On the 8 slowest kernels the oracle layer went from 1363 s to 175 s (90.5% hits over 56.8M calls; lookups 36 s, real oracle on misses 139 s).

## What remains after it

The remaining time is in the verified code, not in VPL:
- profile of generation: `split_polys`/`separate_polys` about 57% (inclusive), `Projection.project` about 23%, `polyloop_simplify` about 15%, dominated by rebuilding polyhedra in `fromCs_unchecked`; GC about 25%;
- exact-duplicate `canonize` inputs: validators 56-87% of the calls, generation about 25%;
- the cost per cached call is small (about 8 microseconds at 97-99% hits), so what grows is the number of calls: a profiled unroll-and-jam candidate (cholesky) asked each distinct `add` question about 34 times (1,515,474 calls, 97% cache hits), and about 74 times on another candidate (3,401,996 calls).

## Options

1. **Algorithmic reuse inside the validator** (hoisting the first `poly_inter` out of the `ge` loop, pruning pairs whose schedule rows coincide, skipping statement pairs without a same-array write/read pair). Verified source change with new proofs (roughly 1-2 days each, reproving `validate_two_accesses_helper_correct` for the first one); in prototypes validators got 2.3x-9x faster. No table, no keys, no state.
2. **Memoizing pure functions above the checks** (`canonize`, `isBottom`, `PPI.project`, `separate_polys`, a suffix cache in `fromCs_unchecked`). Prototype: 90 kernels, CPU 1443 s to 200 s (7.2x), 90/90 outputs byte-identical, peak memory 0.8-2.9 GB unbounded (about 0.6 GB with a limit). Soundness rests on determinism and a complete key, an argument outside Coq: the cache code becomes trusted, and a wrong hit is not caught by a later check. Only acceptable as an opt-in switch that is documented as outside the proofs.
3. **A memoization monad in Coq.** The development is parametric in `FullImpureMonad` (`VPL/coq/Impure.v`, which already contains a state-monad instance), and the specifications have the form `WHEN r <- f p THEN P p r`, which depends on the input only. A memoizing monad instance with a table whose invariant says that every entry satisfies the specification would let the validators and generators run unchanged and keep the cache inside the proofs. Expected obstacles: inserting an entry needs the proof that the value was produced by `f p`, which the abstract `bind` does not carry (a bind with provenance would have to be added to the Impure interface); the polyhedra at the `add` level are abstract objects without structural keys, so only functions on concrete constraint lists (such as `canonize`) can be keyed in Coq; the top-level instance changes the extracted code of the whole pipeline; extracted persistent maps are slower than a hash table. Estimated at weeks, research-level, not attempted. (This reading is from the interface and instances of `Impure.v`, not from its proofs.)

## Why it is not done

PolCert's results do not depend on speed, and the oracle cache already removes most of the cost. A change of the verified source (the first and third option) needs new proofs and must be made once, in the reference tree, and carried to every project that reuses PolCert's validators and generator.
