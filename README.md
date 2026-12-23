# When a longer queue serves fewer applicants

Karan Javaji · 23 December 2026 · Preprint v1.0.0

[Read the paper](access-queue.pdf) · [LaTeX source](access-queue.tex) · [Zenodo archive](https://doi.org/10.5281/zenodo.25551978) · [Prior work](prior-work.md) · [Replay transcript](verification.txt) · [Citation](CITATION.cff)

A public provider can serve one approved applicant if no private supplier bids. An unused slot passes to the next applicant. Two suppliers compete for each sale and lose downstream profit whenever an applicant enters their markets. Can they gain by refusing a project they cannot exclude, so that the public slot is spent and later rivals are shut out?

In the model they can. For every k ≥ 2 there are primitives at which adding one applicant reduces expected service from nearly k to exactly one in every subgame-perfect equilibrium with independent mixing (Theorem 3). Keeping the unused slot with a probability resolved after bids can restore nearly complete service, and announcing the draw before bids removes the gain (Theorem 4). Theorem 5 solves the public information problem at a fixed prior.

The result is narrow. It needs a last applicant whom everyone knows to be last, exactly one public slot, a positive bid cost and, for k ≥ 3, a discount factor below about 0.62. When the list ends at random a stationary equilibrium has no cliff. No program with this allocation rule is identified. Controlled AI access motivates the model. The paper has no evidence about any provider.

This preprint has not been peer reviewed. No outside data are required.

## What merits review

1. The reduction from public histories to continuation values in Proposition 2, which is a written argument.
2. Whether an equivalent result exists in the literature on bargaining with externalities, sequential procurement or public backstops. See [prior work](prior-work.md).
3. Whether the continuation loss stays unique when suppliers can correlate in private.

A specific counterexample or a closely matching reference is welcome through Issues.

## Reproduce

From the extracted archive, use Python 3.10 or newer for the exact table and Lean 4.8.0 with the specified mathlib revision for the formal results. A first installation of mathlib needs network access. The toolchain file selects Lean when using elan. The pinned mathlib commit is the v4.8.0 release.

```sh
shasum -a 256 -c SHA256SUMS
python3 checks.py
lake update
lake exe cache get Mathlib/MeasureTheory/Integral/Bochner.lean Mathlib/MeasureTheory/Measure/Stieltjes.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/FieldSimp.lean Mathlib/Tactic/Ring.lean
lake env bash replay.sh > replay.txt
diff -u verification.txt replay.txt
```

Linux users can substitute `sha256sum -c SHA256SUMS`. With an already installed copy of the pinned mathlib and its dependencies on LEAN_PATH, use `bash replay.sh` directly. The script uses a fresh directory for all local compiled proof files and fails on warnings, errors or sorryAx. It prints dependencies of the named results on Lean's standard axioms. The release transcript used a standalone Lean installation with that mathlib revision and its compiled dependency cache.

Build the paper separately with Tectonic 0.17.0. Rebuilding in a separate directory preserves the checksums of the deposited copy. No BibTeX run or external image assets are needed.

```sh
mkdir -p rebuilt
SOURCE_DATE_EPOCH=1797984000 tectonic --outdir rebuilt access-queue.tex
```

## Proof coverage

| File | What the kernel checks |
|---|---|
| [Equilibrium.lean](Equilibrium.lean) | Arbitrary finite measures with residual refusal mass, undercutting in the presence of atoms, support and tail arguments, participation rates and payoffs of every independent pair of best replies. At zero common continuation cost only the larger abstention rate is pinned down. |
| [Existence.lean](Existence.lean) | Constructs the symmetric bid law using a Stieltjes measure and checks every feasible pure deviation. |
| [Queue.lean](Queue.lean) | State reset, recurrence periodicity, two-versus-three threshold, stationary-point identity, Cournot algebra and discount-factor recovery. |
| [Dynamic.lean](Dynamic.lean) | No-slot refusal, payoff and service recursion from independent best replies with continuation values, existence for every finite horizon and the threshold drop. |
| [Cliff.lean](Cliff.lean) | For every integer k at least two and every positive tolerance, at a single positive preparation cost the shorter list serves more than k minus that tolerance and the longer serves one, for all recursive outcomes. |
| [Design.lean](Design.lean) | Service from given positive retention under best responses, full disclosure in the shutdown region, strict improvement from an interior late draw below the threshold and the maximizing retention conditional on an interior cubic root in that region. |
| [checks.py](checks.py) | Exact-rational evaluation of the paper's recursion, optimizer brackets, a fixed-prior signal example, identification and recurrence checks, and the random-horizon benchmark. This is numerical replication. It does not solve for equilibrium. |

The availability of an equilibrium is proved separately from the universal bound. In Lean, best response means no superior pure deviation and almost-sure attainment of the common value on played actions. The Lean recursion is a statement about continuation values. The reduction from the extensive-form game with public histories to that recursion is explained in the paper and is not formalized. Also written only are openness of the parameter sets, the least-period claim, the bound on service at a fixed cost ratio, the discount-factor bound, the full recovery limit, the concave-envelope theorem and the random-horizon benchmark. The paper states the limits of identification and welfare analysis.

## Attribution and licenses

The author used AI to formulate the model, search the literature, develop the arguments, draft the paper, and write and test the code. The paper and LaTeX text are © 2026 Karan Javaji under [CC BY 4.0](LICENSE-PAPER). The original code is distributed under the [MIT license](LICENSE). The linked third-party works retain their respective terms.

_Last updated: 2026-12-23_
