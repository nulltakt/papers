# Recovering Task Information in JEPA

**Nulltakt** · 18 December 2026

[Paper](view-threshold.pdf) · [Source](view-threshold.tex) · [Run the comparisons](#run-the-comparisons) · [Measured scores](results_panorama.json) · [Lean proof scope](#reading-the-lean-proof)

Which part of the agreement between two views matters for the task? We study a change to the learning objective and a change to the metric on a frozen encoder. The paper then establishes what an observer can certify when the task information is missing.

| Comparison | Reference | With the intervention | What changes |
|---|---:|---:|---|
| Next-class Bayes accuracy on [Chen's finite process](https://arxiv.org/html/2612.26987v1) | 1% | **99%** | Target the class persistence with a balanced 100-level scalar code |
| Median angular error on [360°-JEPA-C DINOv3-L](https://arxiv.org/html/2612.22573v2) | 14.81° | **8.72°** | Whiten feature differences between matched rays |
| Median angular error on DINOv2-S | 45.81° | **35.48°** | Apply the same rule on the same outdoor split |

**Theorem 1.** The 1% baseline applies to Chen’s original objectives. For a specified range of target persistence rates, every minimizer of our objective recovers the class up to permutation. The solver uses the exact transition operator and both rates. [Chen’s cue method](https://arxiv.org/html/2612.26987v1#S6) also reaches 99% in our extension to 100 classes given a sufficiently informative background cue.

**Table 1.** Both frozen encoders improve on all 16 held-out scenes. This comparison uses neither a learned head nor SIGReg. We also compare two SIGReg estimators with paired 64-dimensional heads. The corrected estimator beats the fixed grid on DINOv2-S and trails it on 360°-JEPA-C in each paired run. The sample comes from PanoEnhance-10K and differs from the indoor 360RepBench evaluation set. The results cover ray matching only.

## Run the comparisons

Run these commands from `view-threshold/`. The first two checks use only Python's standard library. The remaining three use NumPy. All five run without network access, images or weights.

```sh
python3 check_panorama.py
python3 example.py
python3 run_chen.py
python3 check_chen_relevance.py
python3 estimate.py
```

[run_chen.py](run_chen.py) checks the 1% and 99% accuracies, the sharpness witness and all 70 balanced binary tables on a smaller eight-state instance. [check_panorama.py](check_panorama.py) recomputes all nine rows of Table 1 from [the saved measurements](results_panorama.json) and checks the per-scene claim. Use Python without `-O` so the assertions run.

### Full panorama experiment

The following versions were tested on CPU with Python 3.13. The no-argument runner checks whitening and a synthetic 90° rotation. [sigreg.py](sigreg.py) checks the corrected penalty and gradient against explicit pairs.

```sh
python3 -m pip install numpy==2.2.6 torch==2.10.0 transformers==5.27.1 scipy==1.18.0 Pillow==13.0.0
python3 run_panorama.py
python3 sigreg.py
```

For the full run, download the two manifests, the first archive of each split, the [360°-JEPA-C checkpoint](https://huggingface.co/Sofilyzia/360-JEPA) and [DINOv2-S](https://huggingface.co/facebook/dinov2-small). The Hugging Face CLI ships with `huggingface_hub`. These downloads total several GB.

```sh
hf download Sofilyzia/PanoEnhance-10K --repo-type dataset --revision b7167a7f7f3dcf96806007348a26e021c60bf335 --local-dir data train.jsonl test.jsonl archives/train-000.zip archives/test-000.zip
for archive in data/archives/{train,test}-000.zip; do unzip -qn "$archive" 'clean/*' -d data; done
hf download Sofilyzia/360-JEPA --revision 755a68d38dca0afc7a520aa72f251acdae96471c --local-dir weights 360-jepa-c-dinov3-l.pth
hf download facebook/dinov2-small --revision ed25f3a31f01632728cabb09d1542f84ab7b0056 config.json model.safetensors
```

```sh
export OMP_NUM_THREADS=8 MKL_NUM_THREADS=8 OPENBLAS_NUM_THREADS=2
python3 -u run_panorama.py data weights/360-jepa-c-dinov3-l.pth > zhang.jsonl
python3 -u run_panorama.py data > dino.jsonl
python3 check_panorama.py zhang.jsonl dino.jsonl
```

[run_panorama.py](run_panorama.py) checks image and checkpoint hashes. Its spherical geometry and encoder configuration use [360-JEPA at b2dd84d](https://github.com/DeepCybo-PhysAI/360-JEPA/tree/b2dd84d145a10b5558bf7fa9ae1a7c64a340c161) under the [MIT license](360-JEPA-LICENSE). The metric adapts [matching-pair whitening](https://arxiv.org/abs/1711.02512v2) to aligned patches. No second research repository is needed.

**Protocol.** We use the first 16 clean training panoramas and the first 24 test panoramas in [manifest order](https://huggingface.co/datasets/Sofilyzia/PanoEnhance-10K/tree/b7167a7f7f3dcf96806007348a26e021c60bf335). The first eight test scenes were used for selection, including experimenting with centering, projections, different objectives and ridge values. The next 16 scenes provide the reported results. All 40 capture sequences differ. Encoder pretraining overlap is unknown.

The input sizes are 256 × 512 for 360°-JEPA-C and 224 × 448 for DINOv2-S. Training uses four 45° tilts about the horizontal axes. Test rotations use seed 731 and enter only during image generation and scoring. The scorer pools 512 patches over 16 rotations per scene with solid-angle weights. The auxiliary heads predict aligned moving-average teacher features with decay 0.996, 32 rays per image and 100 AdamW steps at learning rate 0.001 and weight decay 0.04. We average the medians for seeds 42, 43 and 44. Paired penalties share projection directions and use one ray per panorama, 256 directions and weight 0.25.

## How many views certify accuracy?

Populations P and Q produce identical distributions of training pairs. In both, an encoder that merges symbols 1 and 2 globally minimizes whitened scalar JEPA.

In P, class 0 ties for the highest count in both columns. In Q, symbol 1 favors class 1 and symbol 2 favors class 2. Merging them forces a single prediction and costs three correct answers out of 36.

[![Each column highlights the most frequent class, with ties broken by the lowest class number. After merging symbols 1 and 2, P stays at 15 correct predictions out of 36 and Q falls from 18 to 15.](symbol-merge.png)](symbol-merge.png)

A third view distinguishes P from Q through the probability that all three symbols agree.

| Population | JEPA loss | Input accuracy | Encoded accuracy | Loss in percentage points | Three views agree |
|---|---:|---:|---:|---:|---:|
| P | 255/256 | 5/12 | 5/12 | 0 | 43/288 |
| Q | 255/256 | 1/2 | 5/12 | 8⅓ | 45/288 |

With *k* equally likely classes and independent draws from the same distribution given the class, *k* views per group are necessary and sufficient in the worst case to identify Bayes accuracy from the exact group law. The same threshold applies to identifying whether a fixed nonconstant encoder that merges symbols preserves that accuracy. Finite-sample estimation uses agreement frequencies before and after encoding. The optimality claim above concerns whitened scalar JEPA. The two-view LeJEPA population objective agrees across the two populations at every encoder.

## Files

| File | What it contains |
| --- | --- |
| [Paper PDF](view-threshold.pdf) | The manuscript, proofs, and numerical stress cases |
| [LaTeX](view-threshold.tex) · [Bibliography](view-threshold.bib) | Manuscript sources |
| [Lean proof](ViewThreshold.lean) | Population view threshold and finite-batch obstruction |
| [Exact example](example.py) · [Numerical estimator](estimate.py) | Table 2 and the floating-point demo |

### Reproduce the example

Run the exact check from this directory with Python 3.8 or later. It uses the standard library and checks the ordered pair probabilities, optimal head, Bayes accuracies, and triple agreement with rational arithmetic.

```sh
python3 example.py
```

With NumPy installed, run the floating-point demo on the same two populations.

```sh
python3 estimate.py
```

Each population gives 5,184 equally weighted outcomes. The estimator sees only the unlabeled triples and the class count. The paper’s appendix shows how repeated roots can produce sizable numerical errors even at exact population frequencies.

## Reading the Lean proof

The [source guide](ViewThreshold.lean#L6-L30) explains the recovery argument, the rotated-polygon counterexample, and the finite-batch bound. Start with the two theorem statements at the end of the file.

1. [`threshold`](ViewThreshold.lean#L496-L510) gives the population upper bound for every finite alphabet. Its lower witness uses as many symbols as classes.
2. [`blind_batches`](ViewThreshold.lean#L512-L531) uses that witness to prove equal expected batch losses and a half-gap lower bound on estimation error below the threshold, for every batch size.

The [channel and accuracy definitions](ViewThreshold.lean#L38-L67) specify the probability model and the best single-view decision value. The [group-law and risk definitions](ViewThreshold.lean#L172-L186) describe what the observer sees and how batch losses are averaged. The manuscript supplies the fixed-alphabet lower bound, the JEPA example, the encoder-preservation theorem, and the minimax rates.

### Verify with Lean

With Elan installed, run these commands from `view-threshold/` to check the file in a pinned Mathlib checkout.

```sh
proof_file="$(pwd)/ViewThreshold.lean"
lean_workspace="$(mktemp -d)"
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$lean_workspace/mathlib4"
(
  cd "$lean_workspace/mathlib4"
  lake exe cache get
  lake env lean "$proof_file"
)
```

Both declarations report only `propext`, `Classical.choice`, and `Quot.sound` in their axiom dependencies.
