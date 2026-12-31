# Figure 1 · Total variation distance

![Lower and upper estimates by move](TV-decay.png)

[Vector PDF](TV-decay.pdf) · [All 45 coordinates](TV-decay.csv) · [Estimators and methods](decay/NUMERICAL.md) · [Raw solution records](witnesses/)

The two curves coincide with the exact values through move 15. For moves 16 through 45 the figure estimates a probability difference and an expected shortfall. The shaded area is the gap between the two estimates. It has no assigned coverage probability.

The experiment uses a fixed predictor and a 15-move suffix. It has its own sample, including at 26 and 27. The [main experiment](../experiment/) uses a different lower event and four trials with 18-move suffixes for the upper bound. The two designs can have different population means. The comparison files retain the historical estimates available when the figure was drawn. Use the [final moments](../experiment/precision/moments.json) for the main results.

Run from `sampling/figure`, keeping assertions enabled.

~~~sh
python3 -B scripts/check_numerical_curve.py
python3 -B decay/replay_numerical.py
python3 -B decay/check_piece_scores.py
python3 -B decay/verify_witnesses.py --slots
python3 -B decay/plot.py TV-decay.csv redrawn
~~~

The first command uses the Python standard library. The others use NumPy. The `--slots` option requires C++20, and redrawing the plot requires Matplotlib. The checks read the XZ streams in [witnesses](witnesses/) directly. The [digest list](witnesses/SHA256SUMS) there refers to the decompressed records. The repository manifest covers the compressed files.
