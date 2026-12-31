"""Plot the complete TV chart and a separate detail from the same data.

From the project root run python3 decay/plot.py [table.csv] [output-stem].
The main plot keeps all 45 move labels and all 21 TV labels.
"""
from pathlib import Path
import csv, json, math, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FormatStrFormatter
import numpy as np

PALETTE = json.loads(Path(__file__).with_name("colors.json").read_text())
PHI = (1 + math.sqrt(5)) / 2
STYLE = {"pdf.fonttype":42, "ps.fonttype":42, "path.simplify":False,
         "font.family":"STIXGeneral", "mathtext.fontset":"stix",
         "xtick.color":"#2B353D", "ytick.color":"#2B353D",
         "axes.labelcolor":"#141F2A", "savefig.bbox":None}

def plot(rows, path, detail=False):
    # The plotting rectangle, without the text, has aspect ratio phi.
    # The full chart has 630 pixels per vertical unit in the PNG.
    width, height, left, bottom = 1220, 800, 108, 93
    h = 1.05 * 630
    w = h * PHI
    fig = plt.figure(figsize=(width/100, height/100), dpi=100,
                     layout=None, facecolor="white")
    ax = fig.add_axes([left/width, bottom/height, w/width, h/height])
    first, last, start, stop, unit = (23, 38, 1, 20, 40) if detail else (1, 45, 0, 20, 20)
    n = np.arange(first, last+1)
    ax.set_xticks(n)
    ax.set_yticks(np.arange(start, stop+1)/unit)
    ax.set_xlim(first-.5, last+.5)
    ax.set_ylim((start-.5)/unit, (stop+.5)/unit)
    ax.yaxis.set_major_formatter(FormatStrFormatter("%.3f" if detail else "%.2f"))
    ax.tick_params(length=4.4, width=.80, pad=5, labelsize=11)
    for spine in ax.spines.values():
        spine.set_color("#5B6770")
        spine.set_linewidth(.8)
    ax.set_axisbelow(True)
    ax.yaxis.grid(True, color="#D7DFE3", lw=.72)
    ax.xaxis.grid(True, color="#E9EDF0", lw=.50)
    for i,tick,line in zip(n, ax.get_xticklabels(), ax.get_xgridlines()):
        if i % 5 == 0 or detail:
            line.set_color("#D1D8DD")
            line.set_linewidth(.64)
        else:
            tick.set_color("#46535E")
    for y,tick,line in zip(ax.get_yticks(), ax.get_yticklabels(), ax.get_ygridlines()):
        if np.isclose(y,.25):
            line.set_color("#7B8993")
            line.set_linewidth(1.02)
            tick.set_color("#162738")
    lo,hi = (np.array([float(rows[i-1][k]) for i in n]) for k in ("lower","upper"))
    assert np.all(lo <= hi+1.e-13)
    # Draw the lower curve last wherever the two values coincide.
    ax.fill_between(n, lo, hi, color=PALETTE["shade"], alpha=PALETTE["opacity"], lw=0, zorder=2)
    for vals, key in ((hi,"upper"), (lo,"lower")):
        ax.plot(n, vals, color=PALETTE[key], lw=1.78, linestyle="-",
                solid_capstyle="round", label=key.title()+" bound", zorder=3)
    ax.set_xlabel(r"$n$", fontsize=16, labelpad=7)
    ax.set_ylabel(r"$\mathrm{TV}(X_n,X_\infty)$", fontsize=16, labelpad=10)
    ax.legend(loc="center", bbox_to_anchor=(.806,.908), ncol=2, fontsize=13.25,
              columnspacing=1.85, handlelength=2.5, handletextpad=.65,
              borderpad=.7, framealpha=1, fancybox=False, edgecolor="none")
    fig.canvas.draw()
    assert len(fig.axes)==1 and len(ax.lines)==2
    assert abs(ax.bbox.width/ax.bbox.height-PHI)<1.e-12
    assert [v.get_text() for v in ax.get_xticklabels()]==list(map(str,n))
    assert len(ax.get_yticklabels())==stop-start+1
    for labels in (ax.get_xticklabels(), ax.get_yticklabels()):
        boxes=[a.get_window_extent() for a in labels]
        assert all(not a.overlaps(b) for a,b in zip(boxes,boxes[1:]))
    fig.savefig(str(path)+".png", dpi=100)
    fig.savefig(str(path)+".pdf", metadata={"Title":"Total variation bounds for the Rubik’s Cube walk",
                                            "Creator":"Matplotlib"})
    plt.close(fig)

if __name__=="__main__":
    table = Path(sys.argv[1] if len(sys.argv)>1 else "TV-decay.csv")
    path = sys.argv[2] if len(sys.argv)>2 else "TV-decay"
    with table.open() as f:
        rows = list(csv.DictReader(f))
    assert [int(r["n"]) for r in rows]==list(range(1,46))
    with plt.rc_context(STYLE):
        plot(rows, path)
        plot(rows, path+"-detail", True)
