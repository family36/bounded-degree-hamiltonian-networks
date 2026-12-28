"""Recompute five integer tables and their numerical summary."""
import csv
from importlib.util import module_from_spec, spec_from_file_location
import io
from itertools import groupby
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Checks require Python without -O")
spec = spec_from_file_location("capacity", HERE / "capacity.py")
c = module_from_spec(spec)
sys.modules[spec.name] = c
spec.loader.exec_module(c)

# Endpoint values for independent equality checks.
LOGICAL = 11756481381999519179111521969395
PHYSICAL = 49960343126931148834817200262106209281
FIRST_A = 128859218509028957971023070347406882375681
OLD_INNER = 291082082195006820298263715443275592648092977153
ROM4 = 402452792771424022089566209


def csv_bytes(rows):
    f = io.StringIO(newline="")
    writer = csv.writer(f, lineterminator="\n")
    for row in rows:
        assert len(row) == len(rows[0])
        writer.writerow(row)
    return f.getvalue().encode("utf-8")


def check():
    log = []
    dimensions = [("branch p n_first n_last w inner u support degree r_first r_last "
                   "mask_slack").split()]
    trees = ["p sample r logical pair after leaves before physical".split()]
    stages = [("p_first p_last branch a s t T g H query head gate branches increment "
               "stage stage_exponent stage_capacity u degree").split()]
    bounds = ["branch p_first p_last n_first n_last w inner support degree".split(),
              ("addition", "", "", 1, 159, "", "", "n", 159)]
    seams = ["p n_previous n_first n_last n_following u r_first r_last degree".split()]
    plans, ends, profiles = {}, {}, {}
    mask_cases, layouts, last = 0, 0, 159
    assert c.s(4)+23+1 == 186 and c.s(5)+23+1 == 510
    for p in range(2, 511):
        plan = plans[p] = c.schedule(p)
        first, end, r0, r1 = ends[p] = c.interval(p, plan)
        assert last+1 == first
        last = end
        M = 3**p
        if p < 7:
            fit = c.grouped(p, plan.w)
            if p in (2, 5):
                log.append(f"Fits P,H,logical,physical={fit} w={plan.w}")
            mask_cases += end-first+1
            slack = 16*M-(64+r1)
        else:
            slack = 16*(2*M//3-64)-10*M
            assert 3*slack == 2*M-3072 and slack > 0
            probes = (("min", r0), ("max", r1), ("cap", 10*M-1))
            if p < 20:
                for label, r in probes:
                    trees.append((p, label, r, *c.tree_profile(p, r)))
            else:
                profiles[p] = c.stage_profile(p, plan)
                _, S, t, _ = c.root(p)
                for _, r in probes:
                    c.seed_layout(p, r, S, t)
                    layouts += 1
        dimensions.append((plan.branch, p, first, end, plan.w, plan.inner,
                           plan.reserve, plan.support, plan.degree, r0, r1, slack))
        if p in (7, 19, 20, 185, 186, 509, 510):
            assert first-1 == 4*M+2 and end+1 == 4*3**(p+1)+3
            seams.append((p, first-1, first, end, end+1, plan.reserve, r0, r1, plan.degree))
            log.append(f"p={p} {plan.branch} u={plan.reserve} w={plan.w} "
                       f"r=[2M-{plan.reserve+64},10M-{plan.reserve+65}] D={plan.degree}")
    assert mask_cases == 8591 and layouts == 491*3
    assert ends[7][2:] == (4184, 21679) and ends[20][2] == 6973567143
    assert [plans[p].reserve for p in (7,19,20,185,186,509,510)] == [
        126, 126, 1595, 13259, 13405, 39649, 39973]
    assert trees[-1][:2] == (19, "cap")
    assert trees[-1][3] == max(r[3] for r in trees[1:]) == LOGICAL
    assert trees[-1][-1] == max(r[-1] for r in trees[1:]) == PHYSICAL
    assert c.cover(LOGICAL) == 104 and c.cover(PHYSICAL) == c.STANDARD
    assert trees[-2][1] == "max" and trees[-2][-1] < PHYSICAL
    log += [f"grouped suffixes={mask_cases}; seed layouts={layouts}",
            f"p=19 cap logical={LOGICAL} physical={PHYSICAL}",
            f"p=19 filled maximum-r physical={trees[-2][-1]}"]
    for item, group in groupby(profiles, key=profiles.get):
        ps = list(group)
        stages.append((ps[0], ps[-1], *item))
    assert [(row[0], row[1]) for row in stages[1:]] == [
        (20,30), (31,45), (46,67), (68,136), (137,140), (141,185),
        (186,286), (287,410), (411,509), (510,510)]
    for lo, hi, start, expected in ((20,185,141,FIRST_A), (186,509,411,OLD_INNER)):
        charges = {p: profiles[p][-5] for p in range(lo,hi+1)}
        assert max(charges.values()) == expected
        assert [p for p in charges if charges[p] == expected] == list(range(start,hi+1))
        log.append(f"p={start}..{hi} stage={expected} <= 2^{profiles[hi][-3]}")
    assert c.table(4, 186) == ROM4
    log += [f"tableCost(4)={ROM4} <= 2^107 <= 2^121; s(4)=162",
            f"p=510 example tableCost(5)={c.table(5,510)} <= 2^121; s(5)=486"]
    for p, q, inner in ((2,4,"0"), (5,6,"0"), (7,19,"0"), (20,185,"s(a)"),
                        (186,509,"s(a)+162"), (510,510,"s(a)+sum[s(5)..s(d)]")):
        x = plans[p]
        for j in range(p,q+1):
            y = plans[j]
            assert (x.branch,x.w,x.support) == (y.branch,y.w,y.support)
        bounds.append((x.branch if p < 510 else "long", p, q if p < 510 else "",
                       ends[p][0], ends[q][1] if p < 510 else "", x.w, inner,
                       x.support, x.degree))
    assert [r[-1] for r in bounds[1:]] == [159,119,144,153,164,145,145]
    assert max(r[-1] for r in bounds[1:]) == 164
    log.append("PASS arithmetic only. p=2..509 and the witness at 510. "
               "Long-band generality requires W9Long.upper.")
    return {"bounds.csv": csv_bytes(bounds), "dimensions.csv": csv_bytes(dimensions),
            "standard.csv": csv_bytes(trees), "stages.csv": csv_bytes(stages),
            "seams.csv": csv_bytes(seams), "arithmetic.txt": ("\n".join(log)+"\n").encode()}


def main():
    outputs = check()
    for name, data in outputs.items():
        if (HERE / name).read_bytes() != data:
            raise SystemExit(f"Mismatch in {name}")
    sys.stdout.write(outputs["arithmetic.txt"].decode("utf-8"))


if __name__ == "__main__":
    main()
