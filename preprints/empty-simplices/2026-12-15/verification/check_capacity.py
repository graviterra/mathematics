"""Exact arithmetic for Section 9. Optional external input is parsed as data only."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import comb, prod
from pathlib import Path
import re

DIGEST = "a576b1fa19e8290b0d24676739d94965c6cc640a03d70bc3ea3c2dfc85b9a639"
ALPHABET = ("000", "001", "002", "012", "021", "111", "222")
TYPES = tuple(range(7))
COUNTS = {7: 42, 8: 1_280_424, 9: 28}  # number of zeros, then number of masks


def require(test, message):
    if not test:
        raise ValueError(message)


def log_interval(x, steps=50):
    # ln x = 2 atanh((x-1)/(x+1)). Bound the tail by a geometric series.
    y = (x - 1) / (x + 1)
    require(Q(0) < y < Q(1), x)
    lo = 2 * sum(y**i / i for i in range(1, 2*steps, 2))
    return lo, lo + 2*y**(2*steps+1) / ((2*steps+1)*(1-y*y))


def log_checks():
    for x in ("4", "2.229671139787", "2.2297163382", "2.2204097937929", "2.2203999452"):
        lo, hi = log_interval(Q(x))
        floor = 10**12 // hi
        require(floor == 10**12 // lo, "log precision")
        print(f"1/log({x}) is in ({floor}/10^12, {floor+1}/10^12)")


def cap_checks():
    for counts, target in [(COUNTS, 22203999452), ({8: 1_270_863}, 22203761872)]:
        total = sum(
            count * 112**(118-z) * 12**z
            * sum(comb(z, i)*comb(27-z, 10-i)*5**i*4**(z-i) for i in range(z+1))
            for z, count in counts.items()
        )
        require(total * 10**(10*708) > comb(27, 10)*target**708, "averaged cap size")
        print(f"708 dimensions, input {counts}, base > {target}/10^10")


def marker_checks():
    for p in range(3, 500, 2):
        primes = [q for q in range(2, p+1) if all(q % d for d in range(2, q))]
        if primes[-1] != p:
            continue
        for k in range(2, p):
            scales = {pow(q, -1, p) for q in primes if q <= k}
            scales.update(-j for j in range(1, p//(k+1)+1))
            for q in range(2, p):
                t = pow(next(l for l in primes if q % l == 0), -1, p) if q <= k else -(p//q)
                require(t in scales and 0 < (q*t) % p < q, (p,k,q))
    print("Marker witnesses verified for every cutoff and multiplicity at odd primes below 500")


def rotations(s):
    return {s[i:]+s[:i] for i in range(3)}


def good(a, b, c):
    return any(sorted(z) in (["0","0","1"], ["0","0","2"], ["0","1","2"])
               for z in zip(a,b,c))


def verify_rows(rows):
    """Eliminate all possible bad triples by intersecting masks of third rows."""
    blocks = [rotations(s) for s in ALPHABET]
    weight = [3 - s.count("0") for s in ALPHABET]
    bad = {}
    for i,j,k in product(TYPES, repeat=3):
        bad[i,j,k] = False
        for a,b,c in product(blocks[i], blocks[j], blocks[k]):
            if i == j and a != b:
                require(any(u == "0" and v != "0" for u,v in zip(a,b)), "antichain")
            if weight[i] > weight[j]:
                require(any(u != "0" and v == "0" for u,v in zip(a,b)), "heavier")
            if not good(a,b,c):
                require(not (i == j == k and len({a,b,c}) > 1), "one row")
                require(not (i == j and weight[k] > weight[i]), "two rows")
                bad[i,j,k] = True
    require(sum(bad.values()) == 103, "rotation table")
    mask = {}
    for x,i,j in product(range(9), TYPES, TYPES):
        mask[x,i,j] = sum(1 << t for t,row in enumerate(rows) if bad[i,j,row[x]])
    # Compare the nine component weights in parallel in four-bit fields.
    bias = sum(8 << (4*i) for i in range(9))
    prof = [sum(weight[s] << (4*i) for i,s in enumerate(row)) for row in rows]
    universe = (1 << len(rows)) - 1
    for i,a in enumerate(rows):
        for j in range(i):
            diff = prof[i] - prof[j]
            require((bias + diff) & bias != bias and (bias - diff) & bias != bias, (i,j))
            candidates = universe ^ (1 << i) ^ (1 << j)
            for x,(u,v) in enumerate(zip(a, rows[j])):
                candidates &= mask[x,u,v]
                if not candidates:
                    break
            require(not candidates, ("bad triple", i,j))
    print("All local rotations, incomparable profiles and third-row exclusions passed")


def verify_letters(text):
    boxes = []
    for i in range(3):
        chunk = text.split(f"def CF{i}L : List V6 := [")[1].split("def ")[0]
        vectors = {tuple(map(int, re.findall("[012]", s)))
                   for s in re.findall(r"!\[([0-2, ]+)\]", chunk)}
        require(len(vectors) == (12,112,112)[i] and all(len(x)==6 for x in vectors), "box")
        boxes.append(vectors)
    for i,j,k in [(0,0,0),(1,1,1),(2,2,2),(0,0,1),(0,0,2),(0,1,2)]:
        for a,b in product(boxes[i],boxes[j]):
            c = tuple((-x-y)%3 for x,y in zip(a,b))
            require(c not in boxes[k] or (i==j==k and a==b==c), (a,b,c))
    print("Three six-coordinate input sets and extendability passed")


def screen(rows):
    """Compare every length-4/5 pattern by an exact nine-axis integer transform."""
    size = 4**9
    values = [0]*size
    for row in rows:
        zz = [ALPHABET[t].count("0") for t in row]
        pos = sum(z*4**i for i,z in enumerate(zz))
        values[pos] += 112**(9-sum(zz)) * 12**sum(zz)
    # With k long blocks in the group, these are the elementary symmetric sums
    # of degrees 0, 1, 2 and 3 of the three lengths.
    mat = [(1,12+k,48+8*k+comb(k,2),4**(3-k)*5**k) for k in range(4)]
    for axis in range(9):
        step = 4**axis
        for base in range(0,size,4*step):
            for offset in range(base,base+step):
                a,b,c,d = values[offset:offset+4*step:step]
                for k,(_,s1,s2,s3) in enumerate(mat):
                    values[offset+k*step] = a + b*s1 + c*s2 + d*s3
    best = [0]*28
    winners = []
    for ix,score in enumerate(values):
        k = sum(ix >> (2*i) & 3 for i in range(9))
        best[k] = max(best[k],score)
    opt = 7594755490443911233536
    for k,score in enumerate(best):
        left = (score * 112**(99+k))**117
        right = (opt * 112**108)**(108+k)
        require(left <= right and (left == right) == (k == 9), "wrong optimum")
    for ix,score in enumerate(values):
        if score == opt:
            winners.append(ix)
    require(winners == [sum(4**i for i in range(9))], "wrong pattern")
    print("All 4^9 profiles tested exactly. Unique optimal long-block counts", (1,)*9)


def verify_external(path):
    content = path.read_bytes()
    require(sha256(content).hexdigest() == DIGEST, "external artifact digest")
    text = content.decode()
    verify_letters(text)
    codes = text.split("def codesR : List ℕ := [")[1].split("]")[0]
    numbers = [int(s) for s in codes.split(",")]
    require(len(set(numbers)) == len(numbers) == 1768 and max(numbers) < 7**9, "row list")
    rows = [tuple(number//7**i % 7 for i in range(9)) for number in numbers]
    verify_rows(rows)
    counts = Counter()
    totals = Counter()
    for row in rows:
        zz = [ALPHABET[t].count("0") for t in row]
        counts[sum(zz)] += prod(len(rotations(ALPHABET[t])) for t in row)
        totals[sum(zz)] += prod((1,13,56,80)[z] for z in zz)
    require(counts == COUNTS, "weight counts")
    print("Expanded mask counts", sorted(counts.items()))
    print("Cyclic block sums", sorted(totals.items()))
    size = sum(totals[z]*12**z*112**(117-z) for z in totals)
    require(size * 10**(13*702) > 22204097937929**702, "cyclic cap size")
    print("702 dimensions, cyclic base > 22204097937929/10^13")
    screen(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", type=Path, help="pinned external text for full row verification")
    args = parser.parse_args()
    log_checks()
    cap_checks()
    marker_checks()
    if args.artifact is not None:
        verify_external(args.artifact)
    else:
        print("External row and letter tests omitted. Supply --artifact to run them.")
