from collections import Counter

import numpy as np

from hill import F, V

G = np.fromfile("group.bin", np.int16).reshape(-1, 363)
I = sorted(range(363), key=lambda x: (min(G[:, x]), x))
pos = np.argsort(I)
G = pos[G[:, I]]
read = np.fromfile("read.bin", "uint8").reshape(-1, 45)[I]
LIN = np.array([F[i // 3] for i in I], dtype=int)
G.astype(np.uint16).tofile("perm.dat")
read.tofile("val.dat")
s = np.array(V)
A = s @ np.array([81, 27, 9, 3, 1])
assert list(A) == list(range(243))
((s[:, None] + LIN[None, :]) % 3 @ np.array([81, 27, 9, 3, 1])).astype(
    np.uint8
).T.copy().tofile("plus.dat")
print(Counter(np.min(G, axis=0)))
