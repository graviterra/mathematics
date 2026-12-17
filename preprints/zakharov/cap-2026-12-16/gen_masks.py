import numpy as np

from census import three

ok, _ = three()
np.packbits(ok, bitorder="little").tofile("valid.bin")
