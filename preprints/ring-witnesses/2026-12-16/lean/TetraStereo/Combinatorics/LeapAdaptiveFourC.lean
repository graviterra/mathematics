import TetraStereo.Combinatorics.LeapAdaptiveFourB

/-! # Subtrees for the four-error query strategy, part 3 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
open Tree

def part4_1200 : Tree :=
  (ask 70 (ask 26 (ask 33 (ask 42 (leaf 7) (leaf 5)) (ask 6 (leaf 5) (leaf 3))) (ask 44 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (leaf 2))

def part4_1201 : Tree :=
  (ask 47 (ask 56 (ask 19 (ask 28 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1202 : Tree :=
  (ask 30 (ask 20 (leaf 5) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 2 (ask 10 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1203 : Tree :=
  (ask 34 (leaf 3) (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1204 : Tree :=
  (ask 203 (ask 56 (ask 35 (ask 84 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1205 : Tree :=
  (ask 22 (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (leaf 2))

def part4_1206 : Tree :=
  (ask 12 (ask 18 (leaf 3) (leaf 2)) (leaf 2))

def part4_1207 : Tree :=
  (ask 16 (ask 22 (leaf 3) (leaf 2)) (leaf 2))

def part4_1208 : Tree :=
  (ask 40 (ask 89 (ask 12 (ask 44 part4_1198 part4_1199) (ask 154 part4_1200 (leaf 2))) (ask 35 (ask 124 part4_1201 part4_1202) (ask 4 (leaf 3) part4_1203))) (ask 42 (ask 112 (ask 28 part4_1204 part4_1205) (ask 6 part4_1206 (leaf 2))) (ask 4 (ask 10 part4_1207 (leaf 2)) (leaf 2))))

def part4_1209 : Tree :=
  (ask 42 (ask 56 (ask 28 (leaf 7) (leaf 5)) (ask 6 (leaf 3) (leaf 2))) (leaf 2))

def part4_1210 : Tree :=
  (ask 16 (leaf 3) (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1211 : Tree :=
  (ask 70 (leaf 3) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1212 : Tree :=
  (ask 60 (leaf 3) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1213 : Tree :=
  (ask 22 (ask 2 (leaf 5) (ask 32 (leaf 5) (ask 6 (leaf 3) (leaf 2)))) (ask 2 (ask 32 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1214 : Tree :=
  (ask 75 (ask 6 (leaf 3) (ask 4 (leaf 3) (leaf 2))) (ask 105 (ask 35 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 3))))

def part4_1215 : Tree :=
  (ask 42 (ask 70 (ask 35 (leaf 7) (leaf 3)) (ask 2 (leaf 5) (leaf 2))) (ask 4 (ask 10 (leaf 3) (leaf 2)) (leaf 2)))

def part4_1216 : Tree :=
  (ask 28 (ask 56 (leaf 7) (ask 98 (leaf 7) (ask 4 (leaf 3) (leaf 2)))) (ask 42 (ask 56 (leaf 7) (leaf 2)) (leaf 2)))

def part4_1217 : Tree :=
  (ask 145 (ask 4 (leaf 3) (ask 10 (leaf 3) (leaf 2))) (ask 19 (ask 29 (leaf 5) (leaf 3)) (ask 33 (ask 8 (leaf 5) (leaf 3)) (ask 26 (leaf 5) (leaf 7)))))

def part4_1218 : Tree :=
  (ask 40 (ask 35 (ask 119 (ask 161 part4_1209 part4_1210) (ask 4 (leaf 3) part4_1203)) (ask 17 (ask 10 (leaf 3) part4_1211) (leaf 3))) (ask 12 (ask 180 (ask 30 (leaf 3) part4_1212) (ask 47 part4_1213 part4_1214)) (ask 47 (ask 112 part4_1215 (leaf 2)) (ask 35 part4_1216 part4_1217))))

def part4_1219 : Tree :=
  (ask 90 (leaf 7) (leaf 5))

def part4_1220 : Tree :=
  (ask 34 (ask 13 (ask 27 (ask 55 part4_772 part4_1219) (ask 97 (leaf 7) (leaf 5))) (ask 48 (leaf 7) (leaf 5))) (ask 69 (ask 104 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1221 : Tree :=
  (ask 27 (ask 104 (ask 97 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_1222 : Tree :=
  (ask 188 (ask 62 (ask 34 (ask 55 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 3))

def part4_1223 : Tree :=
  (ask 26 (leaf 5) (ask 8 (leaf 5) (ask 12 (leaf 3) (leaf 2))))

def part4_1224 : Tree :=
  (ask 53 (ask 5 (ask 4 (ask 12 part4_684 (leaf 5)) (leaf 5)) (leaf 5)) (ask 56 (leaf 5) (ask 71 (leaf 5) (leaf 3))))

def part4_1225 : Tree :=
  (ask 116 (ask 53 (leaf 7) (ask 56 (leaf 5) (leaf 3))) (leaf 3))

def part4_1226 : Tree :=
  (ask 88 (leaf 3) (ask 188 (leaf 7) (ask 26 (leaf 5) (leaf 3))))

def part4_1227 : Tree :=
  (ask 209 (ask 20 (ask 27 (leaf 7) (leaf 5)) (ask 12 (leaf 3) (leaf 2))) (leaf 3))

def part4_1228 : Tree :=
  (ask 10 (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (leaf 2))

def part4_1229 : Tree :=
  (ask 10 (leaf 3) (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1230 : Tree :=
  (ask 18 (leaf 3) (ask 26 (leaf 5) (ask 12 (leaf 3) (leaf 2))))

def part4_1231 : Tree :=
  (ask 146 (ask 83 (ask 20 (ask 62 part4_1220 part4_1221) (ask 90 part4_1222 part4_1223)) (ask 11 (ask 26 part4_1224 part4_1225) (ask 18 (leaf 3) part4_1226))) (ask 83 (ask 125 (ask 34 part4_1227 part4_1228) (ask 11 part4_1229 (leaf 3))) (ask 11 (ask 71 part4_1230 (leaf 3)) (leaf 3))))

def part4_1232 : Tree :=
  (ask 113 (ask 29 (ask 15 (ask 22 (leaf 7) (leaf 5)) (leaf 5)) (ask 23 (leaf 5) (leaf 3))) (leaf 3))

def part4_1233 : Tree :=
  (ask 11 (ask 26 (ask 56 (leaf 5) (leaf 3)) (leaf 3)) (leaf 3))

def part4_1234 : Tree :=
  (ask 4 (leaf 3) (ask 10 (leaf 3) (ask 16 (leaf 3) (leaf 2))))

def part4_1235 : Tree :=
  (ask 3 (leaf 3) (ask 9 (leaf 3) (leaf 2)))

def part4_1236 : Tree :=
  (ask 15 (ask 5 (leaf 5) (leaf 3)) (ask 22 (ask 2 (leaf 5) (leaf 3)) (ask 8 (leaf 5) (ask 29 (leaf 5) (leaf 7)))))

def part4_1237 : Tree :=
  (ask 1 (ask 71 (ask 176 (ask 8 part4_1232 part4_1233) (ask 5 part4_1234 (leaf 3))) (leaf 3)) (ask 141 (leaf 3) (ask 36 (ask 2 part4_1235 (leaf 3)) (ask 106 (leaf 3) part4_1236))))

def part4_1238 : Tree :=
  (ask 18 (ask 32 (ask 25 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (ask 21 (leaf 5) (leaf 3)))

def part4_1239 : Tree :=
  (ask 29 (ask 44 (leaf 5) (leaf 3)) (leaf 3))

def part4_1240 : Tree :=
  (ask 16 (leaf 3) (ask 22 (leaf 3) (leaf 2)))

def part4_1241 : Tree :=
  (ask 26 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

def part4_1242 : Tree :=
  (ask 8 (leaf 5) (ask 10 (leaf 3) (leaf 2)))

def part4_1243 : Tree :=
  (ask 25 (ask 20 (leaf 5) (ask 10 (leaf 3) (leaf 2))) (ask 102 (ask 2 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1244 : Tree :=
  (ask 4 (ask 179 (ask 74 (ask 11 part4_1238 part4_1239) (ask 10 (leaf 3) part4_1240)) (leaf 3)) (ask 46 (ask 34 (leaf 3) (ask 64 (leaf 3) part4_1241)) (ask 88 (ask 16 (leaf 3) part4_1242) (ask 11 (leaf 2) part4_1243))))

def part4_1245 : Tree :=
  (ask 10 (leaf 3) (ask 16 (leaf 3) (leaf 2)))

def part4_1246 : Tree :=
  (ask 46 (ask 32 (leaf 7) (ask 10 (leaf 3) (leaf 2))) (leaf 2))

def part4_1247 : Tree :=
  (ask 40 (ask 130 (ask 20 (leaf 5) (leaf 3)) (ask 12 (leaf 7) (leaf 2))) (leaf 2))

def part4_1248 : Tree :=
  (ask 166 (leaf 3) (ask 19 (ask 44 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (ask 12 (ask 2 (leaf 5) (leaf 3)) (ask 33 (leaf 5) (leaf 7)))))

def part4_1249 : Tree :=
  (ask 8 (leaf 5) (ask 38 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1250 : Tree :=
  (ask 8 (ask 18 (leaf 5) (leaf 2)) (leaf 2))

def part4_1251 : Tree :=
  (ask 27 (ask 2 (leaf 5) (ask 12 (leaf 3) (leaf 2))) (ask 55 (ask 5 (leaf 5) (leaf 3)) (ask 48 (leaf 5) (leaf 7))))

def part4_1252 : Tree :=
  (ask 2 (leaf 5) (ask 32 (leaf 5) (ask 12 (leaf 3) (leaf 2))))

def part4_1253 : Tree :=
  (ask 111 (leaf 3) (ask 69 (ask 29 (leaf 5) (leaf 3)) (ask 20 (leaf 5) (ask 62 (leaf 5) (leaf 7)))))

def part4_1254 : Tree :=
  (ask 104 (leaf 5) (ask 55 (ask 5 (leaf 5) (leaf 3)) (ask 69 (leaf 5) (leaf 7))))

def part4_1255 : Tree :=
  (ask 97 (leaf 5) (leaf 7))

def part4_1256 : Tree :=
  (ask 69 (ask 104 (leaf 5) (leaf 7)) (leaf 7))

def part4_1257 : Tree :=
  (ask 20 (ask 55 (leaf 5) (ask 90 (leaf 5) (leaf 7))) (ask 48 (ask 153 (ask 8 (leaf 5) (leaf 3)) (leaf 7)) (ask 55 (ask 90 (leaf 5) (leaf 7)) (ask 62 part4_1255 part4_1256))))

def part4_1258 : Tree :=
  (ask 181 (ask 11 (ask 4 (ask 34 part4_1245 part4_1246) (ask 10 part4_1207 (leaf 2))) (ask 46 (ask 4 (leaf 3) part4_1245) (ask 5 part4_1247 part4_1248))) (ask 13 (ask 83 (ask 28 part4_1249 part4_1250) (ask 34 part4_1239 part4_1251)) (ask 27 (ask 97 part4_1252 part4_1253) (ask 34 part4_1254 part4_1257))))

def part4_1259 : Tree :=
  (ask 140 (ask 56 (ask 63 (ask 189 part4_1064 part4_1082) (ask 28 part4_1104 part4_1112)) (ask 126 (ask 182 part4_1130 part4_1143) (ask 196 part4_1155 part4_1167))) (ask 77 (ask 182 (ask 56 part4_1184 part4_1197) (ask 5 part4_1208 part4_1218)) (ask 6 (ask 41 part4_1231 part4_1237) (ask 76 part4_1244 part4_1258))))

def part4_1260 : Tree :=
  (ask 5 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 29 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 50 (leaf 7) (ask 85 (leaf 7) (leaf 5))))

def part4_1261 : Tree :=
  (ask 64 (ask 15 (ask 22 (ask 12 part4_1260 (leaf 7)) (ask 57 (leaf 7) part4_29)) (ask 50 (ask 85 (leaf 7) part4_229) (ask 85 part4_229 (leaf 5)))) (ask 149 (ask 85 (ask 29 (leaf 7) part4_53) (ask 100 (leaf 7) part4_360)) (ask 29 (ask 99 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1262 : Tree :=
  (ask 58 (ask 65 (ask 79 (ask 93 (leaf 7) part4_137) (ask 149 (leaf 7) (leaf 5))) (ask 170 (leaf 7) (ask 29 (leaf 5) (leaf 3)))) (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1263 : Tree :=
  (ask 20 (leaf 7) (ask 55 (leaf 7) (leaf 5)))

def part4_1264 : Tree :=
  (ask 19 (leaf 5) (ask 3 (leaf 3) (leaf 2)))

def part4_1265 : Tree :=
  (ask 13 (ask 51 (ask 34 (ask 6 part4_1263 part4_824) (ask 79 (leaf 7) part4_401)) (ask 6 (ask 41 (leaf 7) (leaf 5)) (leaf 5))) (ask 100 (ask 104 (ask 121 part4_4 part4_1264) (leaf 7)) (ask 37 (ask 58 (leaf 7) (leaf 3)) (leaf 3))))

def part4_1266 : Tree :=
  (ask 121 (leaf 7) (ask 8 (ask 29 (ask 10 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_1267 : Tree :=
  (ask 39 (leaf 7) (ask 74 (leaf 7) (leaf 5)))

def part4_1268 : Tree :=
  (ask 107 (ask 11 (ask 18 (ask 25 part4_1267 part4_596) (ask 53 (leaf 7) (leaf 5))) (ask 86 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 11 (ask 32 (leaf 7) (leaf 3)) (leaf 3)))

def part4_1269 : Tree :=
  (ask 184 (ask 149 (leaf 7) (ask 25 (ask 8 (leaf 5) (leaf 3)) (leaf 7))) (ask 149 (ask 11 (leaf 5) (leaf 7)) (leaf 5)))

def part4_1270 : Tree :=
  (ask 184 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (ask 22 (leaf 5) (ask 1 (leaf 5) (leaf 3))))

def part4_1271 : Tree :=
  (ask 24 (ask 17 (leaf 5) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_1272 : Tree :=
  (ask 51 (leaf 7) (ask 121 (leaf 7) (leaf 5)))

def part4_1273 : Tree :=
  (ask 191 (ask 58 (ask 30 (ask 44 part4_1272 part4_1030) (ask 65 (leaf 7) (leaf 5))) (ask 163 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 51 (ask 121 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1274 : Tree :=
  (ask 44 (ask 58 (ask 121 (ask 149 (leaf 7) (leaf 5)) (ask 10 (leaf 5) (leaf 3))) (leaf 3)) (ask 22 (leaf 5) (ask 10 (leaf 5) (leaf 3))))

def part4_1275 : Tree :=
  (ask 100 (ask 79 (ask 51 (leaf 7) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 3))

def part4_1276 : Tree :=
  (ask 163 (ask 184 (ask 121 (leaf 7) (leaf 5)) (ask 10 (leaf 5) (ask 8 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1277 : Tree :=
  (ask 6 (ask 21 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 17 (leaf 5) (ask 5 (leaf 5) (leaf 3))))

def part4_1278 : Tree :=
  (ask 22 (leaf 5) (ask 10 (leaf 5) (leaf 3)))

def part4_1279 : Tree :=
  (ask 16 (ask 44 (ask 1 (ask 8 part4_1261 part4_1262) (ask 92 part4_1265 part4_1266)) (ask 79 (ask 4 part4_1268 part4_1269) (ask 149 part4_1270 part4_1271))) (ask 86 (ask 37 (ask 79 part4_1273 part4_1274) (ask 58 part4_1275 (leaf 3))) (ask 51 (ask 191 part4_1276 part4_1277) (ask 6 part4_1278 (leaf 5)))))

def part4_1280 : Tree :=
  (ask 163 (ask 44 (ask 51 (ask 93 (leaf 7) part4_137) (ask 86 (leaf 7) (leaf 5))) (ask 86 (ask 79 (leaf 7) (leaf 5)) (leaf 3))) (ask 93 (ask 128 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1281 : Tree :=
  (ask 86 (ask 121 (ask 93 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 5))

def part4_1282 : Tree :=
  (ask 107 (ask 44 (ask 16 (ask 93 (leaf 7) (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_1283 : Tree :=
  (ask 5 (leaf 5) (ask 35 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_1284 : Tree :=
  (ask 79 (ask 163 (ask 170 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (ask 1 (leaf 5) (leaf 2))) (leaf 2))

def part4_1285 : Tree :=
  (ask 21 (leaf 3) (ask 29 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1286 : Tree :=
  (ask 69 (leaf 3) (ask 17 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1287 : Tree :=
  (ask 78 (ask 16 (ask 8 (ask 24 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (leaf 3))) (leaf 5))

def part4_1288 : Tree :=
  (ask 100 (ask 38 (ask 16 (leaf 7) (leaf 3)) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_1289 : Tree :=
  (ask 5 (ask 22 (leaf 5) (leaf 3)) (leaf 3))

def part4_1290 : Tree :=
  (ask 17 (leaf 5) (ask 5 (leaf 5) (ask 15 (leaf 3) (leaf 2))))

def part4_1291 : Tree :=
  (ask 37 (ask 128 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_1292 : Tree :=
  (ask 17 (leaf 5) (ask 5 (leaf 5) (leaf 3)))

def part4_1293 : Tree :=
  (ask 58 (ask 65 (ask 149 (ask 16 part4_1280 part4_1281) (ask 79 part4_1282 part4_1283)) (ask 44 (ask 86 part4_1284 part4_1285) (ask 39 (leaf 3) part4_1286))) (ask 3 (ask 17 (ask 22 part4_1287 part4_1288) (ask 18 (leaf 3) part4_1289)) (ask 198 (ask 52 part4_1290 part4_1291) (ask 18 part4_1292 (leaf 5)))))

def part4_1294 : Tree :=
  (ask 44 (ask 37 (ask 51 (ask 58 (leaf 7) part4_52) (ask 86 (leaf 7) (leaf 5))) (ask 72 (leaf 7) (leaf 5))) (ask 86 (ask 149 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2))))

def part4_1295 : Tree :=
  (ask 44 (ask 184 (leaf 7) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_1296 : Tree :=
  (ask 86 (ask 44 (ask 72 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 3))

def part4_1297 : Tree :=
  (ask 5 (leaf 5) (ask 8 (leaf 5) (leaf 3)))

def part4_1298 : Tree :=
  (ask 37 (ask 44 (ask 51 (leaf 7) (leaf 5)) (ask 17 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (leaf 3)))

def part4_1299 : Tree :=
  (ask 6 (leaf 3) (ask 12 (leaf 3) (leaf 2)))

def part4_1300 : Tree :=
  (ask 10 (leaf 5) (ask 28 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1301 : Tree :=
  (ask 8 (ask 10 (leaf 5) (leaf 2)) (leaf 2))

def part4_1302 : Tree :=
  (ask 86 (ask 37 (ask 93 (leaf 7) (leaf 5)) (leaf 5)) (ask 29 (leaf 5) (leaf 3)))

def part4_1303 : Tree :=
  (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3))

def part4_1304 : Tree :=
  (ask 18 (leaf 3) (ask 5 (leaf 5) (leaf 3)))

def part4_1305 : Tree :=
  (ask 5 (leaf 5) (ask 20 (leaf 5) (leaf 3)))

def part4_1306 : Tree :=
  (ask 20 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1307 : Tree :=
  (ask 23 (ask 16 (ask 107 (ask 79 part4_1294 part4_1295) (ask 37 part4_1296 part4_1297)) (ask 156 (ask 58 part4_1298 part4_1299) (ask 30 part4_1300 part4_1301))) (ask 170 (ask 58 (ask 44 part4_1302 part4_1303) (ask 3 part4_1304 part4_1305)) (ask 18 (leaf 3) (ask 48 (leaf 3) part4_1306))))

def part4_1308 : Tree :=
  (ask 35 (leaf 5) (leaf 3))

def part4_1309 : Tree :=
  (ask 18 (leaf 3) (leaf 2))

def part4_1310 : Tree :=
  (ask 15 (leaf 3) (ask 21 (leaf 3) (leaf 2)))

def part4_1311 : Tree :=
  (ask 17 (ask 32 (leaf 5) (leaf 3)) (leaf 3))

def part4_1312 : Tree :=
  (ask 19 (ask 29 (leaf 5) (leaf 3)) (ask 33 (ask 8 (leaf 5) (leaf 3)) (ask 26 (leaf 5) (leaf 7))))

def part4_1313 : Tree :=
  (ask 5 (ask 110 (ask 26 (ask 19 part4_273 part4_472) (ask 20 part4_1308 (leaf 3))) (ask 6 (leaf 3) (ask 12 (leaf 3) part4_1309))) (ask 75 (leaf 3) (ask 180 (ask 3 (leaf 3) part4_1310) (ask 12 part4_1311 part4_1312))))

def part4_1314 : Tree :=
  (ask 25 (ask 53 (ask 46 (ask 74 (leaf 7) part4_450) (ask 81 (leaf 7) (leaf 5))) (ask 158 (leaf 7) (ask 26 (leaf 5) (leaf 3)))) (ask 130 (leaf 7) (ask 1 (leaf 5) (leaf 3))))

def part4_1315 : Tree :=
  (ask 53 (ask 88 (leaf 7) (leaf 5)) (leaf 5))

def part4_1316 : Tree :=
  (ask 74 (ask 53 (ask 81 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_1317 : Tree :=
  (ask 2 (leaf 5) (ask 5 (leaf 5) (leaf 3)))

def part4_1318 : Tree :=
  (ask 46 (ask 18 (ask 74 (leaf 7) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (ask 2 (leaf 3) (leaf 2))))

def part4_1319 : Tree :=
  (ask 54 (leaf 3) (ask 5 (leaf 5) (leaf 3)))

def part4_1320 : Tree :=
  (ask 11 (ask 18 (ask 67 (leaf 7) (leaf 5)) (leaf 5)) (ask 29 (leaf 5) (leaf 3)))

def part4_1321 : Tree :=
  (ask 10 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1322 : Tree :=
  (ask 12 (leaf 3) (ask 18 (leaf 3) (leaf 2)))

def part4_1323 : Tree :=
  (ask 32 (ask 4 (ask 11 (ask 18 part4_1314 part4_1315) (ask 46 part4_1316 part4_1317)) (ask 179 (ask 25 part4_1318 (leaf 3)) (ask 24 part4_1319 part4_1317))) (ask 95 (ask 200 (ask 4 part4_1320 part4_1321) (ask 6 part4_1322 part4_1206)) (ask 6 (leaf 3) (ask 12 (leaf 3) part4_1309))))

def part4_1324 : Tree :=
  (ask 8 (ask 1 (ask 64 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2))))

def part4_1325 : Tree :=
  (ask 22 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1326 : Tree :=
  (ask 22 (leaf 5) (leaf 2))

def part4_1327 : Tree :=
  (ask 2 (leaf 5) (ask 6 (leaf 3) (leaf 2)))

def part4_1328 : Tree :=
  (ask 2 (leaf 5) (ask 32 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1329 : Tree :=
  (ask 2 (ask 22 (leaf 5) (leaf 2)) (leaf 2))

def part4_1330 : Tree :=
  (ask 11 (ask 26 (leaf 5) (leaf 3)) (leaf 3))

def part4_1331 : Tree :=
  (ask 15 (ask 20 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (ask 22 (ask 2 (leaf 5) (leaf 3)) (ask 8 (leaf 5) (leaf 7))))

def part4_1332 : Tree :=
  (ask 29 (ask 120 (ask 169 (ask 22 part4_1324 (leaf 2)) (ask 10 (leaf 5) part4_1325)) (ask 2 (ask 12 part4_1326 (leaf 2)) (leaf 2))) (ask 50 (ask 69 (ask 20 (leaf 5) part4_1327) (leaf 5)) (ask 197 (ask 12 part4_1328 part4_1329) (ask 36 part4_1330 part4_1331))))

def part4_1333 : Tree :=
  (ask 51 (ask 23 (ask 149 (leaf 7) (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3)))

def part4_1334 : Tree :=
  (ask 80 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

def part4_1335 : Tree :=
  (ask 37 (ask 32 (leaf 5) (ask 4 (leaf 3) (leaf 2))) (ask 30 (ask 5 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (leaf 7))))

def part4_1336 : Tree :=
  (ask 2 (ask 79 (ask 184 (ask 44 part4_1333 part4_1305) (ask 19 part4_1159 (leaf 5))) (leaf 5)) (ask 170 (ask 20 (leaf 5) (ask 50 (leaf 5) part4_1334)) (ask 65 (ask 10 part4_1160 part4_1162) (ask 16 part4_1330 part4_1335))))

def part4_1337 : Tree :=
  (ask 32 (leaf 5) (leaf 3))

def part4_1338 : Tree :=
  (ask 97 (leaf 5) (ask 3 (leaf 3) (leaf 2)))

def part4_1339 : Tree :=
  (ask 18 (ask 8 (leaf 5) (leaf 3)) (ask 11 (leaf 5) (ask 60 (leaf 5) (ask 137 (leaf 5) (leaf 7)))))

def part4_1340 : Tree :=
  (ask 32 (leaf 5) (ask 46 (leaf 5) (ask 60 (leaf 5) (leaf 7))))

def part4_1341 : Tree :=
  (ask 60 (ask 5 (leaf 5) (leaf 3)) (ask 32 (leaf 5) (ask 88 (leaf 5) (leaf 7))))

def part4_1342 : Tree :=
  (ask 32 (leaf 5) (ask 130 (ask 5 (leaf 5) (leaf 3)) (ask 137 (leaf 5) (leaf 7))))

def part4_1343 : Tree :=
  (ask 88 (leaf 5) (leaf 7))

def part4_1344 : Tree :=
  (ask 95 (ask 130 (leaf 5) (leaf 7)) (leaf 7))

def part4_1345 : Tree :=
  (ask 60 (ask 95 (leaf 5) (ask 130 (leaf 5) (leaf 7))) (ask 32 (ask 137 (leaf 5) (leaf 7)) (ask 46 (ask 81 (leaf 5) (leaf 7)) (ask 53 part4_1343 part4_1344))))

def part4_1346 : Tree :=
  (ask 102 (ask 67 (ask 2 (leaf 5) (ask 17 (leaf 5) part4_1337)) (ask 32 (ask 37 (leaf 5) part4_1338) (ask 144 (leaf 3) part4_1339))) (ask 11 (ask 116 (ask 1 (leaf 5) part4_404) (ask 53 part4_622 part4_1340)) (ask 18 (ask 53 (leaf 5) part4_1341) (ask 67 part4_1342 part4_1345))))

def part4_1347 : Tree :=
  (ask 199 (leaf 7) (leaf 5))

def part4_1348 : Tree :=
  (ask 73 (ask 38 (ask 66 (ask 164 (leaf 7) part4_1347) (ask 101 (leaf 7) (leaf 5))) (ask 143 (leaf 7) (ask 11 (leaf 5) (leaf 3)))) (ask 3 (ask 38 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1349 : Tree :=
  (ask 101 (ask 73 (ask 66 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 5))

def part4_1350 : Tree :=
  (ask 80 (ask 38 (ask 31 (ask 164 (leaf 7) (leaf 5)) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 3))

def part4_1351 : Tree :=
  (ask 10 (ask 31 (ask 3 (ask 199 (leaf 7) (leaf 5)) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (leaf 3))

def part4_1352 : Tree :=
  (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3)))

def part4_1353 : Tree :=
  (ask 54 (ask 69 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 32 (leaf 5) (leaf 3))))

def part4_1354 : Tree :=
  (ask 54 (ask 2 (leaf 5) (ask 32 (leaf 5) (leaf 3))) (leaf 5))

def part4_1355 : Tree :=
  (ask 3 (ask 31 (ask 199 (leaf 7) (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (leaf 2)))

def part4_1356 : Tree :=
  (ask 5 (ask 27 (leaf 5) (ask 37 (leaf 5) (leaf 2))) (ask 15 (ask 25 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1357 : Tree :=
  (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_1358 : Tree :=
  (ask 129 (ask 94 (ask 59 (ask 31 part4_1348 part4_1349) (ask 199 part4_1350 part4_1283)) (ask 59 (ask 164 part4_1351 part4_1352) (ask 39 part4_1353 part4_1354))) (ask 94 (ask 164 (ask 59 part4_1355 part4_1356) (ask 4 part4_1283 (leaf 5))) (ask 54 (ask 84 part4_1357 (leaf 5)) (leaf 5))))

def part4_1359 : Tree :=
  (ask 184 (ask 51 (ask 23 (ask 114 (leaf 7) (leaf 5)) (leaf 5)) (ask 15 (leaf 5) (leaf 3))) (leaf 5))

def part4_1360 : Tree :=
  (ask 22 (leaf 5) (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))))

def part4_1361 : Tree :=
  (ask 27 (leaf 5) (ask 5 (leaf 5) (ask 15 (leaf 5) (leaf 2))))

def part4_1362 : Tree :=
  (ask 10 (leaf 5) (ask 12 (leaf 5) (leaf 2)))

def part4_1363 : Tree :=
  (ask 32 (leaf 5) (ask 47 (leaf 5) (leaf 3)))

def part4_1364 : Tree :=
  (ask 51 (ask 11 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (ask 72 (leaf 5) (ask 100 (leaf 5) (leaf 7)))))

def part4_1365 : Tree :=
  (ask 2 (ask 44 (ask 149 (ask 79 part4_1359 part4_1360) (ask 4 part4_1361 (leaf 5))) (leaf 5)) (ask 170 (leaf 5) (ask 65 (ask 19 part4_1362 (leaf 5)) (ask 37 part4_1363 part4_1364))))

def part4_1366 : Tree :=
  (ask 110 (ask 26 (ask 12 (ask 33 part4_186 (leaf 5)) (leaf 5)) (ask 20 (leaf 5) (leaf 3))) (leaf 3))

def part4_1367 : Tree :=
  (ask 24 (ask 39 (leaf 3) (ask 10 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (ask 25 (leaf 5) (leaf 3))))

def part4_1368 : Tree :=
  (ask 65 (leaf 5) (ask 95 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_1369 : Tree :=
  (ask 50 (leaf 5) (ask 65 (leaf 5) (leaf 3)))

def part4_1370 : Tree :=
  (ask 35 (ask 50 (leaf 5) (leaf 3)) (leaf 3))

def part4_1371 : Tree :=
  (ask 20 (ask 35 (leaf 5) (leaf 3)) (leaf 3))

def part4_1372 : Tree :=
  (ask 35 (leaf 5) (ask 65 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_1373 : Tree :=
  (ask 15 (leaf 5) (ask 25 (leaf 5) (ask 55 (leaf 5) (leaf 2))))

def part4_1374 : Tree :=
  (ask 15 (ask 65 (leaf 5) (ask 95 (leaf 5) (ask 3 (leaf 3) (leaf 2)))) (ask 25 (ask 55 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1375 : Tree :=
  (ask 20 (ask 35 (leaf 5) (ask 50 (leaf 5) (leaf 3))) (ask 35 (ask 50 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1376 : Tree :=
  (ask 33 (ask 8 (ask 23 (leaf 5) (leaf 3)) (leaf 3)) (ask 12 (ask 47 (leaf 5) (ask 3 (leaf 3) (leaf 2))) (ask 26 (leaf 5) (ask 40 (leaf 5) (leaf 7)))))

def part4_1377 : Tree :=
  (ask 5 (ask 54 (ask 159 (ask 19 part4_1366 part4_1367) (ask 35 (leaf 5) part4_1368)) (ask 20 (leaf 5) (ask 35 (leaf 5) part4_1369))) (ask 159 (ask 39 (ask 20 part4_1370 (leaf 3)) (ask 69 part4_1371 part4_1372)) (ask 110 (ask 35 part4_1373 part4_1374) (ask 145 part4_1375 part4_1376))))

def part4_1378 : Tree :=
  (ask 25 (leaf 5) (ask 35 (leaf 5) (leaf 2)))

def part4_1379 : Tree :=
  (ask 25 (ask 35 (leaf 5) (leaf 2)) (leaf 2))

def part4_1380 : Tree :=
  (ask 35 (leaf 5) (ask 65 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1381 : Tree :=
  (ask 66 (ask 1 (leaf 5) (ask 3 (leaf 3) (leaf 2))) (ask 3 (leaf 5) (ask 52 (leaf 5) (ask 150 (leaf 5) (leaf 7)))))

def part4_1382 : Tree :=
  (ask 5 (leaf 5) (ask 35 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1383 : Tree :=
  (ask 3 (ask 13 (leaf 5) (leaf 2)) (leaf 2))

def part4_1384 : Tree :=
  (ask 52 (ask 47 (leaf 5) (ask 1 (leaf 3) (leaf 2))) (ask 66 (ask 11 (leaf 5) (leaf 3)) (ask 150 (leaf 5) (leaf 7))))

def part4_1385 : Tree :=
  (ask 11 (leaf 5) (ask 41 (leaf 5) (ask 3 (leaf 3) (leaf 2))))

def part4_1386 : Tree :=
  (ask 24 (leaf 3) (ask 3 (ask 8 (leaf 5) (leaf 3)) (ask 31 (leaf 5) (ask 52 (leaf 5) (leaf 7)))))

def part4_1387 : Tree :=
  (ask 38 (leaf 5) (ask 87 (ask 2 (leaf 5) (leaf 3)) (ask 73 (leaf 5) (leaf 7))))

def part4_1388 : Tree :=
  (ask 87 (leaf 5) (leaf 7))

def part4_1389 : Tree :=
  (ask 115 (ask 150 (leaf 5) (leaf 7)) (leaf 7))

def part4_1390 : Tree :=
  (ask 122 (ask 52 (leaf 5) (ask 87 (leaf 5) (leaf 7))) (ask 31 (ask 136 (ask 11 (leaf 5) (leaf 3)) (leaf 7)) (ask 38 (ask 73 (leaf 5) (leaf 7)) (ask 52 part4_1388 part4_1389))))

def part4_1391 : Tree :=
  (ask 80 (ask 164 (ask 5 (ask 15 part4_1378 part4_1379) (ask 15 part4_1379 (leaf 2))) (ask 115 (ask 5 (leaf 5) part4_1380) (ask 10 part4_916 part4_1381))) (ask 10 (ask 115 (ask 19 part4_1303 part4_1382) (ask 38 part4_1383 part4_1384)) (ask 66 (ask 136 part4_1385 part4_1386) (ask 3 part4_1387 part4_1390))))

def part4_1392 : Tree :=
  (ask 102 (ask 18 (ask 11 (ask 25 part4_1087 (leaf 5)) (leaf 5)) (ask 12 (leaf 5) (leaf 3))) (leaf 3))

def part4_1393 : Tree :=
  (ask 19 (ask 34 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (ask 17 (leaf 5) (leaf 3))))

def part4_1394 : Tree :=
  (ask 27 (leaf 5) (ask 42 (leaf 5) (leaf 3)))

def part4_1395 : Tree :=
  (ask 2 (ask 12 (leaf 5) (leaf 3)) (leaf 3))

def part4_1396 : Tree :=
  (ask 17 (leaf 5) (ask 47 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1397 : Tree :=
  (ask 42 (leaf 5) (ask 57 (leaf 5) (leaf 3)))

def part4_1398 : Tree :=
  (ask 62 (leaf 5) (ask 92 (leaf 5) (ask 10 (leaf 3) (leaf 2))))

def part4_1399 : Tree :=
  (ask 67 (leaf 5) (leaf 7))

def part4_1400 : Tree :=
  (ask 109 (leaf 3) (ask 25 (ask 5 (leaf 5) (leaf 3)) (ask 11 (leaf 5) (ask 18 (leaf 5) part4_1399))))

def part4_1401 : Tree :=
  (ask 4 (ask 137 (ask 109 (ask 74 part4_1392 part4_1393) (ask 12 (leaf 5) part4_1394)) (ask 19 (ask 34 (leaf 3) part4_1395) (ask 79 part4_1395 part4_1396))) (ask 32 (ask 12 (leaf 5) (ask 27 (leaf 5) part4_1397)) (ask 137 (ask 2 (leaf 5) part4_1398) (ask 102 part4_1129 part4_1400))))

def part4_1402 : Tree :=
  (ask 12 (leaf 5) (ask 22 (leaf 5) (leaf 2)))

def part4_1403 : Tree :=
  (ask 12 (ask 22 (leaf 5) (leaf 2)) (leaf 2))

def part4_1404 : Tree :=
  (ask 18 (leaf 5) (ask 2 (leaf 3) (leaf 2)))

def part4_1405 : Tree :=
  (ask 16 (ask 6 (leaf 5) (leaf 3)) (ask 2 (leaf 5) (ask 65 (leaf 5) (leaf 7))))

def part4_1406 : Tree :=
  (ask 56 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

def part4_1407 : Tree :=
  (ask 16 (ask 6 (leaf 5) (leaf 3)) (ask 2 (leaf 5) (ask 23 (leaf 5) (ask 65 (leaf 5) (leaf 7)))))

def part4_1408 : Tree :=
  (ask 100 (ask 5 (leaf 5) (leaf 3)) (ask 2 (leaf 5) (ask 93 (leaf 5) (leaf 7))))

def part4_1409 : Tree :=
  (ask 2 (leaf 5) (ask 135 (ask 5 (leaf 5) (leaf 3)) (ask 177 (leaf 5) (leaf 7))))

def part4_1410 : Tree :=
  (ask 93 (leaf 5) (leaf 7))

def part4_1411 : Tree :=
  (ask 100 (ask 135 (leaf 5) (leaf 7)) (leaf 7))

def part4_1412 : Tree :=
  (ask 65 (ask 100 (leaf 5) (ask 135 (leaf 5) (leaf 7))) (ask 2 (ask 177 (leaf 5) (leaf 7)) (ask 16 (ask 51 (leaf 5) (leaf 7)) (ask 23 part4_1410 part4_1411))))

def part4_1413 : Tree :=
  (ask 107 (ask 72 (ask 2 (leaf 5) (ask 12 (leaf 5) part4_1326)) (ask 177 (ask 2 part4_1402 part4_1403) (ask 23 part4_1404 part4_1405))) (ask 121 (ask 51 (ask 26 (leaf 5) part4_1406) (ask 79 (leaf 3) part4_1407)) (ask 58 (ask 23 (leaf 5) part4_1408) (ask 72 part4_1409 part4_1412))))

def part4_1414 : Tree :=
  (ask 67 (leaf 5) (leaf 3))

def part4_1415 : Tree :=
  (ask 57 (leaf 5) (ask 5 (leaf 3) (leaf 2)))

def part4_1416 : Tree :=
  (ask 23 (ask 3 (leaf 5) (leaf 3)) (ask 16 (leaf 5) (ask 65 (leaf 5) (ask 72 (leaf 5) (leaf 7)))))

def part4_1417 : Tree :=
  (ask 41 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_1418 : Tree :=
  (ask 58 (ask 3 (leaf 5) (leaf 2)) (ask 51 (leaf 5) (ask 65 (leaf 5) (ask 72 (leaf 5) (leaf 7)))))

def part4_1419 : Tree :=
  (ask 22 (leaf 5) (ask 52 (leaf 5) (leaf 3)))

def part4_1420 : Tree :=
  (ask 58 (ask 3 (leaf 5) (leaf 2)) (ask 65 (leaf 5) (ask 142 (leaf 5) (leaf 7))))

def part4_1421 : Tree :=
  (ask 58 (leaf 5) (ask 65 (ask 10 (leaf 5) (leaf 3)) (ask 93 (leaf 5) (leaf 7))))

def part4_1422 : Tree :=
  (ask 135 (leaf 5) (leaf 7))

def part4_1423 : Tree :=
  (ask 142 (ask 177 (leaf 5) (leaf 7)) (leaf 7))

def part4_1424 : Tree :=
  (ask 65 (ask 100 (leaf 5) (ask 135 (leaf 5) (leaf 7))) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 58 (ask 93 (leaf 5) (leaf 7)) (ask 100 part4_1422 part4_1423))))

def part4_1425 : Tree :=
  (ask 107 (ask 177 (ask 22 (leaf 5) (ask 52 (leaf 5) part4_1414)) (ask 142 (ask 27 (leaf 5) part4_1415) (ask 44 (leaf 3) part4_1416))) (ask 16 (ask 121 (ask 11 (leaf 5) part4_1417) (ask 44 (leaf 2) part4_1418)) (ask 72 (ask 177 part4_1419 part4_1420) (ask 23 part4_1421 part4_1424))))

def part4_1426 : Tree :=
  (ask 1 (leaf 5) (ask 11 (leaf 5) (leaf 2)))

def part4_1427 : Tree :=
  (ask 51 (ask 11 (leaf 5) (leaf 3)) (ask 58 (ask 8 (leaf 5) (leaf 3)) (ask 65 (leaf 5) (leaf 7))))

def part4_1428 : Tree :=
  (ask 3 (leaf 5) (ask 18 (leaf 5) (leaf 3)))

def part4_1429 : Tree :=
  (ask 79 (leaf 3) (ask 100 (ask 5 (leaf 5) (leaf 3)) (ask 51 (leaf 5) (ask 93 (leaf 5) (leaf 7)))))

def part4_1430 : Tree :=
  (ask 65 (leaf 5) (ask 121 (ask 11 (leaf 5) (leaf 3)) (ask 135 (leaf 5) (leaf 7))))

def part4_1431 : Tree :=
  (ask 86 (ask 121 (leaf 5) (leaf 7)) (leaf 7))

def part4_1432 : Tree :=
  (ask 51 (ask 86 (leaf 5) (ask 121 (leaf 5) (leaf 7))) (ask 23 (ask 93 (leaf 5) (leaf 7)) (ask 65 (ask 135 (leaf 5) (leaf 7)) (ask 72 part4_1007 part4_1431))))

def part4_1433 : Tree :=
  (ask 128 (leaf 5) (ask 135 (ask 5 (leaf 5) (leaf 3)) (ask 163 (leaf 5) (leaf 7))))

def part4_1434 : Tree :=
  (ask 163 (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))) (ask 114 (leaf 3) (ask 135 (ask 10 (leaf 5) (leaf 3)) (ask 23 (leaf 5) (leaf 7)))))

def part4_1435 : Tree :=
  (ask 72 (ask 107 (leaf 5) (leaf 7)) (leaf 7))

def part4_1436 : Tree :=
  (ask 100 (ask 65 (leaf 5) (ask 135 (leaf 5) (leaf 7))) (ask 51 (ask 156 (ask 1 (leaf 5) (leaf 3)) (ask 23 (leaf 2) (leaf 7))) (ask 23 (ask 128 (leaf 5) (leaf 7)) (ask 65 part4_1422 part4_1435))))

def part4_1437 : Tree :=
  (ask 135 (leaf 5) (ask 170 (leaf 5) (ask 205 (leaf 5) (leaf 7))))

def part4_1438 : Tree :=
  (ask 135 (ask 170 (leaf 5) (leaf 7)) (leaf 7))

def part4_1439 : Tree :=
  (ask 205 (ask 135 (leaf 5) (ask 170 (leaf 5) (leaf 7))) (ask 23 (ask 128 (ask 13 (leaf 5) (leaf 3)) (leaf 7)) (ask 51 (ask 86 (leaf 5) (leaf 7)) (ask 72 part4_1007 part4_1438))))

def part4_1440 : Tree :=
  (ask 121 (leaf 5) (leaf 7))

def part4_1441 : Tree :=
  (ask 72 (ask 107 (leaf 5) (leaf 7)) (ask 100 (ask 135 (leaf 5) (leaf 7)) (leaf 7)))

def part4_1442 : Tree :=
  (ask 29 (ask 51 (ask 64 (leaf 7) (ask 99 (leaf 7) (leaf 5))) (leaf 7)) (ask 86 (ask 51 (leaf 5) (ask 121 (leaf 5) (leaf 7))) (ask 58 (ask 163 part4_286 (leaf 7)) (ask 51 part4_1440 part4_1441))))

def part4_1443 : Tree :=
  (ask 22 (leaf 5) (leaf 3))

def part4_1444 : Tree :=
  (ask 58 (leaf 5) (leaf 7))

def part4_1445 : Tree :=
  (ask 128 (leaf 5) (leaf 7))

def part4_1446 : Tree :=
  (ask 72 (leaf 5) (leaf 7))

def part4_1447 : Tree :=
  (ask 58 (ask 128 (leaf 5) (leaf 7)) (leaf 7))

def part4_1448 : Tree :=
  (ask 142 (leaf 5) (ask 177 (leaf 5) (leaf 7)))

def part4_1449 : Tree :=
  (ask 170 (leaf 5) (leaf 7))

def part4_1450 : Tree :=
  (ask 11 (ask 51 (ask 86 (leaf 5) (leaf 7)) (leaf 7)) (ask 18 (ask 23 (ask 58 (leaf 5) (leaf 7)) (leaf 7)) (ask 100 (ask 135 part4_1449 (leaf 7)) (ask 107 part4_1423 (leaf 7)))))

def part4_1451 : Tree :=
  (ask 15 (ask 100 (ask 135 (leaf 5) (ask 170 (leaf 5) (leaf 7))) (ask 72 (ask 177 part4_1443 (leaf 7)) (ask 23 part4_1444 part4_1438))) (ask 8 (ask 23 (ask 58 (leaf 5) part4_1445) (ask 22 part4_1446 part4_1447)) (ask 72 (ask 107 part4_1448 part4_1423) (ask 4 (leaf 7) part4_1450))))

def part4_1452 : Tree :=
  (ask 16 (ask 156 (ask 191 (leaf 5) (ask 86 part4_1426 part4_1427)) (ask 58 (ask 23 part4_1428 part4_1429) (ask 100 part4_1430 part4_1432))) (ask 93 (ask 58 (ask 23 (leaf 5) part4_1433) (ask 198 part4_1434 part4_1436)) (ask 65 (ask 100 part4_1437 part4_1439) (ask 1 part4_1442 part4_1451))))

def part4_1453 : Tree :=
  (ask 9 (ask 114 (ask 2 (ask 23 part4_1279 part4_1293) (ask 65 part4_1307 part4_1313)) (ask 39 (ask 144 part4_1323 part4_1332) (ask 25 part4_1336 part4_1346))) (ask 30 (ask 17 (ask 24 part4_1358 part4_1365) (ask 45 part4_1377 part4_1391)) (ask 37 (ask 142 part4_1401 part4_1413) (ask 2 part4_1425 part4_1452))))

def part4_1454 : Tree :=
  (ask 19 (ask 26 (ask 33 (leaf 7) (ask 68 (leaf 7) part4_226)) (ask 66 (leaf 7) (ask 61 (leaf 7) part4_10))) (ask 64 (leaf 7) (ask 99 (leaf 7) (ask 54 (leaf 7) (leaf 5)))))

def part4_1455 : Tree :=
  (ask 57 (leaf 7) (ask 92 (leaf 7) (ask 127 (leaf 7) (leaf 5))))

def part4_1456 : Tree :=
  (ask 155 (leaf 7) (leaf 5))

def part4_1457 : Tree :=
  (ask 59 (ask 15 (ask 5 (ask 12 part4_1454 part4_1455) (leaf 7)) (ask 85 (leaf 7) (ask 120 (leaf 7) part4_1456))) (ask 94 (ask 64 (leaf 7) (ask 99 (leaf 7) part4_58)) (ask 129 (ask 164 (leaf 7) part4_1347) (ask 164 part4_1347 (leaf 5)))))

def part4_1458 : Tree :=
  (ask 122 (ask 59 (ask 57 (leaf 7) (ask 92 (leaf 7) part4_168)) (ask 94 (leaf 7) (ask 129 (leaf 7) (leaf 5)))) (ask 157 (ask 192 (leaf 7) (ask 57 (leaf 7) (leaf 5))) (ask 192 (ask 57 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1459 : Tree :=
  (ask 52 (ask 64 (ask 66 (leaf 7) (ask 101 (leaf 7) part4_1085)) (ask 99 (leaf 7) (ask 134 (leaf 7) (leaf 5)))) (ask 122 (leaf 7) (ask 157 (leaf 7) (leaf 5))))

def part4_1460 : Tree :=
  (ask 106 (ask 141 (leaf 7) (ask 176 (leaf 7) (leaf 5))) (ask 141 (ask 176 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1461 : Tree :=
  (ask 6 (ask 20 (ask 27 (ask 34 (leaf 7) part4_772) (ask 62 (leaf 7) part4_773)) (ask 15 (leaf 7) (ask 55 (leaf 7) (leaf 5)))) (ask 36 (leaf 7) (ask 71 (leaf 7) (leaf 5))))

def part4_1462 : Tree :=
  (ask 80 (leaf 7) (ask 185 (leaf 7) (ask 2 (leaf 5) (leaf 3))))

def part4_1463 : Tree :=
  (ask 85 (ask 120 (leaf 7) (leaf 5)) (leaf 5))

def part4_1464 : Tree :=
  (ask 178 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

def part4_1465 : Tree :=
  (ask 183 (leaf 7) (leaf 5))

def part4_1466 : Tree :=
  (ask 43 (ask 50 (ask 36 (ask 52 part4_1457 part4_1458) (ask 71 part4_1459 part4_1460)) (ask 155 (ask 13 part4_1461 (leaf 7)) (ask 15 part4_1462 part4_1463))) (ask 148 (ask 15 (ask 5 part4_1046 (leaf 7)) (ask 50 (leaf 7) part4_1114)) (ask 113 (ask 73 (leaf 7) part4_1464) (ask 78 part4_1465 (leaf 5)))))

def part4_1467 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 43 (leaf 7) part4_34) (ask 61 (leaf 7) part4_10)) (ask 64 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))))

def part4_1468 : Tree :=
  (ask 155 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_1469 : Tree :=
  (ask 134 (leaf 7) (ask 44 (leaf 7) (ask 5 (leaf 5) (leaf 3))))

def part4_1470 : Tree :=
  (ask 9 (ask 99 (leaf 7) (leaf 5)) (leaf 5))

def part4_1471 : Tree :=
  (ask 134 (leaf 7) (ask 164 (leaf 7) (ask 5 (leaf 5) (leaf 3))))

def part4_1472 : Tree :=
  (ask 50 (ask 71 (leaf 7) (leaf 3)) (leaf 3))

def part4_1473 : Tree :=
  (ask 59 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_1474 : Tree :=
  (ask 94 (ask 59 (ask 50 (ask 5 part4_1467 (leaf 7)) (ask 80 (leaf 7) part4_1468)) (ask 2 (ask 64 part4_1469 part4_1470) (ask 92 part4_1471 part4_1472))) (ask 64 (ask 169 (ask 134 (leaf 7) part4_1473) (ask 99 part4_58 (leaf 5))) (ask 99 (ask 134 part4_755 (leaf 5)) (leaf 5))))

def part4_1475 : Tree :=
  (ask 6 (ask 20 (ask 27 (ask 29 (leaf 7) part4_1012) (ask 62 (leaf 7) part4_773)) (ask 15 (leaf 7) (ask 55 (leaf 7) (leaf 5)))) (ask 36 (leaf 7) (ask 71 (leaf 7) (leaf 5))))

def part4_1476 : Tree :=
  (ask 73 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

def part4_1477 : Tree :=
  (ask 197 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_1478 : Tree :=
  (ask 199 (leaf 7) (ask 13 (leaf 5) (leaf 3)))

def part4_1479 : Tree :=
  (ask 64 (ask 92 (ask 43 (ask 13 part4_1475 (leaf 7)) (ask 148 (leaf 7) part4_1476)) (ask 52 (ask 122 (leaf 7) part4_1477) (ask 57 part4_168 (leaf 5)))) (ask 52 (ask 59 (ask 94 (leaf 7) part4_1478) (ask 94 part4_781 (leaf 5))) (ask 73 (ask 94 part4_790 part4_404) (leaf 3))))

def part4_1480 : Tree :=
  (ask 122 (ask 52 (ask 29 (ask 57 (leaf 7) part4_29) (ask 59 (leaf 7) (leaf 5))) (ask 57 (ask 127 (leaf 7) part4_360) (leaf 5))) (ask 57 (ask 92 (ask 127 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_1481 : Tree :=
  (ask 79 (leaf 7) (ask 114 (leaf 7) (leaf 5)))

def part4_1482 : Tree :=
  (ask 13 (ask 20 (ask 27 (ask 9 (leaf 7) part4_1481) (ask 62 (leaf 7) part4_773)) (ask 30 (leaf 7) (ask 55 (leaf 7) (leaf 5)))) (ask 58 (leaf 7) (ask 93 (leaf 7) (leaf 5))))

def part4_1483 : Tree :=
  (ask 136 (leaf 7) (ask 4 (leaf 5) (leaf 3)))

def part4_1484 : Tree :=
  (ask 149 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_1485 : Tree :=
  (ask 143 (leaf 7) (ask 5 (leaf 5) (leaf 3)))

def part4_1486 : Tree :=
  (ask 143 (leaf 7) (leaf 5))

def part4_1487 : Tree :=
  (ask 23 (ask 44 (ask 16 (ask 6 part4_1482 (leaf 7)) (ask 121 (leaf 7) part4_1483)) (ask 94 (ask 59 (leaf 7) part4_1484) (ask 9 part4_55 (leaf 5)))) (ask 59 (ask 73 (ask 38 (leaf 7) part4_1485) (ask 38 part4_1486 (leaf 5))) (ask 80 (ask 38 part4_196 part4_314) (leaf 3))))

def part4_1488 : Tree :=
  (ask 14 (leaf 5) (leaf 3))

def part4_1489 : Tree :=
  (ask 73 (ask 178 (ask 23 (ask 9 (leaf 7) part4_594) (ask 38 (leaf 7) part4_1488)) (ask 23 (ask 58 (leaf 7) (leaf 5)) (leaf 5))) (ask 23 (ask 58 (ask 93 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)))

def part4_1490 : Tree :=
  (ask 73 (leaf 7) (ask 108 (leaf 7) (leaf 5)))

def part4_1491 : Tree :=
  (ask 143 (ask 157 (leaf 7) (leaf 5)) (leaf 3))

def part4_1492 : Tree :=
  (ask 157 (leaf 7) (leaf 5))

def part4_1493 : Tree :=
  (ask 122 (ask 108 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3)))

def part4_1494 : Tree :=
  (ask 52 (ask 59 (leaf 7) (leaf 5)) (leaf 5))

def part4_1495 : Tree :=
  (ask 79 (ask 38 (ask 52 (ask 122 part4_1490 part4_1491) (ask 122 part4_1492 (leaf 5))) (ask 73 (ask 59 part4_1493 (leaf 3)) (ask 11 (leaf 5) part4_1068))) (ask 16 (ask 100 (ask 38 part4_1494 part4_314) (leaf 7)) (leaf 7)))

def part4_1496 : Tree :=
  (ask 20 (leaf 5) (ask 4 (leaf 3) (leaf 2)))

def part4_1497 : Tree :=
  (ask 59 (ask 185 (ask 79 (ask 38 part4_335 part4_1496) (leaf 7)) (ask 38 (ask 101 (leaf 7) (leaf 3)) (leaf 3))) (ask 38 (ask 101 (ask 122 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_1498 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 18 (leaf 7) part4_660) (ask 61 (leaf 7) part4_10)) (ask 39 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 67 (leaf 7) (ask 102 (leaf 7) (leaf 5))))

def part4_1499 : Tree :=
  (ask 193 (leaf 7) (ask 73 (leaf 7) (ask 16 (leaf 5) (leaf 3))))

def part4_1500 : Tree :=
  (ask 18 (ask 123 (leaf 7) (leaf 5)) (leaf 5))

def part4_1501 : Tree :=
  (ask 38 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_1502 : Tree :=
  (ask 27 (leaf 7) (ask 62 (leaf 7) (leaf 5)))

def part4_1503 : Tree :=
  (ask 94 (leaf 7) (ask 22 (leaf 5) (leaf 3)))

def part4_1504 : Tree :=
  (ask 69 (leaf 7) (leaf 5))

def part4_1505 : Tree :=
  (ask 73 (ask 59 (leaf 7) (leaf 5)) (ask 22 (leaf 5) (leaf 3)))

def part4_1506 : Tree :=
  (ask 94 (leaf 7) (leaf 3))

def part4_1507 : Tree :=
  (ask 4 (ask 32 (ask 88 (ask 5 part4_1498 (leaf 7)) (ask 53 part4_1499 part4_1500)) (ask 52 (ask 53 part4_494 part4_1501) (ask 67 part4_439 (leaf 5)))) (ask 13 (ask 59 (ask 34 part4_1502 part4_1503) (ask 34 part4_1504 (leaf 5))) (ask 52 (ask 41 part4_1505 (leaf 7)) (ask 73 part4_1506 (leaf 3)))))

def part4_1508 : Tree :=
  (ask 52 (ask 66 (leaf 7) (ask 101 (leaf 7) (leaf 5))) (ask 122 (leaf 7) (leaf 5)))

def part4_1509 : Tree :=
  (ask 13 (leaf 3) (leaf 2))

def part4_1510 : Tree :=
  (ask 101 (leaf 7) (ask 2 (leaf 5) (leaf 3)))

def part4_1511 : Tree :=
  (ask 52 (leaf 7) (leaf 3))

def part4_1512 : Tree :=
  (ask 130 (ask 206 (ask 59 (ask 38 part4_1508 part4_728) (ask 101 part4_196 part4_1509)) (ask 66 (ask 38 part4_1510 (leaf 3)) (ask 5 (leaf 5) part4_391))) (ask 18 (ask 39 (ask 101 part4_1511 part4_391) (leaf 7)) (leaf 7)))

def part4_1513 : Tree :=
  (ask 50 (ask 52 (ask 38 (ask 59 part4_185 part4_196) (ask 73 (leaf 7) (leaf 5))) (ask 157 (leaf 7) (ask 4 (leaf 5) (leaf 3)))) (ask 38 (leaf 7) (ask 59 (leaf 7) (ask 80 (leaf 7) (leaf 3)))))

def part4_1514 : Tree :=
  (ask 45 (leaf 7) (ask 80 (leaf 7) (ask 115 (leaf 7) (ask 150 (leaf 7) (leaf 5)))))

def part4_1515 : Tree :=
  (ask 18 (ask 32 (ask 46 (leaf 7) (ask 81 (leaf 7) (leaf 5))) (ask 67 (leaf 7) (leaf 5))) (ask 53 (leaf 7) (leaf 5)))

def part4_1516 : Tree :=
  (ask 109 (leaf 7) (ask 13 (leaf 5) (leaf 3)))

def part4_1517 : Tree :=
  (ask 73 (leaf 7) (leaf 3))

def part4_1518 : Tree :=
  (ask 73 (ask 66 (leaf 7) (leaf 5)) (leaf 3))

def part4_1519 : Tree :=
  (ask 50 (ask 11 (ask 25 (ask 4 part4_1515 part4_1516) (ask 52 part4_1517 (leaf 3))) (ask 206 (ask 32 part4_1518 (leaf 7)) (ask 66 part4_753 (leaf 5)))) (ask 8 (ask 29 (ask 52 part4_330 (leaf 3)) (leaf 7)) (leaf 7)))

def part4_1520 : Tree :=
  (ask 52 (ask 73 (ask 29 (ask 94 part4_330 (leaf 3)) (leaf 7)) (ask 94 (ask 157 (leaf 7) (leaf 3)) (leaf 3))) (ask 73 (ask 94 (ask 157 (leaf 7) (leaf 3)) (leaf 3)) (leaf 3)))

def part4_1521 : Tree :=
  (ask 36 (ask 52 (ask 206 (ask 73 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 3))) (leaf 3)) (ask 22 (ask 171 (ask 206 (leaf 7) (leaf 5)) (leaf 5)) (ask 78 (ask 99 part4_360 (leaf 7)) (leaf 7))))

def part4_1522 : Tree :=
  (ask 171 (ask 85 (leaf 5) (ask 15 (ask 4 (leaf 5) (leaf 3)) (leaf 7))) (leaf 5))

def part4_1523 : Tree :=
  (ask 1 (ask 8 (ask 22 (ask 29 part4_1466 part4_1474) (ask 192 part4_1479 part4_1480)) (ask 2 (ask 108 part4_1487 part4_1489) (ask 80 part4_1495 part4_1497))) (ask 136 (ask 120 (ask 11 part4_1507 part4_1512) (ask 15 part4_1513 part4_1514)) (ask 101 (ask 115 part4_1519 part4_1520) (ask 66 part4_1521 part4_1522))))

def part4_1524 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 39 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 32 (leaf 7) (ask 67 (leaf 7) (leaf 5))))

def part4_1525 : Tree :=
  (ask 11 (ask 18 (ask 25 (ask 5 part4_1524 (leaf 7)) (ask 60 (leaf 7) part4_495)) (ask 38 (ask 73 (leaf 7) part4_84) (ask 53 part4_452 (leaf 5)))) (ask 66 (ask 38 (ask 101 (leaf 7) part4_1085) (ask 143 (leaf 7) part4_1068)) (ask 101 (ask 136 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1526 : Tree :=
  (ask 94 (leaf 7) (ask 199 (leaf 7) (leaf 5)))

def part4_1527 : Tree :=
  (ask 101 (leaf 7) (leaf 5))

def part4_1528 : Tree :=
  (ask 6 (leaf 5) (leaf 2))

def part4_1529 : Tree :=
  (ask 95 (ask 164 (ask 73 (ask 66 part4_1526 part4_1527) (ask 178 (leaf 7) part4_472)) (ask 199 (ask 94 (leaf 7) part4_1528) (leaf 5))) (ask 94 (leaf 7) (ask 164 (leaf 7) (ask 199 (leaf 7) (leaf 5)))))

def part4_1530 : Tree :=
  (ask 157 (leaf 7) (ask 192 (leaf 7) (leaf 5)))

def part4_1531 : Tree :=
  (ask 115 (ask 94 (ask 38 (ask 66 part4_1530 part4_1527) (ask 73 (leaf 7) (leaf 5))) (ask 136 (ask 164 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2)))) (ask 73 (ask 94 (leaf 7) (leaf 3)) (leaf 3)))

def part4_1532 : Tree :=
  (ask 157 (ask 38 (ask 192 (leaf 7) (ask 4 (leaf 5) (leaf 2))) (leaf 2)) (ask 40 (leaf 5) (ask 4 (leaf 5) (ask 2 (leaf 3) (leaf 2)))))

def part4_1533 : Tree :=
  (ask 94 (ask 23 (ask 9 (ask 16 (leaf 7) part4_592) (ask 44 (leaf 7) (leaf 5))) (ask 38 (leaf 7) (ask 11 (leaf 5) (leaf 3)))) (ask 9 (ask 44 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1534 : Tree :=
  (ask 101 (ask 163 (ask 122 (ask 94 (leaf 7) (leaf 5)) (ask 8 (leaf 5) part4_310)) (leaf 7)) (ask 38 (ask 80 (leaf 7) (leaf 3)) (leaf 3)))

def part4_1535 : Tree :=
  (ask 164 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (ask 5 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_1536 : Tree :=
  (ask 9 (ask 25 (leaf 5) (ask 1 (leaf 5) (leaf 3))) (leaf 5))

def part4_1537 : Tree :=
  (ask 66 (ask 38 (ask 52 (ask 199 (leaf 7) part4_1041) (ask 122 (leaf 7) (leaf 5))) (ask 73 (leaf 7) (leaf 5))) (ask 171 (leaf 7) (ask 9 (leaf 5) (leaf 3))))

def part4_1538 : Tree :=
  (ask 199 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (ask 25 (leaf 5) (ask 1 (leaf 5) (leaf 3))))

def part4_1539 : Tree :=
  (ask 94 (ask 1 (ask 29 (leaf 7) (leaf 5)) (leaf 7)) (ask 20 (leaf 5) (ask 2 (leaf 5) (leaf 2))))

def part4_1540 : Tree :=
  (ask 129 (ask 59 (ask 52 (ask 4 part4_1525 part4_1529) (ask 122 part4_1531 part4_1532)) (ask 199 (ask 2 part4_1533 part4_1534) (ask 94 part4_1535 part4_1536))) (ask 59 (ask 164 (ask 94 part4_1537 part4_1538) (ask 199 part4_1539 (leaf 5))) (ask 94 (ask 199 part4_1535 (leaf 5)) (leaf 5))))

def part4_1541 : Tree :=
  (ask 12 (ask 19 (ask 26 (ask 33 (leaf 7) part4_37) (ask 61 (leaf 7) part4_10)) (ask 39 (leaf 7) (ask 54 (leaf 7) (leaf 5)))) (ask 32 (leaf 7) (ask 102 (leaf 7) (leaf 5))))

def part4_1542 : Tree :=
  (ask 88 (leaf 7) (ask 123 (leaf 7) (leaf 5)))

def part4_1543 : Tree :=
  (ask 88 (ask 123 (leaf 7) (leaf 5)) (leaf 5))

def part4_1544 : Tree :=
  (ask 32 (leaf 7) (ask 102 (leaf 7) (leaf 5)))

def part4_1545 : Tree :=
  (ask 73 (leaf 7) (ask 22 (leaf 5) (leaf 3)))

def part4_1546 : Tree :=
  (ask 66 (leaf 7) (ask 206 (leaf 7) (leaf 5)))

def part4_1547 : Tree :=
  (ask 11 (ask 67 (ask 18 (ask 5 part4_1541 (leaf 7)) (ask 53 part4_1542 part4_1543)) (ask 122 (ask 88 part4_1544 part4_1545) (ask 32 part4_439 (leaf 5)))) (ask 136 (ask 38 (ask 52 part4_1546 part4_790) (ask 143 (leaf 7) part4_391)) (ask 66 (ask 206 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1548 : Tree :=
  (ask 21 (ask 42 (ask 49 (leaf 7) (ask 84 (leaf 7) (leaf 5))) (ask 77 (leaf 7) (leaf 5))) (ask 56 (leaf 7) (leaf 5)))

def part4_1549 : Tree :=
  (ask 133 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

def part4_1550 : Tree :=
  (ask 56 (ask 13 (leaf 5) (leaf 3)) (leaf 7))

def part4_1551 : Tree :=
  (ask 2 (leaf 3) (leaf 2))

def part4_1552 : Tree :=
  (ask 200 (ask 14 (ask 70 (ask 28 part4_1548 part4_1549) (ask 52 part4_1517 (leaf 3))) (ask 59 (ask 94 (leaf 7) part4_1550) (ask 24 part4_196 (leaf 5)))) (ask 94 (leaf 7) (ask 11 (ask 52 part4_50 part4_1551) (leaf 7))))

def part4_1553 : Tree :=
  (ask 136 (leaf 7) (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)))

def part4_1554 : Tree :=
  (ask 206 (ask 52 (ask 24 (ask 38 part4_1553 part4_728) (ask 59 (leaf 7) (leaf 5))) (ask 157 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 136 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1555 : Tree :=
  (ask 136 (ask 206 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)) (leaf 5))

def part4_1556 : Tree :=
  (ask 136 (leaf 7) (ask 171 (leaf 7) (leaf 5)))

def part4_1557 : Tree :=
  (ask 94 (ask 66 (ask 73 (ask 24 part4_1556 part4_781) (ask 178 (leaf 7) part4_472)) (ask 136 (ask 171 (leaf 7) (leaf 5)) (leaf 5))) (ask 24 (ask 73 (ask 136 part4_781 part4_59) (leaf 3)) (ask 22 (leaf 5) (ask 13 (leaf 5) (leaf 3)))))

def part4_1558 : Tree :=
  (ask 73 (ask 178 (ask 94 (ask 66 part4_790 (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (leaf 3)) (leaf 3))

def part4_1559 : Tree :=
  (ask 164 (ask 52 (ask 94 (ask 66 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (leaf 3)) (ask 25 (leaf 5) (ask 13 (leaf 5) (leaf 3))))

def part4_1560 : Tree :=
  (ask 25 (leaf 5) (ask 40 (leaf 5) (ask 13 (leaf 5) (leaf 3))))

def part4_1561 : Tree :=
  (ask 66 (leaf 7) (ask 136 (leaf 7) (leaf 5)))

def part4_1562 : Tree :=
  (ask 206 (ask 73 (ask 24 (ask 45 part4_1561 part4_1083) (ask 59 (leaf 7) (leaf 5))) (ask 178 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 66 (ask 136 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1563 : Tree :=
  (ask 59 (ask 73 (ask 136 (ask 24 (leaf 7) (leaf 5)) (ask 25 (leaf 5) (leaf 3))) (leaf 3)) (ask 22 (leaf 5) (ask 13 (leaf 5) (leaf 3))))

def part4_1564 : Tree :=
  (ask 73 (ask 94 (ask 66 (leaf 7) (leaf 5)) (ask 22 (leaf 5) (leaf 3))) (ask 5 (leaf 3) (ask 11 (leaf 3) (leaf 2))))

def part4_1565 : Tree :=
  (ask 94 (ask 136 (ask 122 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1566 : Tree :=
  (ask 115 (ask 199 (ask 171 (ask 4 part4_1547 part4_1552) (ask 66 part4_1554 part4_1555)) (ask 59 (ask 52 part4_1557 part4_1558) (ask 24 part4_1559 part4_1560))) (ask 52 (ask 157 (ask 94 part4_1562 part4_1563) (ask 178 part4_1564 (leaf 3))) (ask 73 (ask 178 part4_1565 (leaf 3)) (leaf 3))))

def part4_1567 : Tree :=
  (ask 66 (ask 38 (ask 52 (ask 24 part4_1553 part4_364) (ask 157 (leaf 7) part4_472)) (ask 143 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 136 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (leaf 5)))

def part4_1568 : Tree :=
  (ask 59 (ask 52 (ask 136 (ask 24 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (leaf 3)) (ask 25 (leaf 5) (ask 13 (leaf 5) (leaf 3))))

def part4_1569 : Tree :=
  (ask 178 (ask 199 (ask 66 (leaf 7) (leaf 5)) (ask 25 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1570 : Tree :=
  (ask 21 (ask 28 (ask 14 (ask 76 (leaf 7) part4_360) (ask 2 (leaf 5) (leaf 3))) (leaf 3)) (ask 70 (leaf 5) (ask 34 (ask 66 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3)))))

def part4_1571 : Tree :=
  (ask 21 (leaf 3) (ask 2 (ask 5 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1572 : Tree :=
  (ask 20 (ask 25 (leaf 5) (ask 13 (leaf 5) (leaf 3))) (ask 38 (ask 136 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (leaf 3)))

def part4_1573 : Tree :=
  (ask 21 (ask 5 (leaf 5) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_1574 : Tree :=
  (ask 143 (ask 199 (ask 2 (ask 16 (leaf 7) (leaf 5)) (leaf 7)) (ask 37 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (leaf 2))

def part4_1575 : Tree :=
  (ask 21 (ask 13 (ask 22 (leaf 5) (leaf 3)) (leaf 3)) (ask 25 (leaf 5) (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2)))))

def part4_1576 : Tree :=
  (ask 21 (ask 36 (leaf 3) (ask 2 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 23 (leaf 5) (ask 9 (leaf 3) (leaf 2)))))

def part4_1577 : Tree :=
  (ask 25 (leaf 5) (ask 13 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1578 : Tree :=
  (ask 171 (ask 206 (ask 115 (ask 94 part4_1567 part4_1568) (ask 52 part4_1569 (leaf 3))) (ask 6 (ask 20 part4_1570 part4_1571) (ask 66 part4_1572 part4_1573))) (ask 66 (ask 206 (ask 136 part4_1574 part4_1575) (ask 6 part4_1576 part4_1573)) (ask 6 (ask 36 part4_1577 (leaf 5)) (leaf 5))))

def part4_1579 : Tree :=
  (ask 79 (ask 114 (leaf 7) (leaf 5)) (leaf 5))

def part4_1580 : Tree :=
  (ask 164 (leaf 7) (ask 8 (leaf 5) (leaf 3)))

def part4_1581 : Tree :=
  (ask 16 (ask 23 (ask 9 (ask 5 part4_1028 (leaf 7)) (ask 44 part4_1481 part4_1579)) (ask 73 (ask 44 part4_39 part4_1580) (ask 58 part4_52 (leaf 5)))) (ask 101 (ask 73 (ask 24 part4_1561 part4_196) (ask 178 (leaf 7) part4_472)) (ask 66 (ask 136 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1582 : Tree :=
  (ask 1 (ask 29 (ask 57 (leaf 7) (ask 92 (leaf 7) (leaf 5))) (ask 64 (leaf 7) (leaf 5))) (ask 36 (leaf 7) (leaf 5)))

def part4_1583 : Tree :=
  (ask 38 (leaf 7) (ask 11 (leaf 5) (leaf 3)))

def part4_1584 : Tree :=
  (ask 29 (leaf 7) (leaf 3))

def part4_1585 : Tree :=
  (ask 1 (ask 8 (leaf 5) (leaf 3)) (leaf 7))

def part4_1586 : Tree :=
  (ask 1 (leaf 5) (leaf 7))

def part4_1587 : Tree :=
  (ask 100 (ask 22 (ask 80 (ask 8 part4_1582 part4_1583) (ask 8 part4_1584 (leaf 3))) (ask 157 (ask 122 (leaf 7) part4_1585) (ask 122 part4_1586 (leaf 5)))) (ask 122 (leaf 7) (ask 16 (ask 58 part4_1488 (leaf 7)) (leaf 7))))

def part4_1588 : Tree :=
  (ask 1 (ask 22 (leaf 7) (ask 4 (ask 32 (leaf 7) (leaf 5)) (leaf 7))) (leaf 7))

def part4_1589 : Tree :=
  (ask 122 (ask 24 (ask 38 (ask 66 part4_1588 part4_1527) (ask 73 (leaf 7) (leaf 5))) (ask 94 (leaf 7) (leaf 5))) (ask 8 (ask 22 (ask 57 (leaf 7) (leaf 5)) (leaf 5)) (ask 36 (ask 14 (leaf 5) (leaf 3)) (leaf 7))))

def part4_1590 : Tree :=
  (ask 122 (ask 1 (ask 22 (ask 57 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (leaf 7))) (leaf 5))

def part4_1591 : Tree :=
  (ask 122 (leaf 7) (ask 157 (leaf 7) (leaf 5)))

def part4_1592 : Tree :=
  (ask 192 (ask 73 (ask 101 (ask 24 part4_1591 part4_196) (ask 206 (leaf 7) part4_391)) (ask 157 (ask 38 (leaf 7) (leaf 5)) (ask 5 (leaf 3) (leaf 2)))) (ask 122 (ask 157 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1593 : Tree :=
  (ask 101 (ask 73 (ask 157 (ask 171 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 3)) (ask 25 (leaf 5) (ask 4 (leaf 5) (leaf 3))))

def part4_1594 : Tree :=
  (ask 171 (ask 136 (ask 122 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (leaf 5))

def part4_1595 : Tree :=
  (ask 122 (ask 24 (ask 31 (ask 94 part4_1530 part4_781) (ask 66 (leaf 7) (leaf 5))) (ask 94 (ask 129 (leaf 7) (leaf 5)) (leaf 5))) (ask 157 (ask 164 (ask 192 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 5)))

def part4_1596 : Tree :=
  (ask 31 (ask 38 (ask 122 (ask 24 part4_330 (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 3)) (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))))

def part4_1597 : Tree :=
  (ask 38 (ask 101 (ask 24 (ask 122 (leaf 7) (leaf 5)) (leaf 5)) (ask 23 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (ask 5 (ask 20 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1598 : Tree :=
  (ask 143 (ask 31 (ask 122 (ask 94 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (ask 13 (leaf 5) (leaf 3))) (ask 9 (leaf 3) (ask 15 (leaf 3) (leaf 2))))

def part4_1599 : Tree :=
  (ask 15 (ask 5 (leaf 5) (ask 23 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 13 (ask 5 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1600 : Tree :=
  (ask 35 (leaf 5) (ask 23 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1601 : Tree :=
  (ask 59 (ask 31 (ask 192 (ask 2 part4_1581 part4_1587) (ask 157 part4_1589 part4_1590)) (ask 66 (ask 136 part4_1592 part4_1593) (ask 101 part4_1594 (leaf 5)))) (ask 199 (ask 143 (ask 101 part4_1595 part4_1596) (ask 80 part4_1597 (leaf 3))) (ask 24 (ask 129 part4_1598 part4_1599) (ask 5 (leaf 5) part4_1600))))

def part4_1602 : Tree :=
  (ask 89 (ask 26 (ask 12 (ask 19 part4_8 part4_194) (ask 47 (leaf 7) (leaf 5))) (ask 61 (ask 96 (leaf 7) (leaf 5)) (leaf 5))) (ask 94 (ask 59 (ask 31 (leaf 7) (leaf 5)) (ask 47 (leaf 5) part4_479)) (leaf 5)))

def part4_1603 : Tree :=
  (ask 187 (ask 143 (ask 59 (ask 31 part4_501 (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 1 (leaf 3) (ask 13 (leaf 3) (leaf 2)))) (ask 31 (ask 59 (leaf 7) (ask 101 (leaf 7) part4_479)) (ask 45 (ask 59 (leaf 7) (leaf 2)) (leaf 2))))

def part4_1604 : Tree :=
  (ask 143 (ask 31 (ask 24 (leaf 7) (leaf 5)) (ask 37 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 9 (ask 15 (leaf 3) (leaf 2)) (leaf 2)))

def part4_1605 : Tree :=
  (ask 143 (ask 59 (ask 31 (ask 192 (leaf 7) (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 1 (leaf 3) (ask 13 (leaf 3) (leaf 2))))

def part4_1606 : Tree :=
  (ask 15 (ask 23 (leaf 5) (ask 53 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (ask 5 (ask 13 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1607 : Tree :=
  (ask 57 (leaf 3) (ask 23 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1608 : Tree :=
  (ask 157 (ask 101 (ask 73 (leaf 7) (leaf 5)) (ask 29 (leaf 5) (ask 1 (leaf 3) (leaf 2)))) (leaf 2))

def part4_1609 : Tree :=
  (ask 9 (leaf 3) (ask 47 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1610 : Tree :=
  (ask 57 (leaf 3) (ask 5 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1611 : Tree :=
  (ask 15 (leaf 3) (ask 1 (leaf 3) (leaf 2)))

def part4_1612 : Tree :=
  (ask 38 (ask 122 (ask 73 (ask 5 part4_1602 part4_1603) (ask 45 part4_1604 (leaf 2))) (ask 80 (ask 157 part4_1605 part4_1606) (ask 27 (leaf 3) part4_1607))) (ask 80 (ask 122 (ask 164 part4_1608 part4_1609) (ask 27 (leaf 3) part4_1610)) (ask 2 (ask 9 (leaf 3) part4_1611) (leaf 3))))

def part4_1613 : Tree :=
  (ask 62 (leaf 7) (ask 132 (leaf 7) (leaf 5)))

def part4_1614 : Tree :=
  (ask 59 (ask 122 (ask 31 (ask 24 part4_1613 part4_196) (ask 136 (leaf 7) part4_360)) (ask 157 (ask 192 (leaf 7) (leaf 5)) (leaf 5))) (ask 34 (ask 62 (ask 69 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 5)))

def part4_1615 : Tree :=
  (ask 8 (ask 1 (ask 59 (ask 22 part4_896 (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 5)) (ask 38 (ask 101 (leaf 7) (ask 23 (leaf 5) (leaf 3))) (leaf 3)))

def part4_1616 : Tree :=
  (ask 83 (ask 122 (ask 6 (ask 24 (leaf 7) (leaf 5)) (leaf 5)) (ask 50 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1617 : Tree :=
  (ask 28 (ask 42 (ask 14 (ask 31 part4_370 part4_360) (ask 5 (leaf 5) (leaf 3))) (leaf 5)) (ask 73 (ask 62 (ask 31 (leaf 7) (leaf 3)) (ask 8 (leaf 5) (leaf 3))) (leaf 3)))

def part4_1618 : Tree :=
  (ask 25 (leaf 5) (ask 28 (leaf 5) (ask 43 (leaf 5) (leaf 3))))

def part4_1619 : Tree :=
  (ask 42 (leaf 3) (ask 5 (ask 8 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1620 : Tree :=
  (ask 8 (ask 23 (leaf 5) (ask 5 (leaf 5) (leaf 3))) (ask 5 (ask 23 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1621 : Tree :=
  (ask 31 (ask 73 (ask 24 (ask 157 (leaf 7) (leaf 5)) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 25 (ask 40 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1622 : Tree :=
  (ask 12 (ask 42 (leaf 3) (ask 5 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 20 (leaf 5) (leaf 3))))

def part4_1623 : Tree :=
  (ask 117 (leaf 3) (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1624 : Tree :=
  (ask 5 (ask 25 (leaf 5) (leaf 3)) (leaf 3))

def part4_1625 : Tree :=
  (ask 13 (ask 97 (ask 20 (ask 41 part4_1614 part4_1615) (ask 185 part4_1616 (leaf 3))) (ask 20 (ask 192 part4_1617 part4_1618) (ask 12 part4_1619 part4_1620))) (ask 80 (ask 115 (ask 122 part4_1621 part4_1622) (ask 57 (leaf 3) part4_1623)) (ask 12 (leaf 3) (ask 42 (leaf 3) part4_1624))))

def part4_1626 : Tree :=
  (ask 32 (ask 67 (ask 4 (ask 31 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (leaf 5))

def part4_1627 : Tree :=
  (ask 123 (ask 57 (leaf 3) (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2)))) (ask 59 (ask 31 (leaf 7) (ask 5 (leaf 3) (leaf 2))) (leaf 2)))

def part4_1628 : Tree :=
  (ask 57 (ask 42 (leaf 3) (ask 8 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (ask 23 (leaf 5) (ask 9 (leaf 3) (leaf 2)))))

def part4_1629 : Tree :=
  (ask 5 (leaf 5) (ask 35 (leaf 5) (ask 8 (leaf 5) (leaf 3))))

def part4_1630 : Tree :=
  (ask 55 (leaf 5) (ask 13 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1631 : Tree :=
  (ask 83 (leaf 5) (ask 195 (ask 5 (leaf 5) (leaf 3)) (ask 31 (leaf 7) (leaf 2))))

def part4_1632 : Tree :=
  (ask 80 (ask 157 (leaf 7) (ask 122 (ask 31 (leaf 7) (leaf 3)) (ask 13 (leaf 5) (leaf 3)))) (ask 31 (ask 59 (leaf 7) (leaf 3)) (leaf 3)))

def part4_1633 : Tree :=
  (ask 185 (ask 122 (leaf 7) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_1634 : Tree :=
  (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3)))

def part4_1635 : Tree :=
  (ask 5 (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3))) (ask 35 (ask 25 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1636 : Tree :=
  (ask 6 (ask 1 (leaf 5) (leaf 3)) (ask 34 (leaf 5) (ask 48 (leaf 5) (ask 55 (leaf 5) (leaf 7)))))

def part4_1637 : Tree :=
  (ask 20 (ask 192 (ask 122 (ask 25 part4_1626 part4_1627) (ask 12 part4_1628 part4_1629)) (ask 12 (ask 25 (leaf 5) part4_1630) (leaf 5))) (ask 192 (ask 38 (ask 118 part4_1631 part4_1632) (ask 80 part4_1633 (leaf 3))) (ask 13 (ask 12 part4_1634 (leaf 5)) (ask 90 part4_1635 part4_1636))))

def part4_1638 : Tree :=
  (ask 11 (ask 18 (ask 25 (ask 32 (leaf 7) part4_494) (ask 60 (leaf 7) part4_495)) (ask 23 (leaf 7) (ask 53 (leaf 7) (leaf 5)))) (ask 51 (leaf 7) (ask 86 (leaf 7) (leaf 5))))

def part4_1639 : Tree :=
  (ask 115 (leaf 7) (ask 1 (leaf 5) (leaf 3)))

def part4_1640 : Tree :=
  (ask 44 (ask 100 (ask 9 (ask 4 part4_1638 (leaf 7)) (ask 79 (leaf 7) part4_54)) (ask 65 (ask 205 (leaf 7) part4_1639) (ask 30 part4_600 (leaf 5)))) (ask 94 (ask 65 (ask 9 (leaf 7) part4_55) (ask 80 (leaf 7) part4_1488)) (ask 9 (ask 79 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1641 : Tree :=
  (ask 4 (ask 101 (ask 25 (ask 11 (leaf 7) part4_355) (ask 115 (leaf 7) part4_472)) (ask 11 (ask 46 (leaf 7) (leaf 5)) (leaf 5))) (ask 115 (ask 32 (ask 94 part4_330 part4_59) (leaf 7)) (ask 94 (ask 136 (leaf 7) (leaf 3)) (leaf 3))))

def part4_1642 : Tree :=
  (ask 17 (ask 80 (ask 94 (ask 66 part4_1591 part4_1527) (ask 199 (leaf 7) part4_472)) (ask 122 (ask 45 (leaf 7) (leaf 5)) (ask 4 (leaf 3) (leaf 2)))) (ask 157 (ask 80 (ask 122 (leaf 7) part4_314) (leaf 3)) (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3)))))

def part4_1643 : Tree :=
  (ask 17 (leaf 7) (ask 122 (leaf 7) (ask 16 (ask 5 (leaf 5) (leaf 3)) (leaf 7))))

def part4_1644 : Tree :=
  (ask 185 (leaf 7) (leaf 5))

def part4_1645 : Tree :=
  (ask 94 (ask 17 (ask 66 (ask 115 (leaf 7) part4_1644) (ask 101 (leaf 7) (leaf 5))) (ask 122 (leaf 7) (leaf 5))) (ask 136 (ask 24 (leaf 7) (leaf 5)) (ask 2 (leaf 3) (leaf 2))))

def part4_1646 : Tree :=
  (ask 185 (ask 24 (ask 66 (ask 115 (leaf 7) (leaf 5)) (leaf 2)) (leaf 2)) (ask 8 (leaf 5) (ask 2 (leaf 5) (ask 4 (leaf 3) (leaf 2)))))

def part4_1647 : Tree :=
  (ask 185 (ask 80 (leaf 7) (ask 2 (leaf 5) (leaf 2))) (leaf 5))

def part4_1648 : Tree :=
  (ask 199 (ask 17 (ask 24 (ask 45 part4_185 part4_323) (ask 129 (leaf 7) (leaf 5))) (ask 122 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 24 (ask 129 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1649 : Tree :=
  (ask 115 (ask 17 (ask 164 (ask 45 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 3)) (ask 8 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_1650 : Tree :=
  (ask 101 (ask 80 (ask 24 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 3))

def part4_1651 : Tree :=
  (ask 17 (ask 80 (ask 24 (leaf 7) (leaf 5)) (ask 26 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1652 : Tree :=
  (ask 9 (ask 24 (leaf 3) (ask 1 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (ask 2 (leaf 5) (leaf 3))))

def part4_1653 : Tree :=
  (ask 8 (leaf 5) (ask 2 (leaf 5) (leaf 3)))

def part4_1654 : Tree :=
  (ask 59 (ask 150 (ask 2 (ask 16 part4_1640 part4_1641) (ask 93 part4_1642 part4_1643)) (ask 45 (ask 80 part4_1645 part4_1646) (ask 115 part4_1647 (leaf 5)))) (ask 94 (ask 38 (ask 80 part4_1648 part4_1649) (ask 17 part4_1650 (leaf 3))) (ask 129 (ask 199 part4_1651 part4_1652) (ask 9 part4_1653 (leaf 5)))))

def part4_1655 : Tree :=
  (ask 192 (ask 17 (ask 24 (ask 45 (leaf 7) part4_323) (ask 59 (leaf 7) (leaf 5))) (ask 122 (leaf 7) (ask 5 (leaf 5) (leaf 3)))) (ask 17 (ask 122 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1656 : Tree :=
  (ask 59 (ask 122 (ask 199 (leaf 7) (ask 22 (leaf 5) (leaf 3))) (ask 20 (leaf 5) (leaf 2))) (leaf 5))

def part4_1657 : Tree :=
  (ask 101 (ask 122 (ask 24 (ask 45 (leaf 7) (leaf 5)) (leaf 5)) (ask 8 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1658 : Tree :=
  (ask 16 (ask 8 (leaf 5) (ask 38 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (ask 6 (ask 8 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1659 : Tree :=
  (ask 80 (ask 94 (ask 17 (ask 66 (leaf 7) (leaf 5)) (leaf 5)) (ask 25 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1660 : Tree :=
  (ask 6 (ask 12 (leaf 3) (ask 18 (leaf 3) (leaf 2))) (ask 12 (ask 18 (leaf 3) (leaf 2)) (leaf 2)))

def part4_1661 : Tree :=
  (ask 42 (ask 17 (ask 19 (ask 35 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 11 (leaf 5) (leaf 3))) (leaf 5))

def part4_1662 : Tree :=
  (ask 42 (leaf 3) (ask 126 (ask 1 (leaf 5) (leaf 3)) (ask 24 (leaf 7) (leaf 2))))

def part4_1663 : Tree :=
  (ask 13 (ask 16 (leaf 5) (leaf 3)) (leaf 3))

def part4_1664 : Tree :=
  (ask 58 (leaf 5) (ask 16 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1665 : Tree :=
  (ask 136 (ask 17 (ask 94 (leaf 7) (leaf 3)) (ask 13 (leaf 5) (leaf 3))) (ask 6 (leaf 3) (ask 18 (leaf 3) (leaf 2))))

def part4_1666 : Tree :=
  (ask 37 (ask 6 (ask 8 (leaf 5) (leaf 2)) (leaf 2)) (ask 27 (ask 16 (leaf 5) (ask 6 (leaf 3) (leaf 2))) (leaf 5)))

def part4_1667 : Tree :=
  (ask 157 (ask 136 (ask 80 (ask 94 part4_1655 part4_1656) (ask 150 part4_1657 part4_1658)) (ask 108 (ask 178 part4_1659 part4_1660) (ask 6 part4_1206 (leaf 2)))) (ask 12 (ask 103 (ask 28 part4_1661 part4_1662) (ask 1 part4_1663 (leaf 3))) (ask 208 (ask 28 (leaf 5) part4_1664) (ask 192 part4_1665 part4_1666))))

def part4_1668 : Tree :=
  (ask 62 (ask 52 (ask 24 (ask 45 part4_185 part4_1083) (ask 59 (leaf 7) (leaf 5))) (ask 97 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 17 (ask 52 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1669 : Tree :=
  (ask 136 (ask 17 (ask 6 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_1670 : Tree :=
  (ask 29 (ask 52 (ask 1 (ask 24 (leaf 7) (leaf 5)) (leaf 5)) (ask 40 (leaf 5) (ask 2 (leaf 3) (leaf 2)))) (leaf 5))

def part4_1671 : Tree :=
  (ask 115 (ask 94 (leaf 7) (ask 25 (leaf 5) (leaf 3))) (leaf 3))

def part4_1672 : Tree :=
  (ask 70 (ask 17 (ask 6 (ask 14 part4_501 (leaf 5)) (leaf 5)) (leaf 5)) (ask 43 (leaf 5) (ask 58 (leaf 5) (leaf 3))))

def part4_1673 : Tree :=
  (ask 178 (ask 115 (leaf 7) (ask 43 (leaf 5) (leaf 3))) (leaf 3))

def part4_1674 : Tree :=
  (ask 43 (ask 58 (leaf 5) (leaf 3)) (leaf 3))

def part4_1675 : Tree :=
  (ask 178 (ask 52 (ask 24 (ask 45 part4_1085 (leaf 5)) (leaf 5)) (ask 28 (leaf 5) (leaf 3))) (leaf 3))

def part4_1676 : Tree :=
  (ask 6 (ask 21 (leaf 3) (ask 8 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (ask 23 (leaf 5) (leaf 3))))

def part4_1677 : Tree :=
  (ask 58 (leaf 5) (ask 88 (leaf 5) (ask 6 (leaf 3) (leaf 2))))

def part4_1678 : Tree :=
  (ask 66 (leaf 3) (ask 8 (leaf 5) (ask 12 (leaf 3) (leaf 2))))

def part4_1679 : Tree :=
  (ask 18 (ask 8 (leaf 5) (ask 68 (leaf 5) (ask 12 (leaf 3) (leaf 2)))) (ask 8 (ask 28 (leaf 5) (leaf 2)) (leaf 2)))

def part4_1680 : Tree :=
  (ask 146 (ask 55 (ask 34 (ask 41 part4_1668 part4_1669) (ask 43 part4_1670 part4_1671)) (ask 118 (ask 28 part4_1672 part4_1673) (ask 28 part4_1674 (leaf 3)))) (ask 38 (ask 66 (ask 101 part4_1675 part4_1676) (ask 28 (leaf 5) part4_1677)) (ask 6 (ask 36 (leaf 3) part4_1678) (ask 36 part4_1678 part4_1679))))

def part4_1681 : Tree :=
  (ask 59 (ask 115 (ask 66 (leaf 7) (leaf 5)) (ask 4 (leaf 5) (leaf 3))) (ask 2 (leaf 5) (leaf 3)))

def part4_1682 : Tree :=
  (ask 9 (leaf 3) (ask 15 (leaf 3) (leaf 2)))

def part4_1683 : Tree :=
  (ask 52 (ask 94 (leaf 7) (leaf 3)) (leaf 3))

def part4_1684 : Tree :=
  (ask 136 (leaf 7) (ask 48 (ask 28 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1685 : Tree :=
  (ask 28 (leaf 5) (ask 43 (leaf 5) (leaf 3)))

def part4_1686 : Tree :=
  (ask 38 (ask 136 (leaf 7) (ask 28 (leaf 5) (leaf 3))) (leaf 3))

def part4_1687 : Tree :=
  (ask 18 (leaf 3) (ask 24 (leaf 3) (leaf 2)))

def part4_1688 : Tree :=
  (ask 22 (ask 37 (leaf 5) (leaf 3)) (leaf 3))

def part4_1689 : Tree :=
  (ask 20 (ask 25 (leaf 5) (leaf 3)) (ask 48 (ask 28 (leaf 5) (leaf 3)) (ask 34 (leaf 5) (leaf 7))))

def part4_1690 : Tree :=
  (ask 178 (ask 6 (ask 52 (ask 157 part4_1681 part4_1682) (ask 28 part4_1674 (leaf 3))) (ask 101 (ask 111 part4_1683 part4_1684) (ask 83 part4_1685 part4_1686))) (ask 6 (leaf 3) (ask 111 (ask 12 (leaf 3) part4_1687) (ask 27 part4_1688 part4_1689))))

def part4_1691 : Tree :=
  (ask 8 (ask 64 (ask 50 (ask 57 (leaf 7) part4_29) (ask 85 (leaf 7) (leaf 5))) (ask 169 (leaf 7) (ask 25 (leaf 5) (leaf 3)))) (ask 113 (leaf 7) (ask 2 (leaf 5) (leaf 3))))

def part4_1692 : Tree :=
  (ask 50 (ask 85 (leaf 7) (leaf 5)) (leaf 5))

def part4_1693 : Tree :=
  (ask 64 (ask 85 (ask 78 (leaf 7) (leaf 5)) (ask 37 (leaf 5) (leaf 3))) (leaf 3))

def part4_1694 : Tree :=
  (ask 16 (leaf 5) (ask 4 (leaf 5) (leaf 3)))

def part4_1695 : Tree :=
  (ask 113 (ask 15 (ask 99 (leaf 7) (leaf 5)) (leaf 5)) (ask 11 (leaf 5) (ask 13 (leaf 3) (leaf 2))))

def part4_1696 : Tree :=
  (ask 24 (leaf 3) (ask 2 (leaf 5) (leaf 3)))

def part4_1697 : Tree :=
  (ask 11 (leaf 5) (ask 2 (leaf 5) (leaf 3)))

def part4_1698 : Tree :=
  (ask 8 (ask 52 (ask 5 (ask 24 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 11 (leaf 5) (leaf 3)))

def part4_1699 : Tree :=
  (ask 6 (leaf 5) (ask 16 (leaf 5) (leaf 2)))

def part4_1700 : Tree :=
  (ask 92 (ask 43 (leaf 7) (leaf 3)) (ask 11 (leaf 5) (leaf 3)))

def part4_1701 : Tree :=
  (ask 92 (ask 64 (leaf 7) (leaf 3)) (ask 13 (leaf 5) (leaf 3)))

def part4_1702 : Tree :=
  (ask 16 (ask 46 (leaf 5) (leaf 3)) (leaf 3))

def part4_1703 : Tree :=
  (ask 22 (ask 29 (ask 43 (ask 15 part4_1691 part4_1692) (ask 8 part4_1693 part4_1694)) (ask 64 (ask 92 part4_1695 (leaf 3)) (ask 9 part4_1696 part4_1697))) (ask 31 (ask 61 (ask 12 part4_1698 part4_1699) (ask 136 part4_1700 (leaf 3))) (ask 192 (leaf 3) (ask 43 part4_1701 part4_1702))))

def part4_1704 : Tree :=
  (ask 20 (ask 34 (ask 27 (leaf 7) (leaf 5)) (ask 25 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (leaf 3)))

def part4_1705 : Tree :=
  (ask 16 (ask 31 (leaf 5) (leaf 3)) (leaf 3))

def part4_1706 : Tree :=
  (ask 28 (leaf 5) (ask 12 (leaf 3) (leaf 2)))

def part4_1707 : Tree :=
  (ask 40 (leaf 5) (ask 12 (leaf 3) (leaf 2)))

def part4_1708 : Tree :=
  (ask 27 (ask 22 (leaf 5) (ask 12 (leaf 3) (leaf 2))) (ask 104 (ask 4 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1709 : Tree :=
  (ask 6 (ask 181 (ask 76 (ask 13 part4_1704 part4_1705) (ask 12 (leaf 3) part4_1687)) (leaf 3)) (ask 48 (ask 36 (leaf 3) (ask 66 (leaf 3) part4_1706)) (ask 90 (ask 18 (leaf 3) part4_1707) (ask 13 (leaf 2) part4_1708))))

def part4_1710 : Tree :=
  (ask 11 (ask 67 (ask 18 (leaf 7) (leaf 5)) (ask 16 (leaf 5) (leaf 3))) (ask 5 (leaf 5) (leaf 3)))

def part4_1711 : Tree :=
  (ask 34 (ask 49 (leaf 5) (leaf 3)) (leaf 3))

def part4_1712 : Tree :=
  (ask 21 (leaf 3) (ask 27 (leaf 3) (leaf 2)))

def part4_1713 : Tree :=
  (ask 12 (leaf 3) (ask 18 (leaf 3) (ask 24 (leaf 3) (leaf 2))))

def part4_1714 : Tree :=
  (ask 13 (ask 28 (ask 43 (leaf 5) (leaf 3)) (leaf 3)) (leaf 3))

def part4_1715 : Tree :=
  (ask 123 (leaf 3) (ask 11 (ask 16 (leaf 5) (leaf 3)) (ask 60 (ask 25 (leaf 5) (leaf 3)) (ask 32 (leaf 5) (leaf 7)))))

def part4_1716 : Tree :=
  (ask 4 (ask 109 (ask 25 (ask 130 part4_1710 (leaf 3)) (ask 19 part4_1711 (leaf 3))) (ask 9 (leaf 3) (ask 15 (leaf 3) part4_1712))) (ask 144 (leaf 3) (ask 39 (ask 6 (leaf 3) part4_1713) (ask 18 part4_1714 part4_1715))))

def part4_1717 : Tree :=
  (ask 81 (leaf 3) (ask 25 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1718 : Tree :=
  (ask 51 (leaf 3) (ask 37 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1719 : Tree :=
  (ask 21 (leaf 3) (ask 19 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1720 : Tree :=
  (ask 22 (leaf 2) (ask 8 (ask 17 (leaf 3) (ask 13 (leaf 5) (leaf 2))) (ask 78 (leaf 3) (leaf 7))))

def part4_1721 : Tree :=
  (ask 160 (ask 41 (ask 13 (leaf 7) (leaf 3)) (ask 25 (leaf 5) (leaf 3))) (leaf 3))

def part4_1722 : Tree :=
  (ask 70 (ask 56 (ask 28 (leaf 7) (leaf 3)) (ask 25 (leaf 5) (leaf 3))) (leaf 3))

def part4_1723 : Tree :=
  (ask 50 (ask 25 (leaf 5) (ask 40 (leaf 5) (leaf 3))) (ask 51 (ask 16 (leaf 7) (leaf 3)) (ask 11 (leaf 7) (ask 26 (leaf 7) part4_896))))

def part4_1724 : Tree :=
  (ask 13 (ask 28 (leaf 5) (ask 43 (leaf 5) (leaf 3))) (ask 28 (ask 43 (leaf 5) (leaf 3)) (leaf 3)))

def part4_1725 : Tree :=
  (ask 71 (leaf 3) (ask 92 (ask 37 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 29 (leaf 5) (ask 43 (leaf 5) (leaf 7)))))

def part4_1726 : Tree :=
  (ask 92 (ask 22 (leaf 5) (ask 37 (leaf 5) (leaf 3))) (ask 78 (leaf 3) (ask 99 (ask 4 (leaf 5) (leaf 3)) (ask 22 (leaf 5) (leaf 7)))))

def part4_1727 : Tree :=
  (ask 92 (leaf 5) (leaf 7))

def part4_1728 : Tree :=
  (ask 50 (ask 85 (leaf 5) (leaf 7)) (leaf 7))

def part4_1729 : Tree :=
  (ask 64 (ask 29 (leaf 5) (ask 99 (leaf 5) (leaf 7))) (ask 29 (ask 134 (ask 4 (leaf 5) (leaf 3)) (leaf 7)) (ask 78 (ask 183 part4_59 (leaf 7)) (ask 22 part4_1727 part4_1728))))

def part4_1730 : Tree :=
  (ask 36 (ask 15 (ask 21 (leaf 3) (ask 51 (leaf 3) part4_1717)) (ask 57 (ask 21 (leaf 3) part4_1718) (ask 99 part4_1719 part4_1720))) (ask 15 (ask 6 (ask 55 part4_1721 (leaf 3)) (ask 21 part4_1722 part4_1723)) (ask 8 (ask 183 part4_1724 part4_1725) (ask 57 part4_1726 part4_1729))))

def part4_1731 : Tree :=
  (ask 10 (ask 17 (ask 31 (ask 24 part4_1523 part4_1540) (ask 101 part4_1566 part4_1578)) (ask 52 (ask 185 part4_1601 part4_1612) (ask 27 part4_1625 part4_1637))) (ask 73 (ask 31 (ask 52 part4_1654 part4_1667) (ask 13 part4_1680 part4_1690)) (ask 1 (ask 106 part4_1703 part4_1709) (ask 141 part4_1716 part4_1730))))

def part4_1732 : Tree :=
  (ask 1 (ask 15 (ask 22 (ask 29 (leaf 7) part4_26) (ask 57 (leaf 7) part4_29)) (ask 60 (leaf 7) (ask 50 (leaf 7) (leaf 5)))) (ask 46 (leaf 7) (ask 81 (leaf 7) (leaf 5))))

def part4_1733 : Tree :=
  (ask 32 (ask 25 (ask 18 (ask 8 part4_1732 (leaf 7)) (ask 53 (leaf 7) part4_452)) (ask 60 (ask 95 (leaf 7) part4_432) (ask 95 part4_432 (leaf 5)))) (ask 187 (ask 95 (ask 67 (leaf 7) part4_439) (ask 5 (leaf 7) part4_391)) (ask 67 (ask 102 (leaf 7) (leaf 5)) (leaf 5))))

def part4_1734 : Tree :=
  (ask 89 (ask 40 (ask 47 (ask 54 (leaf 7) part4_171) (ask 152 (leaf 7) (leaf 5))) (ask 145 (leaf 7) (ask 22 (leaf 5) (leaf 3)))) (ask 54 (ask 124 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1735 : Tree :=
  (ask 5 (leaf 5) (ask 1 (leaf 3) (leaf 2)))

def part4_1736 : Tree :=
  (ask 17 (ask 61 (ask 59 (ask 10 part4_8 part4_501) (ask 89 (leaf 7) part4_604)) (ask 31 (ask 66 (leaf 7) (leaf 5)) (leaf 5))) (ask 110 (ask 24 (ask 47 part4_13 part4_1735) (leaf 7)) (ask 5 (ask 47 (leaf 7) (leaf 3)) (leaf 3))))

def part4_1737 : Tree :=
  (ask 131 (leaf 7) (ask 4 (ask 25 (ask 2 (leaf 5) (leaf 3)) (leaf 7)) (leaf 7)))

def part4_1738 : Tree :=
  (ask 37 (leaf 7) (ask 72 (leaf 7) (leaf 5)))

def part4_1739 : Tree :=
  (ask 208 (ask 16 (ask 9 (ask 30 part4_1738 part4_614) (ask 44 (leaf 7) (leaf 5))) (ask 61 (leaf 7) (ask 4 (leaf 5) (leaf 3)))) (ask 16 (ask 37 (leaf 7) (leaf 3)) (leaf 3)))

def part4_1740 : Tree :=
  (ask 152 (ask 187 (leaf 7) (ask 44 (ask 1 (leaf 5) (leaf 3)) (leaf 7))) (ask 187 (ask 9 (leaf 5) (leaf 7)) (leaf 5)))

def part4_1741 : Tree :=
  (ask 187 (ask 1 (ask 22 (leaf 7) (leaf 5)) (leaf 7)) (ask 13 (leaf 5) (ask 1 (leaf 5) (leaf 3))))

def part4_1742 : Tree :=
  (ask 27 (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3))) (leaf 5))

def part4_1743 : Tree :=
  (ask 61 (ask 5 (ask 54 (ask 82 part4_319 part4_134) (ask 89 (leaf 7) (leaf 5))) (ask 110 (leaf 7) (ask 2 (leaf 5) (leaf 3)))) (ask 96 (ask 131 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1744 : Tree :=
  (ask 82 (ask 5 (ask 131 (ask 152 (leaf 7) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3)) (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3))))

def part4_1745 : Tree :=
  (ask 89 (ask 47 (ask 61 (leaf 7) (leaf 5)) (ask 8 (leaf 5) (leaf 3))) (leaf 3))

def part4_1746 : Tree :=
  (ask 5 (ask 152 (ask 96 (leaf 7) (leaf 5)) (ask 14 (leaf 5) (ask 4 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1747 : Tree :=
  (ask 6 (ask 21 (leaf 3) (ask 4 (leaf 5) (leaf 3))) (ask 8 (leaf 5) (ask 5 (leaf 5) (leaf 3))))

def part4_1748 : Tree :=
  (ask 26 (ask 82 (ask 11 (ask 4 part4_1733 part4_1734) (ask 88 part4_1736 part4_1737)) (ask 47 (ask 2 part4_1739 part4_1740) (ask 152 part4_1741 part4_1742))) (ask 166 (ask 68 (ask 47 part4_1743 part4_1744) (ask 5 part4_1745 (leaf 3))) (ask 201 (ask 61 part4_1746 part4_1747) (ask 6 part4_1634 (leaf 5)))))

def part4_1749 : Tree :=
  (ask 89 (ask 82 (ask 26 (ask 54 (leaf 7) part4_171) (ask 96 (leaf 7) (leaf 5))) (ask 187 (leaf 7) (ask 1 (leaf 5) (leaf 3)))) (ask 54 (ask 124 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1750 : Tree :=
  (ask 82 (ask 89 (ask 152 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (leaf 3))) (leaf 5))

def part4_1751 : Tree :=
  (ask 40 (ask 82 (ask 26 (ask 54 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (leaf 3))

def part4_1752 : Tree :=
  (ask 13 (leaf 5) (ask 43 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1753 : Tree :=
  (ask 5 (ask 61 (ask 47 (ask 54 (leaf 7) (leaf 5)) (leaf 5)) (ask 25 (leaf 5) (ask 11 (leaf 3) (leaf 2)))) (leaf 2))

def part4_1754 : Tree :=
  (ask 15 (leaf 3) (ask 13 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1755 : Tree :=
  (ask 15 (leaf 3) (ask 5 (leaf 3) (leaf 2)))

def part4_1756 : Tree :=
  (ask 54 (ask 34 (ask 2 (ask 6 (leaf 7) (leaf 5)) (ask 5 (leaf 5) (leaf 3))) (ask 10 (leaf 5) (leaf 3))) (leaf 5))

def part4_1757 : Tree :=
  (ask 40 (ask 44 (ask 61 (leaf 7) (leaf 3)) (ask 5 (leaf 5) (leaf 3))) (leaf 3))

def part4_1758 : Tree :=
  (ask 5 (ask 8 (leaf 5) (leaf 3)) (leaf 3))

def part4_1759 : Tree :=
  (ask 23 (leaf 5) (ask 5 (leaf 5) (ask 15 (leaf 3) (leaf 2))))

def part4_1760 : Tree :=
  (ask 40 (ask 89 (leaf 7) (ask 8 (leaf 5) (leaf 3))) (leaf 3))

def part4_1761 : Tree :=
  (ask 194 (ask 145 (ask 61 (ask 47 part4_1749 part4_1750) (ask 131 part4_1751 part4_1752)) (ask 208 (ask 40 part4_1753 part4_1754) (ask 9 (leaf 3) part4_1755))) (ask 9 (ask 23 (ask 13 part4_1756 part4_1757) (ask 24 (leaf 3) part4_1758)) (ask 54 (ask 58 part4_1759 part4_1760) (ask 24 part4_1634 (leaf 5)))))

def part4_1762 : Tree :=
  (ask 82 (leaf 7) (ask 152 (leaf 7) (leaf 5)))

def part4_1763 : Tree :=
  (ask 68 (ask 61 (ask 33 (ask 54 part4_1762 part4_186) (ask 138 (leaf 7) (leaf 5))) (ask 166 (leaf 7) (ask 4 (leaf 5) (leaf 3)))) (ask 33 (ask 138 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1764 : Tree :=
  (ask 61 (ask 68 (ask 96 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (leaf 5))

def part4_1765 : Tree :=
  (ask 89 (ask 26 (ask 33 (ask 82 (leaf 7) (leaf 5)) (leaf 5)) (ask 14 (leaf 5) (leaf 3))) (leaf 3))

def part4_1766 : Tree :=
  (ask 5 (leaf 5) (ask 29 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1767 : Tree :=
  (ask 61 (ask 68 (ask 54 (leaf 7) (leaf 5)) (ask 2 (leaf 5) (leaf 3))) (ask 37 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1768 : Tree :=
  (ask 10 (ask 25 (leaf 5) (leaf 3)) (leaf 3))

def part4_1769 : Tree :=
  (ask 25 (leaf 5) (ask 55 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1770 : Tree :=
  (ask 5 (ask 25 (leaf 5) (leaf 2)) (leaf 2))

def part4_1771 : Tree :=
  (ask 124 (ask 23 (ask 1 (ask 2 (leaf 7) (leaf 5)) (ask 13 (leaf 5) (leaf 3))) (ask 29 (leaf 5) (ask 21 (leaf 3) (leaf 2)))) (leaf 3))

def part4_1772 : Tree :=
  (ask 75 (ask 135 (ask 10 (leaf 5) (leaf 3)) (ask 1 (leaf 7) (leaf 2))) (leaf 2))

def part4_1773 : Tree :=
  (ask 9 (leaf 3) (ask 21 (leaf 3) (leaf 2)))

def part4_1774 : Tree :=
  (ask 75 (ask 19 (leaf 7) (ask 9 (leaf 3) (leaf 2))) (leaf 2))

def part4_1775 : Tree :=
  (ask 21 (ask 27 (leaf 3) (leaf 2)) (leaf 2))

def part4_1776 : Tree :=
  (ask 145 (ask 19 (ask 47 (ask 26 part4_1763 part4_1764) (ask 187 part4_1765 part4_1766)) (ask 159 (ask 82 part4_1767 part4_1768) (ask 15 part4_1769 part4_1770))) (ask 15 (ask 190 (ask 9 part4_1771 part4_1772) (ask 9 (leaf 3) part4_1712)) (ask 33 (ask 57 part4_1773 part4_1774) (ask 9 part4_1775 (leaf 2)))))

def part4_1777 : Tree :=
  (ask 2 (ask 58 (ask 30 (leaf 7) (leaf 5)) (ask 1 (leaf 5) (leaf 3))) (ask 11 (leaf 5) (leaf 3)))

def part4_1778 : Tree :=
  (ask 4 (ask 19 (leaf 5) (leaf 3)) (leaf 3))

def part4_1779 : Tree :=
  (ask 1 (leaf 5) (ask 15 (leaf 3) (leaf 2)))

def part4_1780 : Tree :=
  (ask 13 (leaf 5) (ask 15 (leaf 3) (leaf 2)))

def part4_1781 : Tree :=
  (ask 2 (ask 37 (leaf 5) (ask 5 (leaf 3) (leaf 2))) (ask 30 (ask 10 (leaf 5) (leaf 3)) (leaf 7)))

def part4_1782 : Tree :=
  (ask 9 (ask 184 (ask 79 (ask 16 part4_1777 part4_1778) (ask 15 (leaf 3) part4_1712)) (leaf 3)) (ask 51 (ask 39 (leaf 3) (ask 69 (leaf 3) part4_1779)) (ask 93 (ask 21 (leaf 3) part4_1780) (ask 16 (leaf 2) part4_1781))))

def part4_1783 : Tree :=
  (ask 57 (ask 36 (ask 64 (ask 127 (leaf 7) part4_757) (ask 99 (leaf 7) (leaf 5))) (ask 71 (leaf 7) (leaf 5))) (ask 127 (ask 162 (leaf 7) (leaf 5)) (leaf 5)))

def part4_1784 : Tree :=
  (ask 64 (ask 197 (ask 99 (leaf 7) (leaf 5)) (ask 11 (leaf 5) (ask 9 (leaf 3) (leaf 2)))) (leaf 5))

def part4_1785 : Tree :=
  (ask 85 (ask 29 (ask 36 (ask 57 (leaf 7) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (leaf 2))) (leaf 2))

def part4_1786 : Tree :=
  (ask 13 (leaf 5) (ask 73 (leaf 5) (ask 5 (leaf 3) (leaf 2))))

def part4_1787 : Tree :=
  (ask 1 (ask 29 (ask 50 (ask 57 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 13 (leaf 5) (leaf 2)))

def part4_1788 : Tree :=
  (ask 1 (ask 5 (leaf 3) (leaf 2)) (leaf 2))

def part4_1789 : Tree :=
  (ask 29 (ask 1 (ask 127 (leaf 7) (leaf 5)) (leaf 5)) (ask 5 (leaf 5) (ask 1 (leaf 3) (leaf 2))))

def part4_1790 : Tree :=
  (ask 23 (leaf 5) (ask 5 (leaf 5) (ask 9 (leaf 3) (leaf 2))))

def part4_1791 : Tree :=
  (ask 5 (ask 23 (leaf 5) (leaf 2)) (leaf 2))

def part4_1792 : Tree :=
  (ask 92 (ask 15 (ask 1 (ask 29 part4_1783 part4_1784) (ask 106 part4_1785 part4_1786)) (ask 113 (ask 183 part4_1787 part4_1788) (leaf 2))) (ask 162 (ask 57 (ask 50 part4_1789 (leaf 3)) (ask 13 part4_1790 part4_1791)) (ask 52 (ask 23 (leaf 5) part4_1735) (leaf 5))))

def part4_1793 : Tree :=
  (ask 1 (ask 8 (ask 29 (ask 92 (leaf 7) (leaf 5)) (leaf 5)) (leaf 5)) (ask 10 (leaf 5) (leaf 3)))

def part4_1794 : Tree :=
  (ask 9 (leaf 3) (ask 5 (leaf 3) (leaf 2)))

def part4_1795 : Tree :=
  (ask 27 (leaf 3) (ask 19 (leaf 5) (ask 21 (leaf 3) (leaf 2))))

def part4_1796 : Tree :=
  (ask 75 (ask 5 (leaf 5) (ask 21 (leaf 3) (leaf 2))) (leaf 2))

def part4_1797 : Tree :=
  (ask 17 (ask 23 (leaf 3) (leaf 2)) (leaf 2))

def part4_1798 : Tree :=
  (ask 13 (ask 23 (leaf 5) (leaf 2)) (leaf 2))

def part4_1799 : Tree :=
  (ask 36 (ask 1 (leaf 5) (leaf 2)) (ask 29 (leaf 5) (ask 50 (leaf 5) (leaf 7))))

end TetraStereo.Combinatorics.Universal.Recover.Adaptive
