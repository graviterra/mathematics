import TetraStereo.Combinatorics.GeoActualBatch0
import TetraStereo.Combinatorics.GeoActualBatch80
import TetraStereo.Combinatorics.GeoActualBatch160
import TetraStereo.Combinatorics.GeoActualBatch240
import TetraStereo.Combinatorics.GeoActualBatch320
import TetraStereo.Combinatorics.GeoActualBatch400

namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
def batches : List (List Entry) := [block0,block4,block8,block12,block16,block20,block24,block28,block32,block36,block40,block44,block48,block52,block56,block60,block64,block68,block72,block76,block80,block84,block88,block92,block96,block100,block104,block108,block112,block116,block120,block124,block128,block132,block136,block140,block144,block148,block152,block156,block160,block164,block168,block172,block176,block180,block184,block188,block192,block196,block200,block204,block208,block212,block216,block220,block224,block228,block232,block236,block240,block244,block248,block252,block256,block260,block264,block268,block272,block276,block280,block284,block288,block292,block296,block300,block304,block308,block312,block316,block320,block324,block328,block332,block336,block340,block344,block348,block352,block356,block360,block364,block368,block372,block376,block380,block384,block388,block392,block396,block400,block404,block408,block412,block416,block420,block424,block428,block432,block436,block440,block444]

theorem passed : batches.all (fun rs => rs.all valid) = true := by
  simp only [batches,List.all_cons,List.all_nil,check0,check4,check8,check12,check16,check20,check24,check28,check32,check36,check40,check44,check48,check52,check56,check60,check64,check68,check72,check76,check80,check84,check88,check92,check96,check100,check104,check108,check112,check116,check120,check124,check128,check132,check136,check140,check144,check148,check152,check156,check160,check164,check168,check172,check176,check180,check184,check188,check192,check196,check200,check204,check208,check212,check216,check220,check224,check228,check232,check236,check240,check244,check248,check252,check256,check260,check264,check268,check272,check276,check280,check284,check288,check292,check296,check300,check304,check308,check312,check316,check320,check324,check328,check332,check336,check340,check344,check348,check352,check356,check360,check364,check368,check372,check376,check380,check384,check388,check392,check396,check400,check404,check408,check412,check416,check420,check424,check428,check432,check436,check440,check444,Bool.and_self]

assert_kernel_only passed
end Zakharov.Actual
