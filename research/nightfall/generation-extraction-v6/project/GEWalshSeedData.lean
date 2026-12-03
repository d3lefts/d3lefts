import GEOrbitWitnessData
import GEOrbitTable
import GEXorExclusionCore

/-! Exact small-orbit convolution certificate for the five Walsh columns.
The source literals are witnesses, not trusted results. The direct finite
checks establish membership, closure, character sums and convolution
values on the small seed lists. The realization module transports those
identities to every mask using the actual orbit action. -/
namespace Nightfall.GEv6
open Finset

def walshSeeds : List ℕ := [0,29,1,15,5,6,28,2,3,11]

def walshSeedList (i : ℕ) : List (BitVec 16) :=
  match i with
  | 0 => [0]
  | 29 => [27581,27606,28086,28123,31134,31207,32407,32489,38782,38889,40569,40679,46701,46811,48491,48598,54891,54973,56173,56246,59257,59294,59774,59799]
  | 1 => [1,2,3,4,5,8,10,12,15,16,17,32,34,48,51,64,68,80,85,128,136,160,170,192,204,240,255,256,257,512,514,768,771,1024,1028,1280,1285,2048,2056,2560,2570,3072,3084,3840,3855,4096,4112,4352,4369,8192,8224,8704,8738,12288,12336,13056,13107,16384,16448,17408,17476,20480,20560,21760,21845,32768,32896,34816,34952,40960,41120,43520,43690,49152,49344,52224,52428,61440,61680,65280,65535]
  | 15 => [1632,1638,1904,1911,2448,2457,2992,3003,3536,3549,3808,3822,4680,4698,4940,4959,5160,5180,5418,5439,8580,8613,9100,9135,10260,10300,10773,10815,12740,12789,13000,13050,15380,15400,16149,16170,16770,16835,17802,17871,18450,18522,19475,19551,20898,20979,21672,21756,23058,23112,24339,24396,24582,24678,26118,26208,28679,28791,30471,30576,33345,33475,33825,33957,35397,35535,35875,36015,36873,37017,39177,39312,41553,41715,42273,42372,43092,43260,44835,44940,45067,45243,47883,48048,49985,50050,50225,50421,51250,51450,53061,53130,53261,53469,56589,56784,57358,57582,60942,61152,62289,62370,62769,62916,64050,64200,64596,64680]
  | 5 => [107,109,121,126,151,158,182,189,214,219,231,233,1547,1549,1801,1806,2311,2318,2822,2829,3334,3339,3591,3593,4643,4657,4897,4914,5189,5201,5441,5460,8467,8498,8978,9009,10378,10402,10882,10920,12562,12579,12819,12833,15567,15603,16323,16380,16661,16724,17684,17745,18572,18628,19588,19656,20756,20805,21525,21569,23215,23285,24485,24570,24752,24784,26299,26333,27392,27499,27904,28013,28816,28896,30617,30702,30976,31097,32256,32382,33322,33448,33868,33992,35368,35490,35912,36036,36976,37088,38656,38807,39287,39406,40448,40606,41512,41610,42335,42490,43050,43138,44890,45045,45152,45264,46592,46774,47974,48093,48384,48573,49983,50172,50248,50316,51276,51332,53052,53235,53344,53424,54784,54998,56064,56283,56678,56763,57456,57488,59136,59367,59648,59881,61047,61081,62268,62415,62810,62895,64095,64165,64575,64707]
  | 6 => [278,279,553,555,829,830,1097,1101,1371,1374,2182,2190,2727,2733,3271,3275,4086,4089,4193,4209,4455,4470,5633,5655,5889,5910,8338,8370,8859,8889,10498,10539,11010,11049,12499,12515,13278,13293,15619,15678,15875,15933,16532,16596,17565,17625,18692,18765,19716,19785,20661,20709,21950,21995,23301,23390,24069,24155,24848,24945,26385,26486,26752,26856,27030,27135,28296,28390,28575,28656,28944,29025,30225,30311,31392,31450,31671,31692,31932,31936,32170,32215,32872,33000,34312,34446,34926,35046,36360,36486,37408,37554,37952,38100,38505,38655,39714,39865,40260,40409,40815,40944,41082,41178,42762,42925,43645,43735,44298,44455,45600,45714,46416,46565,46971,47052,47394,47515,48252,48320,48725,48875,49276,49340,50956,51147,51980,52167,52347,52407,54064,54243,54336,54420,55165,55210,55620,55709,55930,55968,56883,57069,58160,58323,58704,58805,58990,59016,59496,59520,60245,60350,60723,60894,61551,61599,62991,63225,63759,63990,65385,65430]
  | 28 => [6383,6391,6625,6648,6854,6876,7114,7121,7334,7354,7596,7601,7823,7825,8071,8088,9439,9467,9673,9708,9938,9972,10181,10210,11353,11381,11599,11618,11868,11890,12107,12132,13466,13486,13709,13752,13957,14003,14227,14244,14429,14437,14666,14707,14926,14964,15192,15203,17087,17149,17321,17386,18100,18162,18339,18404,19001,19059,19247,19300,20026,20084,20269,20322,21148,21198,21387,21464,22147,22229,22421,22466,22587,22627,22828,22901,23598,23666,23864,23909,25133,25167,25403,25432,25647,25675,25912,25949,27307,27329,27809,27853,29230,29276,29497,29514,29754,29774,29996,30041,30857,30961,32641,32766,33151,33278,33622,33749,34102,34227,34591,34712,35192,35313,35667,35800,36149,36280,36638,36753,37150,37263,37687,37796,38231,38338,38943,39047,39476,39598,40018,40142,41324,41421,41799,41956,42039,42131,42524,42682,43331,43498,43882,43969,44061,44209,44596,44698,45341,45484,45878,45957,46150,46322,47157,47245,47644,47782,48962,49149,49514,49579,49751,49813,50471,50658,50714,50908,51493,51692,51739,51921,52588,52641,52818,52892,53531,53706,53798,54004,54614,54659,55379,55435,56346,56518,57124,57339,57625,57848,57895,58053,58439,58531,59971,60073,60453,60617,61208,61431,61816,61833,62022,62132,62502,62674,63256,63471,63513,63713,64292,64479,64834,64959,65151,65153]
  | 2 => [6,7,9,11,13,14,18,19,20,21,33,35,40,42,49,50,60,63,65,69,72,76,81,84,90,95,96,102,112,119,130,132,138,140,144,153,162,165,168,175,176,187,195,196,200,207,208,221,224,238,243,245,250,252,258,259,260,261,272,273,513,515,520,522,544,546,769,770,780,783,816,819,1025,1029,1032,1036,1088,1092,1281,1284,1290,1295,1360,1365,1536,1542,1792,1799,2050,2052,2058,2060,2176,2184,2304,2313,2562,2565,2568,2575,2720,2730,2816,2827,3075,3076,3080,3087,3264,3276,3328,3341,3584,3598,3843,3845,3850,3852,4080,4095,4097,4113,4128,4144,4160,4176,4353,4368,4386,4403,4420,4437,4608,4626,4864,4883,5120,5140,5376,5397,8194,8208,8226,8240,8320,8352,8448,8481,8706,8721,8736,8755,8840,8874,8960,8995,10240,10280,10752,10794,12291,12304,12320,12339,12480,12528,12544,12593,12800,12850,13059,13073,13090,13104,13260,13311,15360,15420,16128,16191,16388,16400,16452,16464,16512,16576,16640,16705,17412,17425,17472,17493,17544,17612,17664,17733,18432,18504,19456,19532,20485,20496,20544,20565,20640,20720,20736,20817,21504,21588,21765,21777,21828,21840,21930,22015,23040,23130,24320,24415,24576,24672,26112,26214,28672,28784,30464,30583,32776,32800,32832,32904,32928,32960,33280,33410,33792,33924,34824,34850,34884,34944,34986,35020,35328,35466,35840,35980,36864,37008,39168,39321,40970,40992,41040,41088,41130,41200,41472,41634,42240,42405,43008,43176,43530,43554,43605,43656,43680,43775,44800,44975,45056,45232,47872,48059,49164,49200,49216,49280,49356,49392,49920,50115,50176,50372,51200,51400,52236,52275,52292,52360,52416,52479,52992,53199,53248,53456,56576,56797,57344,57568,60928,61166,61455,61488,61520,61600,61632,61695,62208,62451,62720,62965,64000,64250,64512,64764,65295,65331,65365,65450,65484,65520]
  | 3 => [22,23,41,43,61,62,73,77,91,94,97,103,104,105,110,111,113,118,122,123,124,125,134,142,146,148,150,155,157,159,167,173,178,181,183,185,188,190,199,203,211,212,215,217,218,222,227,229,230,232,235,237,246,249,262,263,274,275,276,277,521,523,545,547,552,554,781,782,817,818,828,831,1033,1037,1089,1093,1096,1100,1291,1294,1361,1364,1370,1375,1537,1543,1544,1545,1550,1551,1793,1798,1802,1803,1804,1805,2054,2062,2178,2180,2186,2188,2306,2308,2310,2315,2317,2319,2567,2573,2722,2725,2728,2735,2818,2821,2823,2825,2828,2830,3079,3083,3267,3268,3272,3279,3331,3332,3335,3337,3338,3342,3587,3589,3590,3592,3595,3597,3846,3849,4083,4085,4090,4092,4129,4145,4161,4177,4192,4208,4387,4402,4421,4436,4454,4471,4609,4627,4640,4641,4658,4659,4865,4882,4898,4899,4912,4913,5121,5141,5184,5185,5204,5205,5377,5396,5444,5445,5456,5457,5632,5654,5888,5911,8210,8242,8322,8336,8354,8368,8450,8464,8466,8483,8497,8499,8723,8753,8842,8857,8872,8891,8962,8977,8979,8993,9008,9010,10242,10282,10368,10370,10408,10410,10496,10537,10754,10792,10888,10890,10912,10914,11008,11051,12307,12323,12483,12496,12512,12531,12547,12560,12563,12577,12578,12594,12803,12817,12818,12832,12835,12849,13074,13089,13263,13277,13294,13308,15363,15423,15552,15555,15612,15615,15616,15677,15872,15934,16131,16188,16332,16335,16368,16371,16404,16468,16516,16528,16580,16592,16644,16656,16660,16709,16721,16725,17429,17489,17548,17561,17608,17629,17668,17681,17685,17729,17744,17748,18436,18508,18560,18564,18632,18636,18688,18761,19460,19528,19592,19596,19648,19652,19712,19789,20501,20549,20645,20656,20704,20725,20741,20752,20757,20801,20804,20820,21509,21521,21524,21568,21573,21585,21780,21825,21935,21947,21998,22010,23045,23135,23200,23205,23290,23295,23296,23387,24064,24158,24325,24410,24490,24495,24560,24565,24592,24688,24704,24720,24800,24816,24832,24929,26129,26231,26248,26265,26350,26367,26368,26471,26624,26728,26880,26985,28160,28270,28416,28527,28688,28768,28832,28848,28864,28880,28928,29041,30208,30326,30481,30566,30634,30651,30668,30685,31232,31354,31488,31611,31744,31868,32000,32125,32808,32840,32864,32936,32968,32992,33288,33312,33320,33418,33442,33450,33800,33856,33864,33932,33988,33996,34304,34438,34858,34892,34918,34978,35012,35054,35336,35362,35370,35458,35488,35496,35848,35908,35916,35972,36032,36040,36352,36494,36896,36928,36960,37040,37072,37104,37376,37522,37888,38036,38400,38550,39202,39236,39270,39355,39389,39423,39680,39835,40192,40349,40704,40863,41002,41050,41072,41098,41168,41210,41482,41504,41514,41602,41608,41640,42250,42320,42330,42415,42485,42495,42752,42919,43018,43042,43048,43136,43146,43170,43560,43615,43639,43650,43741,43765,44288,44461,44810,44885,44895,44965,45040,45050,45088,45136,45168,45200,45248,45280,45568,45746,46336,46517,46848,47031,47360,47545,47906,47957,47991,48025,48076,48110,48128,48316,48640,48830,49212,49228,49264,49292,49328,49404,49932,49968,49980,50127,50163,50175,50188,50240,50252,50308,50312,50376,50944,51143,51212,51268,51272,51328,51340,51396,51968,52171,52287,52296,52343,52356,52411,52467,53004,53043,53055,53187,53232,53244,53296,53312,53360,53392,53408,53472,54016,54227,54272,54484,55040,55255,55552,55769,55808,56026,56627,56644,56695,56729,56746,56814,56832,57054,57392,57424,57440,57472,57520,57552,58112,58339,58624,58853,58880,59110,59392,59624,60160,60395,60672,60909,60979,61013,61030,61064,61115,61149,61503,61535,61536,61584,61615,61647,62223,62256,62271,62403,62412,62460,62735,62800,62815,62885,62890,62970,62976,63222,63744,63993,64015,64085,64090,64160,64175,64245,64527,64563,64572,64704,64719,64755,65340,65370,65382,65433,65445,65475]
  | 11 => [384,385,392,393,416,417,426,427,448,449,460,461,496,497,510,511,576,578,580,582,592,594,597,599,704,706,716,718,752,754,765,767,832,835,836,839,848,851,853,854,896,899,904,907,928,931,937,938,1056,1058,1060,1062,1072,1075,1076,1079,1184,1188,1194,1198,1264,1268,1275,1279,1312,1314,1317,1319,1328,1331,1333,1334,1408,1413,1416,1421,1472,1477,1481,1484,2064,2065,2072,2073,2096,2099,2104,2107,2128,2133,2136,2141,2288,2295,2296,2303,2576,2577,2586,2587,2608,2611,2617,2618,2624,2628,2634,2638,2752,2758,2762,2764,3088,3089,3100,3101,3104,3106,3116,3118,3152,3157,3161,3164,3232,3238,3242,3244,3856,3857,3870,3871,3872,3874,3885,3887,3904,3908,3915,3919,3968,3975,3976,3983,4104,4106,4108,4111,4120,4122,4124,4127,4232,4248,4266,4282,4300,4316,4335,4351,4360,4362,4364,4367,4377,4379,4381,4382,4480,4497,4512,4529,4544,4561,4577,4592,6152,6160,6408,6417,6666,6672,6922,6929,7180,7184,7436,7441,7695,7697,7951,7952,8196,8197,8204,8207,8228,8229,8236,8239,8260,8277,8292,8309,8396,8415,8428,8447,8708,8709,8716,8719,8742,8743,8749,8750,8768,8784,8802,8818,8896,8914,8930,8944,9220,9248,9477,9504,9732,9762,9989,10018,11276,11296,11535,11554,11788,11810,12047,12064,12292,12293,12296,12298,12340,12341,12344,12346,12356,12373,12389,12404,12424,12442,12458,12472,13060,13061,13064,13066,13110,13111,13113,13115,13120,13136,13155,13171,13184,13203,13216,13235,13316,13360,13573,13616,13829,13875,14084,14131,14344,14384,14602,14643,14858,14896,15112,15155,16386,16387,16394,16399,16418,16435,16450,16451,16458,16463,16482,16499,16554,16575,16618,16639,16898,16960,17155,17216,17410,17411,17418,17423,17440,17456,17478,17479,17483,17486,17508,17524,17568,17588,17636,17648,17922,17988,18179,18244,18954,19008,19215,19268,19978,20036,20239,20288,20482,20483,20488,20492,20514,20531,20562,20563,20568,20572,20579,20594,20616,20636,20684,20696,20994,21072,21251,21328,21762,21763,21768,21772,21792,21808,21846,21847,21849,21853,21861,21877,21888,21909,21952,21973,22019,22101,22274,22357,22536,22608,22796,22869,23564,23632,23816,23893,25122,25152,25395,25424,25632,25668,25904,25941,27306,27328,27808,27852,29218,29264,29491,29504,29744,29764,29984,30037,30856,30960,32640,32767,32769,32771,32773,32783,32785,32819,32853,32895,32897,32899,32901,32911,32913,32947,32981,33023,33025,33152,33539,33664,34053,34176,34575,34696,34817,34819,34821,34831,34832,34864,34896,34936,34951,34953,34955,34957,34968,35000,35032,35056,35073,35208,35587,35720,36101,36232,36623,36736,37137,37248,37683,37792,38229,38336,38928,39048,39472,39594,40016,40140,40961,40963,40964,40972,40977,41011,41028,41068,41107,41121,41123,41124,41132,41137,41164,41188,41217,41376,41731,41888,41988,42144,42508,42666,43267,43434,43521,43523,43524,43532,43536,43568,43584,43626,43674,43686,43689,43691,43694,43706,43712,43754,43777,43946,44044,44192,44548,44714,45329,45472,45875,45952,46148,46320,47152,47240,47632,47786,48960,49151,49153,49154,49157,49162,49169,49186,49237,49258,49301,49322,49345,49346,49349,49354,49361,49378,49409,49600,49666,49856,50437,50624,50698,50892,51461,51660,51722,51904,52225,52226,52229,52234,52240,52256,52304,52332,52380,52384,52422,52425,52429,52430,52444,52460,52481,52684,52738,52940,53521,53696,53794,54000,54613,54656,55376,55432,56336,56524,57120,57343,57617,57840,57890,58048,58436,58528,59968,60074,60448,60620,61200,61439,61441,61442,61444,61448,61457,61474,61508,61560,61576,61620,61650,61665,61681,61682,61684,61688,61697,61936,61954,62192,62468,62704,63240,63487,63496,63728,64260,64511,64770,65023,65025,65279,65281,65282,65284,65288,65296,65312,65344,65407,65408,65471,65503,65519,65527,65531,65533,65534]
  | _ => []

def maskBit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem maskBit_xor (x y : Bool) : maskBit (x ^^ y) = maskBit x + maskBit y := by
  cases x <;> cases y <;> decide

theorem maskBit_and (x y : Bool) : maskBit (x && y) = maskBit x * maskBit y := by
  cases x <;> cases y <;> decide

theorem maskBit_injective : Function.Injective maskBit := by
  intro x y h
  cases x <;> cases y <;> first | rfl | contradiction | (norm_num [maskBit] at h)

def maskDot (x y : BitVec 16) : ZMod 2 :=
  maskBit (x.getLsbD 0) * maskBit (y.getLsbD 0) +
  maskBit (x.getLsbD 1) * maskBit (y.getLsbD 1) +
  maskBit (x.getLsbD 2) * maskBit (y.getLsbD 2) +
  maskBit (x.getLsbD 3) * maskBit (y.getLsbD 3) +
  maskBit (x.getLsbD 4) * maskBit (y.getLsbD 4) +
  maskBit (x.getLsbD 5) * maskBit (y.getLsbD 5) +
  maskBit (x.getLsbD 6) * maskBit (y.getLsbD 6) +
  maskBit (x.getLsbD 7) * maskBit (y.getLsbD 7) +
  maskBit (x.getLsbD 8) * maskBit (y.getLsbD 8) +
  maskBit (x.getLsbD 9) * maskBit (y.getLsbD 9) +
  maskBit (x.getLsbD 10) * maskBit (y.getLsbD 10) +
  maskBit (x.getLsbD 11) * maskBit (y.getLsbD 11) +
  maskBit (x.getLsbD 12) * maskBit (y.getLsbD 12) +
  maskBit (x.getLsbD 13) * maskBit (y.getLsbD 13) +
  maskBit (x.getLsbD 14) * maskBit (y.getLsbD 14) +
  maskBit (x.getLsbD 15) * maskBit (y.getLsbD 15)

def maskParity (x y : BitVec 16) : Bool :=
  (x.getLsbD 0 && y.getLsbD 0) ^^ (x.getLsbD 1 && y.getLsbD 1) ^^ (x.getLsbD 2 && y.getLsbD 2) ^^ (x.getLsbD 3 && y.getLsbD 3) ^^ (x.getLsbD 4 && y.getLsbD 4) ^^ (x.getLsbD 5 && y.getLsbD 5) ^^ (x.getLsbD 6 && y.getLsbD 6) ^^ (x.getLsbD 7 && y.getLsbD 7) ^^ (x.getLsbD 8 && y.getLsbD 8) ^^ (x.getLsbD 9 && y.getLsbD 9) ^^ (x.getLsbD 10 && y.getLsbD 10) ^^ (x.getLsbD 11 && y.getLsbD 11) ^^ (x.getLsbD 12 && y.getLsbD 12) ^^ (x.getLsbD 13 && y.getLsbD 13) ^^ (x.getLsbD 14 && y.getLsbD 14) ^^ (x.getLsbD 15 && y.getLsbD 15)

def maskWalshSign (x y : BitVec 16) : ℤ := if maskParity x y then -1 else 1

theorem maskDot_eq_parity (x y : BitVec 16) :
    maskBit (maskParity x y) = maskDot x y := by
  simp only [maskParity,maskDot,maskBit_xor,maskBit_and]

theorem maskDot_xor_left (x z y : BitVec 16) :
    maskDot (x ^^^ z) y = maskDot x y + maskDot z y := by
  simp only [maskDot,BitVec.getLsbD_xor,maskBit_xor]
  ring

theorem maskWalshSign_xor (x z y : BitVec 16) :
    maskWalshSign (x ^^^ z) y = maskWalshSign x y * maskWalshSign z y := by
  have h : maskParity (x ^^^ z) y = (maskParity x y ^^ maskParity z y) := by
    apply maskBit_injective
    rw [maskBit_xor,maskDot_eq_parity,maskDot_eq_parity,maskDot_eq_parity,maskDot_xor_left]
  unfold maskWalshSign
  rw [h]
  cases maskParity x y <;> cases maskParity z y <;> decide

def walshSeedCheck (i : ℕ) : Bool :=
  let L := walshSeedList i
  let tr := trieOfList L
  decide L.Nodup && decide (orbitRepresentative i ∈ L) &&
  L.all (fun x => decide (orbitIndex x = i) &&
    (List.range 11).all (fun g => trieMember 16 tr (orbitGenerator g x).toNat))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_0 : walshSeedCheck 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_29 : walshSeedCheck 29 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_1 : walshSeedCheck 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_15 : walshSeedCheck 15 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_5 : walshSeedCheck 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_6 : walshSeedCheck 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_28 : walshSeedCheck 28 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_2 : walshSeedCheck 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_3 : walshSeedCheck 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem walsh_seed_check_11 : walshSeedCheck 11 = true := by decide

theorem walsh_seed_checked (i : ℕ) (hi : i ∈ walshSeeds) :
    walshSeedCheck i = true := by
  simp [walshSeeds] at hi
  rcases hi with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> subst i
  · exact walsh_seed_check_0
  · exact walsh_seed_check_29
  · exact walsh_seed_check_1
  · exact walsh_seed_check_15
  · exact walsh_seed_check_5
  · exact walsh_seed_check_6
  · exact walsh_seed_check_28
  · exact walsh_seed_check_2
  · exact walsh_seed_check_3
  · exact walsh_seed_check_11

def walshBasisPair (b : ℕ) : ℕ × ℕ :=
  match b with
  | 0 => (0,0)
  | 1 => (0,29)
  | 2 => (0,1)
  | 3 => (0,15)
  | 4 => (0,5)
  | 5 => (0,6)
  | 6 => (0,28)
  | 7 => (0,2)
  | 8 => (0,3)
  | 9 => (0,11)
  | 10 => (29,1)
  | 11 => (29,15)
  | 12 => (29,6)
  | 13 => (29,28)
  | 14 => (29,2)
  | 15 => (29,3)
  | 16 => (29,11)
  | 17 => (1,1)
  | 18 => (1,15)
  | 19 => (1,5)
  | 20 => (1,6)
  | 21 => (1,28)
  | 22 => (1,2)
  | 23 => (1,3)
  | 24 => (1,11)
  | 25 => (15,15)
  | 26 => (15,6)
  | 27 => (15,28)
  | 28 => (5,2)
  | 29 => (28,28)
  | _ => (0,0)

def walshSeedValue (i j : ℕ) : ℤ :=
  match i with
  | 0 => ([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] : List ℤ)[j]?.getD 0
  | 29 => ([24,-8,8,-8,0,16,8,0,0,8,-8,4,-4,4,-4,16,0,-8,8,8,0,12,-4,-4,4,-8,0,4,12,20] : List ℤ)[j]?.getD 0
  | 1 => ([81,49,33,17,25,9,1,9,9,1,1,21,13,5,-3,9,-7,1,-15,1,-7,-3,-3,-19,-11,-15,-7,-11,-3,-27] : List ℤ)[j]?.getD 0
  | 15 => ([108,12,-4,12,-12,36,60,4,-12,12,12,24,0,-8,0,52,4,12,-4,-4,-12,16,0,0,24,12,4,-8,48,72] : List ℤ)[j]?.getD 0
  | 5 => ([144,16,16,16,0,64,-48,-16,0,0,16,-32,0,0,0,48,-16,16,16,16,0,32,0,0,-32,16,-16,0,0,96] : List ℤ)[j]?.getD 0
  | 6 => ([162,2,18,2,-6,-54,82,10,-6,-30,2,-26,-2,6,-2,90,10,2,18,18,-6,-18,-2,-2,-26,2,10,6,78,54] : List ℤ)[j]?.getD 0
  | 28 => ([216,-8,-24,-8,16,0,104,-16,16,8,-8,-4,4,-4,4,96,-16,-8,-24,-24,16,-12,4,4,-4,-8,-16,-4,116,108] : List ℤ)[j]?.getD 0
  | 2 => ([324,132,68,36,36,36,36,4,-12,-12,-12,12,-4,-4,12,-12,20,-12,52,-28,4,-4,-20,60,12,36,-12,12,-36,108] : List ℤ)[j]?.getD 0
  | 3 => ([648,136,72,72,8,72,8,-24,-24,8,-24,-88,-24,8,8,72,72,40,-24,8,8,-24,8,-24,40,-56,8,-24,-24,-216] : List ℤ)[j]?.getD 0
  | 11 => ([648,168,24,-88,0,-144,-104,-32,0,-8,-24,60,36,-4,-28,144,32,40,24,24,0,-12,4,68,28,8,0,-4,-12,108] : List ℤ)[j]?.getD 0
  | _ => 0

def walshBasisValue (i j : ℕ) : ℤ :=
  match i with
  | 0 => ([1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 1 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1] : List ℤ)[j]?.getD 0
  | 2 => ([0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 3 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 4 => ([0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 5 => ([0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 6 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0] : List ℤ)[j]?.getD 0
  | 7 => ([0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 8 => ([0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 9 => ([0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 10 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0] : List ℤ)[j]?.getD 0
  | 11 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,1,0,0,0,0,0,0,3,9] : List ℤ)[j]?.getD 0
  | 12 => ([0,0,0,0,0,0,8,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,3,0] : List ℤ)[j]?.getD 0
  | 13 => ([0,0,0,0,0,0,4,0,0,1,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,6,0] : List ℤ)[j]?.getD 0
  | 14 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,1,0,0,0,0,0,1,0,0] : List ℤ)[j]?.getD 0
  | 15 => ([0,0,0,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0] : List ℤ)[j]?.getD 0
  | 16 => ([0,0,0,0,0,0,4,0,0,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,5,0,1,0,0,0] : List ℤ)[j]?.getD 0
  | 17 => ([81,8,6,0,2,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 18 => ([0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 19 => ([0,0,0,4,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 20 => ([0,0,0,2,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0] : List ℤ)[j]?.getD 0
  | 21 => ([0,0,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0] : List ℤ)[j]?.getD 0
  | 22 => ([0,24,3,6,6,0,0,1,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 23 => ([0,0,12,5,6,18,8,2,0,2,0,0,0,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 24 => ([0,16,0,0,4,0,0,2,0,0,2,8,5,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0] : List ℤ)[j]?.getD 0
  | 25 => ([108,0,2,0,0,0,6,0,0,0,0,0,0,0,0,16,0,0,2,2,0,0,0,0,0,0,0,0,12,18] : List ℤ)[j]?.getD 0
  | 26 => ([0,0,0,0,0,0,24,1,0,0,0,0,0,0,0,9,1,0,0,0,0,0,0,0,0,0,1,0,18,0] : List ℤ)[j]?.getD 0
  | 27 => ([0,0,0,0,0,0,24,0,0,0,0,0,0,1,0,24,0,0,0,0,0,0,0,0,0,0,0,1,21,27] : List ℤ)[j]?.getD 0
  | 28 => ([0,0,8,0,3,9,0,0,0,3,0,0,0,2,0,0,0,0,4,0,1,4,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 29 => ([216,0,0,0,2,0,48,0,2,0,0,0,0,0,0,42,0,0,0,0,2,0,0,0,0,0,0,0,44,54] : List ℤ)[j]?.getD 0
  | _ => 0

def walshCertWeight (i j : ℕ) : ℤ :=
  match i with
  | 0 => ([15552,4416,1152,0,576,0,0,0,0,0,0,288,40,0,30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 1 => ([53136,3888,0,0,0,324,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 2 => ([0,0,0,0,0,0,648,0,0,162,0,0,0,0,0,432,0,0,0,54,0,216,0,0,0,0,0,0,0,1296] : List ℤ)[j]?.getD 0
  | 3 => ([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,126,0,0,0,0,0,216,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 4 => ([1881792,534336,129696,0,55416,0,0,0,180,0,0,30048,3136,0,4752,0,0,0,4848,0,2320,0,104,0,2400,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | _ => 0

def walshCertExpected (i j : ℕ) : ℤ :=
  match i with
  | 0 => ([1990656,681984,333312,112128,196608,55296,0,40192,37632,0,12288,141312,63488,15360,-8448,0,-31744,-12544,-19200,0,-9472,0,-3072,0,-9216,-1536,-1536,0,18432,0] : List ℤ)[j]?.getD 0
  | 1 => ([414720,248832,186624,124416,150336,108864,41472,82944,88128,57024,62208,124416,103680,72576,41472,103680,20736,62208,0,62208,25920,51840,41472,-20736,0,0,20736,10368,41472,-20736] : List ℤ)[j]?.getD 0
  | 2 => ([987552,-7776,-7776,-7776,-7776,75168,-7776,19872,-7776,-7776,-7776,-7776,-7776,6048,-7776,185760,19872,-7776,-7776,6048,-7776,6048,-7776,-7776,-7776,-7776,19872,6048,75168,406944] : List ℤ)[j]?.getD 0
  | 3 => ([361584,-53136,23472,14256,-3024,-53136,-35856,-1008,3024,-6480,6480,15120,-6192,-720,5616,59184,-16848,-7344,25488,3312,1008,-6192,2736,-21168,22032,-6480,-5904,-2736,-14256,73872] : List ℤ)[j]?.getD 0
  | 4 => ([240869376,70901760,38572032,14020608,22450176,6690816,0,5302272,4961280,0,1419264,16330752,8134656,2244608,-731136,0,-3416064,-731136,-1443840,0,-1058816,0,-731136,-731136,-731136,-731136,-731136,-772096,2230272,0] : List ℤ)[j]?.getD 0
  | _ => 0

def walshCertCoefficient (i j : ℕ) : ℤ :=
  match i with
  | 0 => ([51030,0,3568,528,-792,-1064,336,2532,-1756,1716,0,0,152,-88,0,38,0,-438,0,100,-152,0,240,44,-88,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 1 => ([53136,0,3888,0,324,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[j]?.getD 0
  | 2 => ([-285768,-32400,-8208,-47844,5346,-4428,-47628,-11934,5913,-7452,0,4590,-756,3834,-270,-189,0,2808,0,-270,756,0,-810,-297,324,540,0,270,0,0] : List ℤ)[j]?.getD 0
  | 3 => ([530712,22680,19152,25956,-12474,-31788,7452,25326,-13797,13068,0,-630,6084,-1386,630,441,0,-6552,0,630,-1764,0,1890,693,-756,0,0,-630,0,0] : List ℤ)[j]?.getD 0
  | 4 => ([12122784,193860,1791744,203412,-60228,-151456,184104,606392,-484364,372176,0,-38160,23208,-28612,-4640,3452,520,-34704,0,36120,-13808,520,62920,-2004,-22032,0,-1040,4640,10700,450] : List ℤ)[j]?.getD 0
  | _ => 0

def walshCertDenominator (c : ℕ) : ℤ :=
  match c with
  | 0 => 1
  | 1 => 1
  | 2 => 20
  | 3 => 20
  | 4 => 5
  | _ => 1

def walshSeedCompute (i : ℕ) (y : BitVec 16) : ℤ :=
  ((walshSeedList i).map (fun x => maskWalshSign x y)).sum

def walshBasisCompute (b : ℕ) (y : BitVec 16) : ℤ :=
  ((walshSeedList (walshBasisPair b).1).map
    (fun x => if orbitIndex (x ^^^ y) = (walshBasisPair b).2 then (1:ℤ) else 0)).sum

def seedValuesCheck (i : ℕ) : Bool :=
  (List.range 30).all fun j =>
    decide (walshSeedCompute i (orbitRepresentative j) = walshSeedValue i j)

def basisValuesCheck (b : ℕ) : Bool :=
  (List.range 30).all fun j =>
    decide (walshBasisCompute b (orbitRepresentative j) = walshBasisValue b j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_0 : seedValuesCheck 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_29 : seedValuesCheck 29 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_1 : seedValuesCheck 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_15 : seedValuesCheck 15 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_5 : seedValuesCheck 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_6 : seedValuesCheck 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_28 : seedValuesCheck 28 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_2 : seedValuesCheck 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_3 : seedValuesCheck 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem seed_values_11 : seedValuesCheck 11 = true := by decide

theorem seed_values_checked (i : ℕ) (hi : i ∈ walshSeeds) :
    seedValuesCheck i = true := by
  simp [walshSeeds] at hi
  rcases hi with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> subst i
  · exact seed_values_0
  · exact seed_values_29
  · exact seed_values_1
  · exact seed_values_15
  · exact seed_values_5
  · exact seed_values_6
  · exact seed_values_28
  · exact seed_values_2
  · exact seed_values_3
  · exact seed_values_11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_0 : basisValuesCheck 0 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_1 : basisValuesCheck 1 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_2 : basisValuesCheck 2 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_3 : basisValuesCheck 3 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_4 : basisValuesCheck 4 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_5 : basisValuesCheck 5 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_6 : basisValuesCheck 6 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_7 : basisValuesCheck 7 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_8 : basisValuesCheck 8 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_9 : basisValuesCheck 9 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_10 : basisValuesCheck 10 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_11 : basisValuesCheck 11 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_12 : basisValuesCheck 12 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_13 : basisValuesCheck 13 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_14 : basisValuesCheck 14 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_15 : basisValuesCheck 15 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_16 : basisValuesCheck 16 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_17 : basisValuesCheck 17 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_18 : basisValuesCheck 18 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_19 : basisValuesCheck 19 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_20 : basisValuesCheck 20 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_21 : basisValuesCheck 21 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_22 : basisValuesCheck 22 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_23 : basisValuesCheck 23 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_24 : basisValuesCheck 24 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_25 : basisValuesCheck 25 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_26 : basisValuesCheck 26 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_27 : basisValuesCheck 27 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_28 : basisValuesCheck 28 = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem basis_values_29 : basisValuesCheck 29 = true := by decide

theorem basis_values_checked (b : Fin 30) : basisValuesCheck b.val = true := by
  fin_cases b
  · exact basis_values_0
  · exact basis_values_1
  · exact basis_values_2
  · exact basis_values_3
  · exact basis_values_4
  · exact basis_values_5
  · exact basis_values_6
  · exact basis_values_7
  · exact basis_values_8
  · exact basis_values_9
  · exact basis_values_10
  · exact basis_values_11
  · exact basis_values_12
  · exact basis_values_13
  · exact basis_values_14
  · exact basis_values_15
  · exact basis_values_16
  · exact basis_values_17
  · exact basis_values_18
  · exact basis_values_19
  · exact basis_values_20
  · exact basis_values_21
  · exact basis_values_22
  · exact basis_values_23
  · exact basis_values_24
  · exact basis_values_25
  · exact basis_values_26
  · exact basis_values_27
  · exact basis_values_28
  · exact basis_values_29

theorem basis_seed_members (b : Fin 30) :
    (walshBasisPair b.val).1 ∈ walshSeeds ∧ (walshBasisPair b.val).2 ∈ walshSeeds := by
  fin_cases b <;> decide

theorem cert_den_nonzero (c : Fin 5) : walshCertDenominator c.val ≠ 0 := by
  fin_cases c <;> decide

/-- Integer pointwise reconstruction and spectral reconstruction of all
five certificates from the same 30 convolution basis functions. -/
theorem cert_pointwise_row (c : Fin 5) (i : Fin 30) :
    walshCertDenominator c.val * walshCertWeight c.val i.val =
      ∑ b : Fin 30, walshCertCoefficient c.val b.val * walshBasisValue b.val i.val := by
  fin_cases c <;> fin_cases i <;> decide

theorem cert_spectral_row (c : Fin 5) (i : Fin 30) :
    walshCertDenominator c.val * walshCertExpected c.val i.val =
      ∑ b : Fin 30, walshCertCoefficient c.val b.val *
        (walshSeedValue (walshBasisPair b.val).1 i.val *
          walshSeedValue (walshBasisPair b.val).2 i.val) := by
  fin_cases c <;> fin_cases i <;> decide

end Nightfall.GEv6
