module

public import Convolution.Cover.Mode

@[expose] public section
set_option autoImplicit false

/-! One orientation of the two inputs. Of the a left, b right and c
outside positions, send x, y and z respectively to the suffix. -/

namespace MSSC

structure Profile where
  a : Nat
  b : Nat
  c : Nat
  ordered : a ≤ b

theorem mode_half {u v : Nat} (h : v < u) (n : Nat) : 2*mode n u v ≤ n := by
  have e := mode_lower (by omega : 0 < u) n v
  have hn : v*(n+1) < u*(n+1) := Nat.mul_lt_mul_of_pos_right h (Nat.succ_pos _)
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := u+v)
  rw [Nat.mul_left_comm, Nat.add_mul u v (n+1)]
  omega

theorem binom_parts {n u v : Nat} (h : u+v=n) (a b : Nat) :
    binom n v * (a^u * b^v) ≤ (a+b)^n := by
  simpa only [show n-v=u by omega] using binom_term n a b v

/-- The compared rank is the size of the requested union. -/
inductive Band where
  | b001 | b002 | b003 | b004 | b005 | b006 | b007 | b008
  | b009 | b010 | b011 | b012 | b013 | b014 | b015 | b016
  | b017 | b018 | b019 | b020 | b021 | b022 | b023 | b024
  | b025 | b026 | b027 | b028 | b029 | b030 | b031 | b032
  | b033 | b034 | b035 | b036 | b037 | b038 | b039 | b040
  | b041 | b042 | b043 | b044 | b045 | b046 | b047 | b048
  | b049 | b050 | b051 | b052 | b053 | b054 | b055 | b056
  | b057 | b058 | b059 | b060 | b061 | b062 | b063 | b064
  | b065 | b066 | b067 | b068 | b069 | b070 | b071 | b072
  | b073 | b074 | b075 | b076 | b077 | b078 | b079 | b080
  | b081 | b082 | b083 | b084 | b085 | b086 | b087 | b088
  | b089 | b090 | b091 | b092 | b093 | b094 | b095 | b096
  | b097 | b098 | b099 | b100 | b101 | b102 | b103 | b104
  | b105 | b106 | b107 | b108 | b109 | b110

structure Bias where
  a₀ : Nat
  a₁ : Nat
  b₀ : Nat
  b₁ : Nat
  c₀ : Nat
  c₁ : Nat
  lo : Nat
  ld : Nat
  hi : Nat
  hd : Nat
  U : Nat
  V : Nat
  P : Nat
  Q : Nat

def Band.bias : Band → Bias
  | .b001 => ⟨323,179,417,134,203,185,0,1,777,1181,802960,604065,534160,192928⟩
  | .b002 => ⟨430,227,3,1,355,311,777,1181,1419,2147,819368,603457,541444,191445⟩
  | .b003 => ⟨311,162,295,99,359,313,1419,2147,1896,2863,825958,599737,545348,191551⟩
  | .b004 => ⟨477,247,431,145,286,249,1896,2863,1914,2887,829304,597421,547148,191627⟩
  | .b005 => ⟨343,177,469,158,377,328,1914,2887,1232,1857,831361,595918,548169,191667⟩
  | .b006 => ⟨101,52,519,175,330,287,1232,1857,2507,3777,832767,594866,548833,191692⟩
  | .b007 => ⟨389,200,83,28,199,173,2507,3777,1075,1619,833666,594153,549256,191713⟩
  | .b008 => ⟨483,248,477,161,413,359,1075,1619,1685,2537,834496,593526,549616,191721⟩
  | .b009 => ⟨343,176,548,185,145,126,1685,2537,2258,3399,834958,593134,549833,191736⟩
  | .b010 => ⟨236,121,459,155,351,305,2258,3399,2572,3871,835477,592726,550057,191744⟩
  | .b011 => ⟨525,269,225,76,61,53,2572,3871,1757,2644,835888,592413,550226,191746⟩
  | .b012 => ⟨367,188,524,177,335,291,1757,2644,537,808,836086,592220,550326,191758⟩
  | .b013 => ⟨84,43,512,173,381,331,537,808,1778,2675,836510,591916,550487,191755⟩
  | .b014 => ⟨379,194,367,124,175,152,1778,2675,2177,3275,836603,591798,550542,191766⟩
  | .b015 => ⟨383,196,219,74,403,350,2177,3275,1531,2303,836781,591644,550618,191770⟩
  | .b016 => ⟨391,200,503,170,213,185,1531,2303,966,1453,837065,591444,550725,191768⟩
  | .b017 => ⟨219,112,358,121,365,317,966,1453,2347,3530,837200,591326,550785,191772⟩
  | .b018 => ⟨307,157,287,97,395,343,2347,3530,1135,1707,837252,591258,550813,191778⟩
  | .b019 => ⟨403,206,565,191,403,350,1135,1707,1800,2707,837521,591075,550911,191774⟩
  | .b020 => ⟨45,23,423,143,38,33,1800,2707,2356,3543,837610,590993,550947,191777⟩
  | .b021 => ⟨409,209,491,166,365,317,2356,3543,133,200,837758,590870,551010,191779⟩
  | .b022 => ⟨409,209,281,95,395,343,133,200,2567,3860,837777,590841,551020,191782⟩
  | .b023 => ⟨366,187,210,71,395,343,2567,3860,137,206,837874,590762,551061,191784⟩
  | .b024 => ⟨231,118,139,47,395,343,137,206,2500,3759,837997,590678,551103,191782⟩
  | .b025 => ⟨323,165,349,118,319,277,2500,3759,1829,2750,838022,590625,551123,191789⟩
  | .b026 => ⟨464,237,139,47,167,145,1829,2750,2564,3855,838089,590582,551145,191787⟩
  | .b027 => ⟨421,215,553,187,372,323,2564,3855,1009,1517,838193,590508,551184,191786⟩
  | .b028 => ⟨325,166,488,165,402,349,1009,1517,1166,1753,838139,590509,551175,191794⟩
  | .b029 => ⟨425,217,482,163,281,244,1166,1753,1031,1550,838346,590371,551247,191790⟩
  | .b030 => ⟨284,145,275,93,296,257,1031,1550,1786,2685,838372,590355,551257,191790⟩
  | .b031 => ⟨143,73,479,162,167,145,1786,2685,1653,2485,838464,590287,551288,191788⟩
  | .b032 => ⟨382,195,479,162,296,257,1653,2485,455,684,838496,590255,551306,191791⟩
  | .b033 => ⟨525,268,343,116,296,257,455,684,153,230,838520,590213,551318,191795⟩
  | .b034 => ⟨531,271,68,23,205,178,153,230,463,696,838644,590140,551360,191791⟩
  | .b035 => ⟨145,74,68,23,167,145,463,696,2490,3743,838670,590112,551371,191792⟩
  | .b036 => ⟨341,174,541,183,205,178,2490,3743,2510,3773,838762,590052,551402,191790⟩
  | .b037 => ⟨339,173,68,23,220,191,2510,3773,2530,3803,838709,590071,551391,191795⟩
  | .b038 => ⟨437,223,68,23,425,369,2530,3803,956,1437,838761,590017,551413,191798⟩
  | .b039 => ⟨49,25,405,137,296,257,956,1437,2087,3137,838858,589963,551441,191793⟩
  | .b040 => ⟨49,25,473,160,129,112,2087,3137,2264,3403,838871,589942,551451,191796⟩
  | .b041 => ⟨292,149,68,23,417,362,2264,3403,2606,3917,838811,589963,551435,191801⟩
  | .b042 => ⟨496,253,201,68,296,257,2606,3917,1805,2713,839010,589853,551496,191792⟩
  | .b043 => ⟨492,251,405,137,91,79,1805,2713,1157,1739,838936,589881,551479,191798⟩
  | .b044 => ⟨398,203,201,68,296,257,1157,1739,2497,3753,839067,589793,551521,191795⟩
  | .b045 => ⟨394,201,541,183,91,79,2497,3753,2179,3275,838983,589819,551501,191803⟩
  | .b046 => ⟨445,227,337,114,235,204,2179,3275,1857,2791,839018,589805,551513,191801⟩
  | .b047 => ⟨251,128,600,203,129,112,1857,2791,340,511,839184,589703,551564,191795⟩
  | .b048 => ⟨251,128,467,158,220,191,340,511,1883,2830,839195,589686,551570,191797⟩
  | .b049 => ⟨449,229,470,159,91,79,1883,2830,517,777,839152,589689,551565,191803⟩
  | .b050 => ⟨451,230,201,68,220,191,517,777,2255,3389,839212,589639,551587,191803⟩
  | .b051 => ⟨504,257,467,158,220,191,2255,3389,873,1312,839271,589606,551606,191801⟩
  | .b052 => ⟨353,180,600,203,417,362,873,1312,2460,3697,839273,589609,551605,191800⟩
  | .b053 => ⟨353,180,467,158,379,329,2460,3697,2476,3721,839281,589596,551610,191802⟩
  | .b054 => ⟨202,103,467,158,235,204,2476,3721,356,535,839310,589565,551623,191803⟩
  | .b055 => ⟨455,232,467,158,379,329,356,535,1613,2424,839336,589537,551632,191804⟩
  | .b056 => ⟨51,26,464,157,417,362,1613,2424,1985,2983,839424,589488,551661,191801⟩
  | .b057 => ⟨359,183,529,179,349,303,1985,2983,2361,3548,839501,589423,551691,191802⟩
  | .b058 => ⟨304,155,467,158,303,263,2361,3548,2560,3847,839378,589492,551653,191807⟩
  | .b059 => ⟨410,209,331,112,235,204,2560,3847,1289,1937,839502,589415,551693,191803⟩
  | .b060 => ⟨257,131,529,179,417,362,1289,1937,2596,3901,839544,589379,551709,191804⟩
  | .b061 => ⟨410,209,464,157,197,171,2596,3901,1494,2245,839518,589390,551702,191806⟩
  | .b062 => ⟨363,185,263,89,417,362,1494,2245,2069,3109,839644,589311,551741,191802⟩
  | .b063 => ⟨104,53,591,200,417,362,2069,3109,1705,2562,839680,589282,551757,191802⟩
  | .b064 => ⟨361,184,529,179,250,217,1705,2562,2481,3728,839610,589308,551738,191808⟩
  | .b065 => ⟨367,187,523,177,91,79,2481,3728,577,867,839781,589205,551791,191802⟩
  | .b066 => ⟨157,80,393,133,379,329,577,867,2326,3495,839769,589205,551791,191804⟩
  | .b067 => ⟨261,133,263,89,235,204,2326,3495,2149,3229,839773,589174,551798,191809⟩
  | .b068 => ⟨316,161,588,199,417,362,2149,3229,2559,3845,839857,589129,551825,191805⟩
  | .b069 => ⟨418,213,263,89,303,263,2559,3845,794,1193,839792,589154,551806,191810⟩
  | .b070 => ⟨422,215,588,199,341,296,794,1193,1001,1504,839887,589098,551839,191807⟩
  | .b071 => ⟨316,161,393,133,197,171,1001,1504,404,607,839892,589075,551843,191810⟩
  | .b072 => ⟨422,215,393,133,197,171,404,607,2446,3675,839923,589042,551857,191812⟩
  | .b073 => ⟨320,163,65,22,144,125,2446,3675,1646,2473,840029,588983,551889,191807⟩
  | .b074 => ⟨267,136,65,22,341,296,1646,2473,1662,2497,840053,588958,551900,191809⟩
  | .b075 => ⟨485,247,517,175,379,329,1662,2497,1049,1576,840150,588894,551930,191806⟩
  | .b076 => ⟨479,244,588,199,303,263,1049,1576,2331,3502,840061,588914,551913,191816⟩
  | .b077 => ⟨108,55,582,197,341,296,2331,3502,2357,3541,840199,588839,551952,191810⟩
  | .b078 => ⟨161,82,65,22,53,46,2357,3541,2168,3257,840152,588851,551942,191814⟩
  | .b079 => ⟨218,111,322,109,144,125,2168,3257,1975,2967,840314,588745,551996,191810⟩
  | .b080 => ⟨381,194,387,131,356,309,1975,2967,2445,3673,840310,588739,551997,191812⟩
  | .b081 => ⟨383,195,579,196,356,309,2445,3673,1352,2031,840374,588689,552018,191812⟩
  | .b082 => ⟨328,167,387,131,409,355,1352,2031,1143,1717,840394,588650,552031,191816⟩
  | .b083 => ⟨277,141,192,65,144,125,1143,1717,464,697,840533,588558,552078,191813⟩
  | .b084 => ⟨499,254,192,65,409,355,464,697,1651,2480,840550,588539,552083,191814⟩
  | .b085 => ⟨497,253,257,87,333,289,1651,2480,1681,2525,840530,588533,552082,191818⟩
  | .b086 => ⟨222,113,449,152,386,335,1681,2525,2203,3309,840601,588469,552108,191819⟩
  | .b087 => ⟨279,142,192,65,280,243,2203,3309,2249,3378,840669,588413,552133,191820⟩
  | .b088 => ⟨283,144,127,43,53,46,2249,3378,2556,3839,840820,588309,552183,191817⟩
  | .b089 => ⟨401,204,505,171,356,309,2556,3839,524,787,840956,588206,552229,191816⟩
  | .b090 => ⟨344,175,443,150,303,263,524,787,2154,3235,841006,588135,552256,191823⟩
  | .b091 => ⟨521,265,189,64,356,309,2154,3235,1110,1667,841115,588053,552293,191822⟩
  | .b092 => ⟨405,206,505,171,280,243,1110,1667,2298,3451,841138,588012,552303,191825⟩
  | .b093 => ⟨409,208,440,149,401,348,2298,3451,1493,2242,841255,587918,552345,191825⟩
  | .b094 => ⟨533,271,375,127,280,243,1493,2242,2498,3751,841411,587794,552400,191826⟩
  | .b095 => ⟨179,91,499,169,295,256,2498,3751,329,494,841516,587697,552438,191828⟩
  | .b096 => ⟨490,249,431,146,386,335,329,494,2447,3674,841778,587513,552524,191823⟩
  | .b097 => ⟨185,94,431,146,401,348,2447,3674,1129,1695,841895,587388,552572,191829⟩
  | .b098 => ⟨250,127,552,187,416,361,1129,1695,824,1237,842070,587229,552633,191832⟩
  | .b099 => ⟨443,225,428,145,325,282,824,1237,2311,3469,842238,587074,552694,191836⟩
  | .b100 => ⟨321,163,183,62,68,59,2311,3469,1076,1615,842447,586867,552771,191842⟩
  | .b101 => ⟨266,135,422,143,416,361,1076,1615,667,1001,842843,586533,552910,191845⟩
  | .b102 => ⟨485,246,593,201,325,282,667,1001,1872,2809,843242,586231,553035,191840⟩
  | .b103 => ⟨428,217,59,20,68,59,1872,2809,1849,2774,843618,585866,553170,191850⟩
  | .b104 => ⟨517,262,59,20,409,355,1849,2774,2,3,844110,585350,553381,191876⟩
  | .b105 => ⟨235,119,174,59,401,348,2,3,2436,3653,844744,584791,553560,191875⟩
  | .b106 => ⟨409,207,351,119,349,303,2436,3653,1555,2331,845524,583882,553857,191922⟩
  | .b107 => ⟨447,226,528,179,206,179,1555,2331,851,1275,846801,582482,554313,191980⟩
  | .b108 => ⟨301,152,419,142,285,248,851,1275,1648,2467,848702,580260,554971,192082⟩
  | .b109 => ⟨526,265,487,165,352,307,1648,2467,1731,2587,852313,576156,556059,192229⟩
  | .b110 => ⟨2,1,587,199,385,339,1731,2587,1,1,866596,560153,559003,192537⟩

theorem Band.a_half (j : Band) : j.bias.a₁ < j.bias.a₀ := by cases j <;> decide

theorem Band.a_pos (j : Band) : 0 < j.bias.a₀ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.a_half

theorem Band.b_half (j : Band) : j.bias.b₁ < j.bias.b₀ := by cases j <;> decide

theorem Band.b_pos (j : Band) : 0 < j.bias.b₀ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.b_half

theorem Band.c_half (j : Band) : j.bias.c₁ < j.bias.c₀ := by cases j <;> decide

theorem Band.c_pos (j : Band) : 0 < j.bias.c₀ := Nat.lt_of_le_of_lt (Nat.zero_le _) j.c_half

namespace Profile

def n (t : Profile) := t.a+t.b+t.c

def band (t : Profile) : Band :=
  if 2424*(t.a+t.b) ≤ 1613*t.n then
    if 1517*(t.a+t.b) ≤ 1009*t.n then
      if 2675*(t.a+t.b) ≤ 1778*t.n then
        if 3777*(t.a+t.b) ≤ 2507*t.n then
          if 2863*(t.a+t.b) ≤ 1896*t.n then
            if 1181*(t.a+t.b) ≤ 777*t.n then
              .b001
            else
              if 2147*(t.a+t.b) ≤ 1419*t.n then .b002 else .b003
          else
            if 2887*(t.a+t.b) ≤ 1914*t.n then
              .b004
            else
              if 1857*(t.a+t.b) ≤ 1232*t.n then .b005 else .b006
        else
          if 3399*(t.a+t.b) ≤ 2258*t.n then
            if 1619*(t.a+t.b) ≤ 1075*t.n then
              .b007
            else
              if 2537*(t.a+t.b) ≤ 1685*t.n then .b008 else .b009
          else
            if 2644*(t.a+t.b) ≤ 1757*t.n then
              if 3871*(t.a+t.b) ≤ 2572*t.n then .b010 else .b011
            else
              if 808*(t.a+t.b) ≤ 537*t.n then .b012 else .b013
      else
        if 3543*(t.a+t.b) ≤ 2356*t.n then
          if 1453*(t.a+t.b) ≤ 966*t.n then
            if 3275*(t.a+t.b) ≤ 2177*t.n then
              .b014
            else
              if 2303*(t.a+t.b) ≤ 1531*t.n then .b015 else .b016
          else
            if 1707*(t.a+t.b) ≤ 1135*t.n then
              if 3530*(t.a+t.b) ≤ 2347*t.n then .b017 else .b018
            else
              if 2707*(t.a+t.b) ≤ 1800*t.n then .b019 else .b020
        else
          if 206*(t.a+t.b) ≤ 137*t.n then
            if 200*(t.a+t.b) ≤ 133*t.n then
              .b021
            else
              if 3860*(t.a+t.b) ≤ 2567*t.n then .b022 else .b023
          else
            if 2750*(t.a+t.b) ≤ 1829*t.n then
              if 3759*(t.a+t.b) ≤ 2500*t.n then .b024 else .b025
            else
              if 3855*(t.a+t.b) ≤ 2564*t.n then .b026 else .b027
    else
      if 3917*(t.a+t.b) ≤ 2606*t.n then
        if 696*(t.a+t.b) ≤ 463*t.n then
          if 2685*(t.a+t.b) ≤ 1786*t.n then
            if 1753*(t.a+t.b) ≤ 1166*t.n then
              .b028
            else
              if 1550*(t.a+t.b) ≤ 1031*t.n then .b029 else .b030
          else
            if 684*(t.a+t.b) ≤ 455*t.n then
              if 2485*(t.a+t.b) ≤ 1653*t.n then .b031 else .b032
            else
              if 230*(t.a+t.b) ≤ 153*t.n then .b033 else .b034
        else
          if 3803*(t.a+t.b) ≤ 2530*t.n then
            if 3743*(t.a+t.b) ≤ 2490*t.n then
              .b035
            else
              if 3773*(t.a+t.b) ≤ 2510*t.n then .b036 else .b037
          else
            if 3137*(t.a+t.b) ≤ 2087*t.n then
              if 1437*(t.a+t.b) ≤ 956*t.n then .b038 else .b039
            else
              if 3403*(t.a+t.b) ≤ 2264*t.n then .b040 else .b041
      else
        if 2830*(t.a+t.b) ≤ 1883*t.n then
          if 3753*(t.a+t.b) ≤ 2497*t.n then
            if 2713*(t.a+t.b) ≤ 1805*t.n then
              .b042
            else
              if 1739*(t.a+t.b) ≤ 1157*t.n then .b043 else .b044
          else
            if 2791*(t.a+t.b) ≤ 1857*t.n then
              if 3275*(t.a+t.b) ≤ 2179*t.n then .b045 else .b046
            else
              if 511*(t.a+t.b) ≤ 340*t.n then .b047 else .b048
        else
          if 1312*(t.a+t.b) ≤ 873*t.n then
            if 777*(t.a+t.b) ≤ 517*t.n then
              .b049
            else
              if 3389*(t.a+t.b) ≤ 2255*t.n then .b050 else .b051
          else
            if 3721*(t.a+t.b) ≤ 2476*t.n then
              if 3697*(t.a+t.b) ≤ 2460*t.n then .b052 else .b053
            else
              if 535*(t.a+t.b) ≤ 356*t.n then .b054 else .b055
  else
    if 1717*(t.a+t.b) ≤ 1143*t.n then
      if 3845*(t.a+t.b) ≤ 2559*t.n then
        if 2245*(t.a+t.b) ≤ 1494*t.n then
          if 3847*(t.a+t.b) ≤ 2560*t.n then
            if 2983*(t.a+t.b) ≤ 1985*t.n then
              .b056
            else
              if 3548*(t.a+t.b) ≤ 2361*t.n then .b057 else .b058
          else
            if 1937*(t.a+t.b) ≤ 1289*t.n then
              .b059
            else
              if 3901*(t.a+t.b) ≤ 2596*t.n then .b060 else .b061
        else
          if 3728*(t.a+t.b) ≤ 2481*t.n then
            if 3109*(t.a+t.b) ≤ 2069*t.n then
              .b062
            else
              if 2562*(t.a+t.b) ≤ 1705*t.n then .b063 else .b064
          else
            if 3495*(t.a+t.b) ≤ 2326*t.n then
              if 867*(t.a+t.b) ≤ 577*t.n then .b065 else .b066
            else
              if 3229*(t.a+t.b) ≤ 2149*t.n then .b067 else .b068
      else
        if 1576*(t.a+t.b) ≤ 1049*t.n then
          if 607*(t.a+t.b) ≤ 404*t.n then
            if 1193*(t.a+t.b) ≤ 794*t.n then
              .b069
            else
              if 1504*(t.a+t.b) ≤ 1001*t.n then .b070 else .b071
          else
            if 2473*(t.a+t.b) ≤ 1646*t.n then
              if 3675*(t.a+t.b) ≤ 2446*t.n then .b072 else .b073
            else
              if 2497*(t.a+t.b) ≤ 1662*t.n then .b074 else .b075
        else
          if 3257*(t.a+t.b) ≤ 2168*t.n then
            if 3502*(t.a+t.b) ≤ 2331*t.n then
              .b076
            else
              if 3541*(t.a+t.b) ≤ 2357*t.n then .b077 else .b078
          else
            if 3673*(t.a+t.b) ≤ 2445*t.n then
              if 2967*(t.a+t.b) ≤ 1975*t.n then .b079 else .b080
            else
              if 2031*(t.a+t.b) ≤ 1352*t.n then .b081 else .b082
    else
      if 3674*(t.a+t.b) ≤ 2447*t.n then
        if 787*(t.a+t.b) ≤ 524*t.n then
          if 2525*(t.a+t.b) ≤ 1681*t.n then
            if 697*(t.a+t.b) ≤ 464*t.n then
              .b083
            else
              if 2480*(t.a+t.b) ≤ 1651*t.n then .b084 else .b085
          else
            if 3378*(t.a+t.b) ≤ 2249*t.n then
              if 3309*(t.a+t.b) ≤ 2203*t.n then .b086 else .b087
            else
              if 3839*(t.a+t.b) ≤ 2556*t.n then .b088 else .b089
        else
          if 3451*(t.a+t.b) ≤ 2298*t.n then
            if 3235*(t.a+t.b) ≤ 2154*t.n then
              .b090
            else
              if 1667*(t.a+t.b) ≤ 1110*t.n then .b091 else .b092
          else
            if 3751*(t.a+t.b) ≤ 2498*t.n then
              if 2242*(t.a+t.b) ≤ 1493*t.n then .b093 else .b094
            else
              if 494*(t.a+t.b) ≤ 329*t.n then .b095 else .b096
      else
        if 2774*(t.a+t.b) ≤ 1849*t.n then
          if 3469*(t.a+t.b) ≤ 2311*t.n then
            if 1695*(t.a+t.b) ≤ 1129*t.n then
              .b097
            else
              if 1237*(t.a+t.b) ≤ 824*t.n then .b098 else .b099
          else
            if 1001*(t.a+t.b) ≤ 667*t.n then
              if 1615*(t.a+t.b) ≤ 1076*t.n then .b100 else .b101
            else
              if 2809*(t.a+t.b) ≤ 1872*t.n then .b102 else .b103
        else
          if 2331*(t.a+t.b) ≤ 1555*t.n then
            if 3*(t.a+t.b) ≤ 2*t.n then
              .b104
            else
              if 3653*(t.a+t.b) ≤ 2436*t.n then .b105 else .b106
          else
            if 2467*(t.a+t.b) ≤ 1648*t.n then
              if 1275*(t.a+t.b) ≤ 851*t.n then .b107 else .b108
            else
              if 2587*(t.a+t.b) ≤ 1731*t.n then .b109 else .b110

def bias (t : Profile) := t.band.bias

private theorem within {g : Band → Prop} {p : Prop} [Decidable p] {u v : Band}
    (left : p → g u) (right : ¬ p → g v) : g (if p then u else v) := by
  split
  · exact left ‹p›
  · exact right ‹¬ p›

theorem region (t : Profile) :
    t.bias.lo*t.n ≤ t.bias.ld*(t.a+t.b) ∧ t.bias.hd*(t.a+t.b) ≤ t.bias.hi*t.n := by
  let good (j : Band) := j.bias.lo*t.n ≤ j.bias.ld*(t.a+t.b) ∧
                         j.bias.hd*(t.a+t.b) ≤ j.bias.hi*t.n
  have start : 0*t.n ≤ 1*(t.a+t.b) := by simp
  have stop : 1*(t.a+t.b) ≤ 1*t.n := by simp [n]
  change good t.band
  unfold band
  exact within
    (fun p55 => within
      (fun p27 => within
        (fun p13 => within
          (fun p6 => within
            (fun p3 => within
              (fun p1 => ⟨start, p1⟩)
              (fun p1 => within
                (fun p2 => ⟨Nat.le_of_not_ge p1, p2⟩)
                (fun p2 => ⟨Nat.le_of_not_ge p2, p3⟩)))
            (fun p3 => within
              (fun p4 => ⟨Nat.le_of_not_ge p3, p4⟩)
              (fun p4 => within
                (fun p5 => ⟨Nat.le_of_not_ge p4, p5⟩)
                (fun p5 => ⟨Nat.le_of_not_ge p5, p6⟩))))
          (fun p6 => within
            (fun p9 => within
              (fun p7 => ⟨Nat.le_of_not_ge p6, p7⟩)
              (fun p7 => within
                (fun p8 => ⟨Nat.le_of_not_ge p7, p8⟩)
                (fun p8 => ⟨Nat.le_of_not_ge p8, p9⟩)))
            (fun p9 => within
              (fun p11 => within
                (fun p10 => ⟨Nat.le_of_not_ge p9, p10⟩)
                (fun p10 => ⟨Nat.le_of_not_ge p10, p11⟩))
              (fun p11 => within
                (fun p12 => ⟨Nat.le_of_not_ge p11, p12⟩)
                (fun p12 => ⟨Nat.le_of_not_ge p12, p13⟩)))))
        (fun p13 => within
          (fun p20 => within
            (fun p16 => within
              (fun p14 => ⟨Nat.le_of_not_ge p13, p14⟩)
              (fun p14 => within
                (fun p15 => ⟨Nat.le_of_not_ge p14, p15⟩)
                (fun p15 => ⟨Nat.le_of_not_ge p15, p16⟩)))
            (fun p16 => within
              (fun p18 => within
                (fun p17 => ⟨Nat.le_of_not_ge p16, p17⟩)
                (fun p17 => ⟨Nat.le_of_not_ge p17, p18⟩))
              (fun p18 => within
                (fun p19 => ⟨Nat.le_of_not_ge p18, p19⟩)
                (fun p19 => ⟨Nat.le_of_not_ge p19, p20⟩))))
          (fun p20 => within
            (fun p23 => within
              (fun p21 => ⟨Nat.le_of_not_ge p20, p21⟩)
              (fun p21 => within
                (fun p22 => ⟨Nat.le_of_not_ge p21, p22⟩)
                (fun p22 => ⟨Nat.le_of_not_ge p22, p23⟩)))
            (fun p23 => within
              (fun p25 => within
                (fun p24 => ⟨Nat.le_of_not_ge p23, p24⟩)
                (fun p24 => ⟨Nat.le_of_not_ge p24, p25⟩))
              (fun p25 => within
                (fun p26 => ⟨Nat.le_of_not_ge p25, p26⟩)
                (fun p26 => ⟨Nat.le_of_not_ge p26, p27⟩))))))
      (fun p27 => within
        (fun p41 => within
          (fun p34 => within
            (fun p30 => within
              (fun p28 => ⟨Nat.le_of_not_ge p27, p28⟩)
              (fun p28 => within
                (fun p29 => ⟨Nat.le_of_not_ge p28, p29⟩)
                (fun p29 => ⟨Nat.le_of_not_ge p29, p30⟩)))
            (fun p30 => within
              (fun p32 => within
                (fun p31 => ⟨Nat.le_of_not_ge p30, p31⟩)
                (fun p31 => ⟨Nat.le_of_not_ge p31, p32⟩))
              (fun p32 => within
                (fun p33 => ⟨Nat.le_of_not_ge p32, p33⟩)
                (fun p33 => ⟨Nat.le_of_not_ge p33, p34⟩))))
          (fun p34 => within
            (fun p37 => within
              (fun p35 => ⟨Nat.le_of_not_ge p34, p35⟩)
              (fun p35 => within
                (fun p36 => ⟨Nat.le_of_not_ge p35, p36⟩)
                (fun p36 => ⟨Nat.le_of_not_ge p36, p37⟩)))
            (fun p37 => within
              (fun p39 => within
                (fun p38 => ⟨Nat.le_of_not_ge p37, p38⟩)
                (fun p38 => ⟨Nat.le_of_not_ge p38, p39⟩))
              (fun p39 => within
                (fun p40 => ⟨Nat.le_of_not_ge p39, p40⟩)
                (fun p40 => ⟨Nat.le_of_not_ge p40, p41⟩)))))
        (fun p41 => within
          (fun p48 => within
            (fun p44 => within
              (fun p42 => ⟨Nat.le_of_not_ge p41, p42⟩)
              (fun p42 => within
                (fun p43 => ⟨Nat.le_of_not_ge p42, p43⟩)
                (fun p43 => ⟨Nat.le_of_not_ge p43, p44⟩)))
            (fun p44 => within
              (fun p46 => within
                (fun p45 => ⟨Nat.le_of_not_ge p44, p45⟩)
                (fun p45 => ⟨Nat.le_of_not_ge p45, p46⟩))
              (fun p46 => within
                (fun p47 => ⟨Nat.le_of_not_ge p46, p47⟩)
                (fun p47 => ⟨Nat.le_of_not_ge p47, p48⟩))))
          (fun p48 => within
            (fun p51 => within
              (fun p49 => ⟨Nat.le_of_not_ge p48, p49⟩)
              (fun p49 => within
                (fun p50 => ⟨Nat.le_of_not_ge p49, p50⟩)
                (fun p50 => ⟨Nat.le_of_not_ge p50, p51⟩)))
            (fun p51 => within
              (fun p53 => within
                (fun p52 => ⟨Nat.le_of_not_ge p51, p52⟩)
                (fun p52 => ⟨Nat.le_of_not_ge p52, p53⟩))
              (fun p53 => within
                (fun p54 => ⟨Nat.le_of_not_ge p53, p54⟩)
                (fun p54 => ⟨Nat.le_of_not_ge p54, p55⟩)))))))
    (fun p55 => within
      (fun p82 => within
        (fun p68 => within
          (fun p61 => within
            (fun p58 => within
              (fun p56 => ⟨Nat.le_of_not_ge p55, p56⟩)
              (fun p56 => within
                (fun p57 => ⟨Nat.le_of_not_ge p56, p57⟩)
                (fun p57 => ⟨Nat.le_of_not_ge p57, p58⟩)))
            (fun p58 => within
              (fun p59 => ⟨Nat.le_of_not_ge p58, p59⟩)
              (fun p59 => within
                (fun p60 => ⟨Nat.le_of_not_ge p59, p60⟩)
                (fun p60 => ⟨Nat.le_of_not_ge p60, p61⟩))))
          (fun p61 => within
            (fun p64 => within
              (fun p62 => ⟨Nat.le_of_not_ge p61, p62⟩)
              (fun p62 => within
                (fun p63 => ⟨Nat.le_of_not_ge p62, p63⟩)
                (fun p63 => ⟨Nat.le_of_not_ge p63, p64⟩)))
            (fun p64 => within
              (fun p66 => within
                (fun p65 => ⟨Nat.le_of_not_ge p64, p65⟩)
                (fun p65 => ⟨Nat.le_of_not_ge p65, p66⟩))
              (fun p66 => within
                (fun p67 => ⟨Nat.le_of_not_ge p66, p67⟩)
                (fun p67 => ⟨Nat.le_of_not_ge p67, p68⟩)))))
        (fun p68 => within
          (fun p75 => within
            (fun p71 => within
              (fun p69 => ⟨Nat.le_of_not_ge p68, p69⟩)
              (fun p69 => within
                (fun p70 => ⟨Nat.le_of_not_ge p69, p70⟩)
                (fun p70 => ⟨Nat.le_of_not_ge p70, p71⟩)))
            (fun p71 => within
              (fun p73 => within
                (fun p72 => ⟨Nat.le_of_not_ge p71, p72⟩)
                (fun p72 => ⟨Nat.le_of_not_ge p72, p73⟩))
              (fun p73 => within
                (fun p74 => ⟨Nat.le_of_not_ge p73, p74⟩)
                (fun p74 => ⟨Nat.le_of_not_ge p74, p75⟩))))
          (fun p75 => within
            (fun p78 => within
              (fun p76 => ⟨Nat.le_of_not_ge p75, p76⟩)
              (fun p76 => within
                (fun p77 => ⟨Nat.le_of_not_ge p76, p77⟩)
                (fun p77 => ⟨Nat.le_of_not_ge p77, p78⟩)))
            (fun p78 => within
              (fun p80 => within
                (fun p79 => ⟨Nat.le_of_not_ge p78, p79⟩)
                (fun p79 => ⟨Nat.le_of_not_ge p79, p80⟩))
              (fun p80 => within
                (fun p81 => ⟨Nat.le_of_not_ge p80, p81⟩)
                (fun p81 => ⟨Nat.le_of_not_ge p81, p82⟩))))))
      (fun p82 => within
        (fun p96 => within
          (fun p89 => within
            (fun p85 => within
              (fun p83 => ⟨Nat.le_of_not_ge p82, p83⟩)
              (fun p83 => within
                (fun p84 => ⟨Nat.le_of_not_ge p83, p84⟩)
                (fun p84 => ⟨Nat.le_of_not_ge p84, p85⟩)))
            (fun p85 => within
              (fun p87 => within
                (fun p86 => ⟨Nat.le_of_not_ge p85, p86⟩)
                (fun p86 => ⟨Nat.le_of_not_ge p86, p87⟩))
              (fun p87 => within
                (fun p88 => ⟨Nat.le_of_not_ge p87, p88⟩)
                (fun p88 => ⟨Nat.le_of_not_ge p88, p89⟩))))
          (fun p89 => within
            (fun p92 => within
              (fun p90 => ⟨Nat.le_of_not_ge p89, p90⟩)
              (fun p90 => within
                (fun p91 => ⟨Nat.le_of_not_ge p90, p91⟩)
                (fun p91 => ⟨Nat.le_of_not_ge p91, p92⟩)))
            (fun p92 => within
              (fun p94 => within
                (fun p93 => ⟨Nat.le_of_not_ge p92, p93⟩)
                (fun p93 => ⟨Nat.le_of_not_ge p93, p94⟩))
              (fun p94 => within
                (fun p95 => ⟨Nat.le_of_not_ge p94, p95⟩)
                (fun p95 => ⟨Nat.le_of_not_ge p95, p96⟩)))))
        (fun p96 => within
          (fun p103 => within
            (fun p99 => within
              (fun p97 => ⟨Nat.le_of_not_ge p96, p97⟩)
              (fun p97 => within
                (fun p98 => ⟨Nat.le_of_not_ge p97, p98⟩)
                (fun p98 => ⟨Nat.le_of_not_ge p98, p99⟩)))
            (fun p99 => within
              (fun p101 => within
                (fun p100 => ⟨Nat.le_of_not_ge p99, p100⟩)
                (fun p100 => ⟨Nat.le_of_not_ge p100, p101⟩))
              (fun p101 => within
                (fun p102 => ⟨Nat.le_of_not_ge p101, p102⟩)
                (fun p102 => ⟨Nat.le_of_not_ge p102, p103⟩))))
          (fun p103 => within
            (fun p106 => within
              (fun p104 => ⟨Nat.le_of_not_ge p103, p104⟩)
              (fun p104 => within
                (fun p105 => ⟨Nat.le_of_not_ge p104, p105⟩)
                (fun p105 => ⟨Nat.le_of_not_ge p105, p106⟩)))
            (fun p106 => within
              (fun p108 => within
                (fun p107 => ⟨Nat.le_of_not_ge p106, p107⟩)
                (fun p107 => ⟨Nat.le_of_not_ge p107, p108⟩))
              (fun p108 => within
                (fun p109 => ⟨Nat.le_of_not_ge p108, p109⟩)
                (fun p109 => ⟨Nat.le_of_not_ge p109, stop⟩)))))))

def x (t : Profile) := mode t.a t.bias.a₀ t.bias.a₁
def y (t : Profile) := mode t.b t.bias.b₀ t.bias.b₁
def z (t : Profile) := mode t.c t.bias.c₀ t.bias.c₁
def A (t : Profile) := t.a-t.x
def B (t : Profile) := t.b-t.y
def C (t : Profile) := t.c-t.z
def p (t : Profile) := t.A+t.B
def k (t : Profile) := t.x+t.y
def m (t : Profile) := t.p+t.C
def d (t : Profile) := t.k+t.z

def count (t : Profile) := binom t.n t.d
def freq (t : Profile) := binom t.a t.x * binom t.b t.y * binom t.c t.z
def choices (t : Profile) := binom t.k t.x
def capacity (t : Profile) := t.choices.log2
def suffixCount (t : Profile) := binom t.d t.k*t.choices
def rowCount (t : Profile) := binom t.m t.B * 2^(t.m-t.B)
def pieces (t : Profile) := t.n+1
def cushion (t : Profile) := t.pieces*t.pieces*t.pieces

variable (t : Profile)

theorem x_half : 2*t.x ≤ t.a := mode_half t.band.a_half _
theorem y_half : 2*t.y ≤ t.b := mode_half t.band.b_half _
theorem z_half : 2*t.z ≤ t.c := mode_half t.band.c_half _
theorem x_le : t.x ≤ t.a := by have := t.x_half; omega
theorem y_le : t.y ≤ t.b := by have := t.y_half; omega
theorem z_le : t.z ≤ t.c := by have := t.z_half; omega
theorem a_le : t.a ≤ t.n := by unfold n; omega
theorem b_le : t.b ≤ t.n := by unfold n; omega
theorem c_le : t.c ≤ t.n := by unfold n; omega
theorem k_d : t.k ≤ t.d := Nat.le_add_right _ _
theorem p_m : t.p ≤ t.m := Nat.le_add_right _ _
theorem B_m : t.B ≤ t.m := by unfold m p; omega
theorem splitA : t.A+t.x=t.a := Nat.sub_add_cancel t.x_le
theorem splitB : t.B+t.y=t.b := Nat.sub_add_cancel t.y_le
theorem splitC : t.C+t.z=t.c := Nat.sub_add_cancel t.z_le

theorem dim : t.m+t.d=t.n := by
  have := t.splitA
  have := t.splitB
  have := t.splitC
  unfold n m p d k
  omega

theorem m_le : t.m ≤ t.n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq t.dim)
theorem d_le : t.d ≤ t.n := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq t.dim)
theorem d_half : 2*t.d ≤ t.n := by
  have := t.x_half
  have := t.y_half
  have := t.z_half
  unfold n d k
  omega

theorem k_cap : 2*t.k ≤ t.n := Nat.le_trans (Nat.mul_le_mul_left _ t.k_d) t.d_half
theorem count_pos : 0 < t.count := binom_pos t.d_le
theorem freq_pos : 0 < t.freq :=
  Nat.mul_pos (Nat.mul_pos (binom_pos t.x_le) (binom_pos t.y_le)) (binom_pos t.z_le)
theorem choices_pos : 0 < t.choices := binom_pos (Nat.le_add_right ..)
theorem row_pos : 0 < t.rowCount := Nat.mul_pos (binom_pos t.B_m) (Nat.pow_pos (by decide))

theorem capacity_le : t.capacity ≤ t.k :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt t.choices_pos)) (binom_le ..))

theorem capacity_lo : 2^t.capacity ≤ t.choices := Nat.log2_self_le (Nat.ne_of_gt t.choices_pos)
theorem capacity_hi : t.choices < 2^(t.capacity+1) := Nat.lt_log2_self

theorem cushion_pos : 0 < t.cushion :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)

end Profile
end MSSC
