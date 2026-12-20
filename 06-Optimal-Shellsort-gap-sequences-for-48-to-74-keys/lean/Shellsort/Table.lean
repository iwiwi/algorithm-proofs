module

public import Shellsort.Checks
public meta import Shellsort.Loader

@[expose] public section
namespace Shellsort.Data
open Planes Grid

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false


noncomputable def basis000 : Word := boundPage 0
noncomputable def basis001 : Word := boundPage 1
noncomputable def basis002 : Word := boundPage 2
noncomputable def basis003 : Word := boundPage 3
noncomputable def basis004 : Word := boundPage 4
noncomputable def basis005 : Word := boundPage 5
noncomputable def basis006 : Word := boundPage 6
noncomputable def basis007 : Word := boundPage 7
noncomputable def basis008 : Word := boundPage 8
noncomputable def basis009 : Word := boundPage 9
noncomputable def basis010 : Word := boundPage 10
noncomputable def basis011 : Word := boundPage 11
noncomputable def basis012 : Word := boundPage 12
noncomputable def basis013 : Word := boundPage 13
noncomputable def basis014 : Word := boundPage 14
noncomputable def basis015 : Word := boundPage 15
noncomputable def basis016 : Word := boundPage 16
noncomputable def basis017 : Word := boundPage 17

noncomputable def slice00 : List Word :=
  [basis000,basis001,basis002,basis003,basis004,basis005,basis006,basis007,basis008,basis009,basis010,basis011,basis012,basis013,basis014,basis015,basis016,basis017]



noncomputable def basis018 : Word := boundPage 18
noncomputable def basis019 : Word := boundPage 19
noncomputable def basis020 : Word := boundPage 20
noncomputable def basis021 : Word := boundPage 21
noncomputable def basis022 : Word := boundPage 22
noncomputable def basis023 : Word := boundPage 23
noncomputable def basis024 : Word := boundPage 24
noncomputable def basis025 : Word := boundPage 25
noncomputable def basis026 : Word := boundPage 26
noncomputable def basis027 : Word := boundPage 27
noncomputable def basis028 : Word := boundPage 28
noncomputable def basis029 : Word := boundPage 29
noncomputable def basis030 : Word := boundPage 30
noncomputable def basis031 : Word := boundPage 31
noncomputable def basis032 : Word := boundPage 32
noncomputable def basis033 : Word := boundPage 33
noncomputable def basis034 : Word := boundPage 34
noncomputable def basis035 : Word := boundPage 35

noncomputable def slice01 : List Word :=
  [basis018,basis019,basis020,basis021,basis022,basis023,basis024,basis025,basis026,basis027,basis028,basis029,basis030,basis031,basis032,basis033,basis034,basis035]



noncomputable def basis036 : Word := boundPage 36
noncomputable def basis037 : Word := boundPage 37
noncomputable def basis038 : Word := boundPage 38
noncomputable def basis039 : Word := boundPage 39
noncomputable def basis040 : Word := boundPage 40
noncomputable def basis041 : Word := boundPage 41
noncomputable def basis042 : Word := boundPage 42
noncomputable def basis043 : Word := boundPage 43
noncomputable def basis044 : Word := boundPage 44
noncomputable def basis045 : Word := boundPage 45
noncomputable def basis046 : Word := boundPage 46
noncomputable def basis047 : Word := boundPage 47
noncomputable def basis048 : Word := boundPage 48
noncomputable def basis049 : Word := boundPage 49
noncomputable def basis050 : Word := boundPage 50
noncomputable def basis051 : Word := boundPage 51
noncomputable def basis052 : Word := boundPage 52
noncomputable def basis053 : Word := boundPage 53

noncomputable def slice02 : List Word :=
  [basis036,basis037,basis038,basis039,basis040,basis041,basis042,basis043,basis044,basis045,basis046,basis047,basis048,basis049,basis050,basis051,basis052,basis053]



noncomputable def basis054 : Word := boundPage 54
noncomputable def basis055 : Word := boundPage 55
noncomputable def basis056 : Word := boundPage 56
noncomputable def basis057 : Word := boundPage 57
noncomputable def basis058 : Word := boundPage 58
noncomputable def basis059 : Word := boundPage 59
noncomputable def basis060 : Word := boundPage 60
noncomputable def basis061 : Word := boundPage 61
noncomputable def basis062 : Word := boundPage 62
noncomputable def basis063 : Word := boundPage 63
noncomputable def basis064 : Word := boundPage 64
noncomputable def basis065 : Word := boundPage 65
noncomputable def basis066 : Word := boundPage 66
noncomputable def basis067 : Word := boundPage 67
noncomputable def basis068 : Word := boundPage 68
noncomputable def basis069 : Word := boundPage 69
noncomputable def basis070 : Word := boundPage 70
noncomputable def basis071 : Word := boundPage 71

noncomputable def slice03 : List Word :=
  [basis054,basis055,basis056,basis057,basis058,basis059,basis060,basis061,basis062,basis063,basis064,basis065,basis066,basis067,basis068,basis069,basis070,basis071]



noncomputable def basis072 : Word := boundPage 72
noncomputable def basis073 : Word := boundPage 73
noncomputable def basis074 : Word := boundPage 74
noncomputable def basis075 : Word := boundPage 75
noncomputable def basis076 : Word := boundPage 76
noncomputable def basis077 : Word := boundPage 77
noncomputable def basis078 : Word := boundPage 78
noncomputable def basis079 : Word := boundPage 79
noncomputable def basis080 : Word := boundPage 80
noncomputable def basis081 : Word := boundPage 81
noncomputable def basis082 : Word := boundPage 82
noncomputable def basis083 : Word := boundPage 83
noncomputable def basis084 : Word := boundPage 84
noncomputable def basis085 : Word := boundPage 85
noncomputable def basis086 : Word := boundPage 86
noncomputable def basis087 : Word := boundPage 87
noncomputable def basis088 : Word := boundPage 88
noncomputable def basis089 : Word := boundPage 89

noncomputable def slice04 : List Word :=
  [basis072,basis073,basis074,basis075,basis076,basis077,basis078,basis079,basis080,basis081,basis082,basis083,basis084,basis085,basis086,basis087,basis088,basis089]



noncomputable def basis090 : Word := boundPage 90
noncomputable def basis091 : Word := boundPage 91
noncomputable def basis092 : Word := boundPage 92
noncomputable def basis093 : Word := boundPage 93
noncomputable def basis094 : Word := boundPage 94
noncomputable def basis095 : Word := boundPage 95
noncomputable def basis096 : Word := boundPage 96
noncomputable def basis097 : Word := boundPage 97
noncomputable def basis098 : Word := boundPage 98
noncomputable def basis099 : Word := boundPage 99
noncomputable def basis100 : Word := boundPage 100
noncomputable def basis101 : Word := boundPage 101
noncomputable def basis102 : Word := boundPage 102
noncomputable def basis103 : Word := boundPage 103
noncomputable def basis104 : Word := boundPage 104
noncomputable def basis105 : Word := boundPage 105
noncomputable def basis106 : Word := boundPage 106
noncomputable def basis107 : Word := boundPage 107

noncomputable def slice05 : List Word :=
  [basis090,basis091,basis092,basis093,basis094,basis095,basis096,basis097,basis098,basis099,basis100,basis101,basis102,basis103,basis104,basis105,basis106,basis107]



noncomputable def basis108 : Word := boundPage 108
noncomputable def basis109 : Word := boundPage 109
noncomputable def basis110 : Word := boundPage 110
noncomputable def basis111 : Word := boundPage 111
noncomputable def basis112 : Word := boundPage 112
noncomputable def basis113 : Word := boundPage 113
noncomputable def basis114 : Word := boundPage 114
noncomputable def basis115 : Word := boundPage 115
noncomputable def basis116 : Word := boundPage 116
noncomputable def basis117 : Word := boundPage 117
noncomputable def basis118 : Word := boundPage 118
noncomputable def basis119 : Word := boundPage 119
noncomputable def basis120 : Word := boundPage 120
noncomputable def basis121 : Word := boundPage 121
noncomputable def basis122 : Word := boundPage 122
noncomputable def basis123 : Word := boundPage 123
noncomputable def basis124 : Word := boundPage 124
noncomputable def basis125 : Word := boundPage 125

noncomputable def slice06 : List Word :=
  [basis108,basis109,basis110,basis111,basis112,basis113,basis114,basis115,basis116,basis117,basis118,basis119,basis120,basis121,basis122,basis123,basis124,basis125]



noncomputable def basis126 : Word := boundPage 126
noncomputable def basis127 : Word := boundPage 127
noncomputable def basis128 : Word := boundPage 128
noncomputable def basis129 : Word := boundPage 129
noncomputable def basis130 : Word := boundPage 130
noncomputable def basis131 : Word := boundPage 131
noncomputable def basis132 : Word := boundPage 132
noncomputable def basis133 : Word := boundPage 133
noncomputable def basis134 : Word := boundPage 134
noncomputable def basis135 : Word := boundPage 135
noncomputable def basis136 : Word := boundPage 136
noncomputable def basis137 : Word := boundPage 137
noncomputable def basis138 : Word := boundPage 138
noncomputable def basis139 : Word := boundPage 139
noncomputable def basis140 : Word := boundPage 140
noncomputable def basis141 : Word := boundPage 141
noncomputable def basis142 : Word := boundPage 142
noncomputable def basis143 : Word := boundPage 143

noncomputable def slice07 : List Word :=
  [basis126,basis127,basis128,basis129,basis130,basis131,basis132,basis133,basis134,basis135,basis136,basis137,basis138,basis139,basis140,basis141,basis142,basis143]



noncomputable def basis144 : Word := boundPage 144
noncomputable def basis145 : Word := boundPage 145
noncomputable def basis146 : Word := boundPage 146
noncomputable def basis147 : Word := boundPage 147
noncomputable def basis148 : Word := boundPage 148
noncomputable def basis149 : Word := boundPage 149
noncomputable def basis150 : Word := boundPage 150
noncomputable def basis151 : Word := boundPage 151
noncomputable def basis152 : Word := boundPage 152
noncomputable def basis153 : Word := boundPage 153
noncomputable def basis154 : Word := boundPage 154
noncomputable def basis155 : Word := boundPage 155
noncomputable def basis156 : Word := boundPage 156
noncomputable def basis157 : Word := boundPage 157
noncomputable def basis158 : Word := boundPage 158
noncomputable def basis159 : Word := boundPage 159
noncomputable def basis160 : Word := boundPage 160
noncomputable def basis161 : Word := boundPage 161

noncomputable def slice08 : List Word :=
  [basis144,basis145,basis146,basis147,basis148,basis149,basis150,basis151,basis152,basis153,basis154,basis155,basis156,basis157,basis158,basis159,basis160,basis161]



noncomputable def basis162 : Word := boundPage 162
noncomputable def basis163 : Word := boundPage 163
noncomputable def basis164 : Word := boundPage 164
noncomputable def basis165 : Word := boundPage 165
noncomputable def basis166 : Word := boundPage 166
noncomputable def basis167 : Word := boundPage 167
noncomputable def basis168 : Word := boundPage 168
noncomputable def basis169 : Word := boundPage 169
noncomputable def basis170 : Word := boundPage 170
noncomputable def basis171 : Word := boundPage 171
noncomputable def basis172 : Word := boundPage 172
noncomputable def basis173 : Word := boundPage 173
noncomputable def basis174 : Word := boundPage 174
noncomputable def basis175 : Word := boundPage 175
noncomputable def basis176 : Word := boundPage 176
noncomputable def basis177 : Word := boundPage 177
noncomputable def basis178 : Word := boundPage 178
noncomputable def basis179 : Word := boundPage 179

noncomputable def slice09 : List Word :=
  [basis162,basis163,basis164,basis165,basis166,basis167,basis168,basis169,basis170,basis171,basis172,basis173,basis174,basis175,basis176,basis177,basis178,basis179]



noncomputable def basis180 : Word := boundPage 180
noncomputable def basis181 : Word := boundPage 181
noncomputable def basis182 : Word := boundPage 182
noncomputable def basis183 : Word := boundPage 183
noncomputable def basis184 : Word := boundPage 184
noncomputable def basis185 : Word := boundPage 185
noncomputable def basis186 : Word := boundPage 186
noncomputable def basis187 : Word := boundPage 187
noncomputable def basis188 : Word := boundPage 188
noncomputable def basis189 : Word := boundPage 189
noncomputable def basis190 : Word := boundPage 190
noncomputable def basis191 : Word := boundPage 191
noncomputable def basis192 : Word := boundPage 192
noncomputable def basis193 : Word := boundPage 193
noncomputable def basis194 : Word := boundPage 194
noncomputable def basis195 : Word := boundPage 195
noncomputable def basis196 : Word := boundPage 196
noncomputable def basis197 : Word := boundPage 197

noncomputable def slice10 : List Word :=
  [basis180,basis181,basis182,basis183,basis184,basis185,basis186,basis187,basis188,basis189,basis190,basis191,basis192,basis193,basis194,basis195,basis196,basis197]



noncomputable def basis198 : Word := boundPage 198
noncomputable def basis199 : Word := boundPage 199
noncomputable def basis200 : Word := boundPage 200
noncomputable def basis201 : Word := boundPage 201
noncomputable def basis202 : Word := boundPage 202
noncomputable def basis203 : Word := boundPage 203
noncomputable def basis204 : Word := boundPage 204
noncomputable def basis205 : Word := boundPage 205
noncomputable def basis206 : Word := boundPage 206
noncomputable def basis207 : Word := boundPage 207
noncomputable def basis208 : Word := boundPage 208
noncomputable def basis209 : Word := boundPage 209
noncomputable def basis210 : Word := boundPage 210
noncomputable def basis211 : Word := boundPage 211
noncomputable def basis212 : Word := boundPage 212
noncomputable def basis213 : Word := boundPage 213
noncomputable def basis214 : Word := boundPage 214
noncomputable def basis215 : Word := boundPage 215

noncomputable def slice11 : List Word :=
  [basis198,basis199,basis200,basis201,basis202,basis203,basis204,basis205,basis206,basis207,basis208,basis209,basis210,basis211,basis212,basis213,basis214,basis215]



noncomputable def basis216 : Word := boundPage 216
noncomputable def basis217 : Word := boundPage 217
noncomputable def basis218 : Word := boundPage 218
noncomputable def basis219 : Word := boundPage 219
noncomputable def basis220 : Word := boundPage 220
noncomputable def basis221 : Word := boundPage 221
noncomputable def basis222 : Word := boundPage 222
noncomputable def basis223 : Word := boundPage 223
noncomputable def basis224 : Word := boundPage 224
noncomputable def basis225 : Word := boundPage 225
noncomputable def basis226 : Word := boundPage 226
noncomputable def basis227 : Word := boundPage 227
noncomputable def basis228 : Word := boundPage 228
noncomputable def basis229 : Word := boundPage 229
noncomputable def basis230 : Word := boundPage 230
noncomputable def basis231 : Word := boundPage 231
noncomputable def basis232 : Word := boundPage 232
noncomputable def basis233 : Word := boundPage 233

noncomputable def slice12 : List Word :=
  [basis216,basis217,basis218,basis219,basis220,basis221,basis222,basis223,basis224,basis225,basis226,basis227,basis228,basis229,basis230,basis231,basis232,basis233]



noncomputable def basis234 : Word := boundPage 234
noncomputable def basis235 : Word := boundPage 235
noncomputable def basis236 : Word := boundPage 236
noncomputable def basis237 : Word := boundPage 237
noncomputable def basis238 : Word := boundPage 238
noncomputable def basis239 : Word := boundPage 239
noncomputable def basis240 : Word := boundPage 240
noncomputable def basis241 : Word := boundPage 241
noncomputable def basis242 : Word := boundPage 242
noncomputable def basis243 : Word := boundPage 243
noncomputable def basis244 : Word := boundPage 244
noncomputable def basis245 : Word := boundPage 245
noncomputable def basis246 : Word := boundPage 246
noncomputable def basis247 : Word := boundPage 247
noncomputable def basis248 : Word := boundPage 248
noncomputable def basis249 : Word := boundPage 249
noncomputable def basis250 : Word := boundPage 250
noncomputable def basis251 : Word := boundPage 251

noncomputable def slice13 : List Word :=
  [basis234,basis235,basis236,basis237,basis238,basis239,basis240,basis241,basis242,basis243,basis244,basis245,basis246,basis247,basis248,basis249,basis250,basis251]



noncomputable def basis252 : Word := boundPage 252
noncomputable def basis253 : Word := boundPage 253
noncomputable def basis254 : Word := boundPage 254
noncomputable def basis255 : Word := boundPage 255
noncomputable def basis256 : Word := boundPage 256
noncomputable def basis257 : Word := boundPage 257
noncomputable def basis258 : Word := boundPage 258
noncomputable def basis259 : Word := boundPage 259
noncomputable def basis260 : Word := boundPage 260
noncomputable def basis261 : Word := boundPage 261
noncomputable def basis262 : Word := boundPage 262
noncomputable def basis263 : Word := boundPage 263
noncomputable def basis264 : Word := boundPage 264
noncomputable def basis265 : Word := boundPage 265
noncomputable def basis266 : Word := boundPage 266
noncomputable def basis267 : Word := boundPage 267
noncomputable def basis268 : Word := boundPage 268
noncomputable def basis269 : Word := boundPage 269

noncomputable def slice14 : List Word :=
  [basis252,basis253,basis254,basis255,basis256,basis257,basis258,basis259,basis260,basis261,basis262,basis263,basis264,basis265,basis266,basis267,basis268,basis269]



noncomputable def basis270 : Word := boundPage 270
noncomputable def basis271 : Word := boundPage 271
noncomputable def basis272 : Word := boundPage 272
noncomputable def basis273 : Word := boundPage 273
noncomputable def basis274 : Word := boundPage 274
noncomputable def basis275 : Word := boundPage 275
noncomputable def basis276 : Word := boundPage 276
noncomputable def basis277 : Word := boundPage 277
noncomputable def basis278 : Word := boundPage 278
noncomputable def basis279 : Word := boundPage 279
noncomputable def basis280 : Word := boundPage 280
noncomputable def basis281 : Word := boundPage 281
noncomputable def basis282 : Word := boundPage 282
noncomputable def basis283 : Word := boundPage 283
noncomputable def basis284 : Word := boundPage 284
noncomputable def basis285 : Word := boundPage 285
noncomputable def basis286 : Word := boundPage 286
noncomputable def basis287 : Word := boundPage 287

noncomputable def slice15 : List Word :=
  [basis270,basis271,basis272,basis273,basis274,basis275,basis276,basis277,basis278,basis279,basis280,basis281,basis282,basis283,basis284,basis285,basis286,basis287]



noncomputable def basis288 : Word := boundPage 288
noncomputable def basis289 : Word := boundPage 289
noncomputable def basis290 : Word := boundPage 290
noncomputable def basis291 : Word := boundPage 291
noncomputable def basis292 : Word := boundPage 292
noncomputable def basis293 : Word := boundPage 293
noncomputable def basis294 : Word := boundPage 294
noncomputable def basis295 : Word := boundPage 295
noncomputable def basis296 : Word := boundPage 296
noncomputable def basis297 : Word := boundPage 297
noncomputable def basis298 : Word := boundPage 298
noncomputable def basis299 : Word := boundPage 299
noncomputable def basis300 : Word := boundPage 300
noncomputable def basis301 : Word := boundPage 301
noncomputable def basis302 : Word := boundPage 302
noncomputable def basis303 : Word := boundPage 303
noncomputable def basis304 : Word := boundPage 304
noncomputable def basis305 : Word := boundPage 305

noncomputable def slice16 : List Word :=
  [basis288,basis289,basis290,basis291,basis292,basis293,basis294,basis295,basis296,basis297,basis298,basis299,basis300,basis301,basis302,basis303,basis304,basis305]



noncomputable def basis306 : Word := boundPage 306
noncomputable def basis307 : Word := boundPage 307
noncomputable def basis308 : Word := boundPage 308
noncomputable def basis309 : Word := boundPage 309
noncomputable def basis310 : Word := boundPage 310
noncomputable def basis311 : Word := boundPage 311
noncomputable def basis312 : Word := boundPage 312
noncomputable def basis313 : Word := boundPage 313
noncomputable def basis314 : Word := boundPage 314
noncomputable def basis315 : Word := boundPage 315
noncomputable def basis316 : Word := boundPage 316
noncomputable def basis317 : Word := boundPage 317
noncomputable def basis318 : Word := boundPage 318
noncomputable def basis319 : Word := boundPage 319
noncomputable def basis320 : Word := boundPage 320
noncomputable def basis321 : Word := boundPage 321
noncomputable def basis322 : Word := boundPage 322
noncomputable def basis323 : Word := boundPage 323

noncomputable def slice17 : List Word :=
  [basis306,basis307,basis308,basis309,basis310,basis311,basis312,basis313,basis314,basis315,basis316,basis317,basis318,basis319,basis320,basis321,basis322,basis323]



noncomputable def basis324 : Word := boundPage 324
noncomputable def basis325 : Word := boundPage 325
noncomputable def basis326 : Word := boundPage 326
noncomputable def basis327 : Word := boundPage 327
noncomputable def basis328 : Word := boundPage 328
noncomputable def basis329 : Word := boundPage 329
noncomputable def basis330 : Word := boundPage 330
noncomputable def basis331 : Word := boundPage 331
noncomputable def basis332 : Word := boundPage 332
noncomputable def basis333 : Word := boundPage 333
noncomputable def basis334 : Word := boundPage 334
noncomputable def basis335 : Word := boundPage 335
noncomputable def basis336 : Word := boundPage 336
noncomputable def basis337 : Word := boundPage 337
noncomputable def basis338 : Word := boundPage 338
noncomputable def basis339 : Word := boundPage 339
noncomputable def basis340 : Word := boundPage 340
noncomputable def basis341 : Word := boundPage 341

noncomputable def slice18 : List Word :=
  [basis324,basis325,basis326,basis327,basis328,basis329,basis330,basis331,basis332,basis333,basis334,basis335,basis336,basis337,basis338,basis339,basis340,basis341]



noncomputable def basis342 : Word := boundPage 342
noncomputable def basis343 : Word := boundPage 343
noncomputable def basis344 : Word := boundPage 344
noncomputable def basis345 : Word := boundPage 345
noncomputable def basis346 : Word := boundPage 346
noncomputable def basis347 : Word := boundPage 347
noncomputable def basis348 : Word := boundPage 348
noncomputable def basis349 : Word := boundPage 349
noncomputable def basis350 : Word := boundPage 350
noncomputable def basis351 : Word := boundPage 351
noncomputable def basis352 : Word := boundPage 352
noncomputable def basis353 : Word := boundPage 353
noncomputable def basis354 : Word := boundPage 354
noncomputable def basis355 : Word := boundPage 355
noncomputable def basis356 : Word := boundPage 356
noncomputable def basis357 : Word := boundPage 357
noncomputable def basis358 : Word := boundPage 358
noncomputable def basis359 : Word := boundPage 359

noncomputable def slice19 : List Word :=
  [basis342,basis343,basis344,basis345,basis346,basis347,basis348,basis349,basis350,basis351,basis352,basis353,basis354,basis355,basis356,basis357,basis358,basis359]



noncomputable def basis360 : Word := boundPage 360
noncomputable def basis361 : Word := boundPage 361
noncomputable def basis362 : Word := boundPage 362
noncomputable def basis363 : Word := boundPage 363
noncomputable def basis364 : Word := boundPage 364
noncomputable def basis365 : Word := boundPage 365
noncomputable def basis366 : Word := boundPage 366
noncomputable def basis367 : Word := boundPage 367
noncomputable def basis368 : Word := boundPage 368
noncomputable def basis369 : Word := boundPage 369
noncomputable def basis370 : Word := boundPage 370
noncomputable def basis371 : Word := boundPage 371
noncomputable def basis372 : Word := boundPage 372
noncomputable def basis373 : Word := boundPage 373
noncomputable def basis374 : Word := boundPage 374
noncomputable def basis375 : Word := boundPage 375
noncomputable def basis376 : Word := boundPage 376
noncomputable def basis377 : Word := boundPage 377

noncomputable def slice20 : List Word :=
  [basis360,basis361,basis362,basis363,basis364,basis365,basis366,basis367,basis368,basis369,basis370,basis371,basis372,basis373,basis374,basis375,basis376,basis377]



noncomputable def basis378 : Word := boundPage 378
noncomputable def basis379 : Word := boundPage 379
noncomputable def basis380 : Word := boundPage 380
noncomputable def basis381 : Word := boundPage 381
noncomputable def basis382 : Word := boundPage 382
noncomputable def basis383 : Word := boundPage 383
noncomputable def basis384 : Word := boundPage 384
noncomputable def basis385 : Word := boundPage 385
noncomputable def basis386 : Word := boundPage 386
noncomputable def basis387 : Word := boundPage 387
noncomputable def basis388 : Word := boundPage 388
noncomputable def basis389 : Word := boundPage 389
noncomputable def basis390 : Word := boundPage 390
noncomputable def basis391 : Word := boundPage 391
noncomputable def basis392 : Word := boundPage 392
noncomputable def basis393 : Word := boundPage 393
noncomputable def basis394 : Word := boundPage 394
noncomputable def basis395 : Word := boundPage 395

noncomputable def slice21 : List Word :=
  [basis378,basis379,basis380,basis381,basis382,basis383,basis384,basis385,basis386,basis387,basis388,basis389,basis390,basis391,basis392,basis393,basis394,basis395]



noncomputable def basis396 : Word := boundPage 396
noncomputable def basis397 : Word := boundPage 397
noncomputable def basis398 : Word := boundPage 398
noncomputable def basis399 : Word := boundPage 399
noncomputable def basis400 : Word := boundPage 400
noncomputable def basis401 : Word := boundPage 401
noncomputable def basis402 : Word := boundPage 402
noncomputable def basis403 : Word := boundPage 403
noncomputable def basis404 : Word := boundPage 404
noncomputable def basis405 : Word := boundPage 405
noncomputable def basis406 : Word := boundPage 406
noncomputable def basis407 : Word := boundPage 407
noncomputable def basis408 : Word := boundPage 408
noncomputable def basis409 : Word := boundPage 409
noncomputable def basis410 : Word := boundPage 410
noncomputable def basis411 : Word := boundPage 411
noncomputable def basis412 : Word := boundPage 412
noncomputable def basis413 : Word := boundPage 413

noncomputable def slice22 : List Word :=
  [basis396,basis397,basis398,basis399,basis400,basis401,basis402,basis403,basis404,basis405,basis406,basis407,basis408,basis409,basis410,basis411,basis412,basis413]



noncomputable def basis414 : Word := boundPage 414
noncomputable def basis415 : Word := boundPage 415
noncomputable def basis416 : Word := boundPage 416
noncomputable def basis417 : Word := boundPage 417
noncomputable def basis418 : Word := boundPage 418
noncomputable def basis419 : Word := boundPage 419
noncomputable def basis420 : Word := boundPage 420
noncomputable def basis421 : Word := boundPage 421
noncomputable def basis422 : Word := boundPage 422
noncomputable def basis423 : Word := boundPage 423
noncomputable def basis424 : Word := boundPage 424
noncomputable def basis425 : Word := boundPage 425
noncomputable def basis426 : Word := boundPage 426
noncomputable def basis427 : Word := boundPage 427
noncomputable def basis428 : Word := boundPage 428
noncomputable def basis429 : Word := boundPage 429
noncomputable def basis430 : Word := boundPage 430
noncomputable def basis431 : Word := boundPage 431

noncomputable def slice23 : List Word :=
  [basis414,basis415,basis416,basis417,basis418,basis419,basis420,basis421,basis422,basis423,basis424,basis425,basis426,basis427,basis428,basis429,basis430,basis431]



noncomputable def basis432 : Word := boundPage 432
noncomputable def basis433 : Word := boundPage 433
noncomputable def basis434 : Word := boundPage 434
noncomputable def basis435 : Word := boundPage 435
noncomputable def basis436 : Word := boundPage 436
noncomputable def basis437 : Word := boundPage 437
noncomputable def basis438 : Word := boundPage 438
noncomputable def basis439 : Word := boundPage 439
noncomputable def basis440 : Word := boundPage 440
noncomputable def basis441 : Word := boundPage 441
noncomputable def basis442 : Word := boundPage 442
noncomputable def basis443 : Word := boundPage 443
noncomputable def basis444 : Word := boundPage 444
noncomputable def basis445 : Word := boundPage 445
noncomputable def basis446 : Word := boundPage 446
noncomputable def basis447 : Word := boundPage 447
noncomputable def basis448 : Word := boundPage 448
noncomputable def basis449 : Word := boundPage 449

noncomputable def slice24 : List Word :=
  [basis432,basis433,basis434,basis435,basis436,basis437,basis438,basis439,basis440,basis441,basis442,basis443,basis444,basis445,basis446,basis447,basis448,basis449]



noncomputable def basis450 : Word := boundPage 450
noncomputable def basis451 : Word := boundPage 451
noncomputable def basis452 : Word := boundPage 452
noncomputable def basis453 : Word := boundPage 453
noncomputable def basis454 : Word := boundPage 454
noncomputable def basis455 : Word := boundPage 455
noncomputable def basis456 : Word := boundPage 456
noncomputable def basis457 : Word := boundPage 457
noncomputable def basis458 : Word := boundPage 458
noncomputable def basis459 : Word := boundPage 459
noncomputable def basis460 : Word := boundPage 460
noncomputable def basis461 : Word := boundPage 461
noncomputable def basis462 : Word := boundPage 462
noncomputable def basis463 : Word := boundPage 463
noncomputable def basis464 : Word := boundPage 464
noncomputable def basis465 : Word := boundPage 465
noncomputable def basis466 : Word := boundPage 466
noncomputable def basis467 : Word := boundPage 467

noncomputable def slice25 : List Word :=
  [basis450,basis451,basis452,basis453,basis454,basis455,basis456,basis457,basis458,basis459,basis460,basis461,basis462,basis463,basis464,basis465,basis466,basis467]



noncomputable def basis468 : Word := boundPage 468
noncomputable def basis469 : Word := boundPage 469
noncomputable def basis470 : Word := boundPage 470
noncomputable def basis471 : Word := boundPage 471
noncomputable def basis472 : Word := boundPage 472
noncomputable def basis473 : Word := boundPage 473
noncomputable def basis474 : Word := boundPage 474
noncomputable def basis475 : Word := boundPage 475
noncomputable def basis476 : Word := boundPage 476
noncomputable def basis477 : Word := boundPage 477
noncomputable def basis478 : Word := boundPage 478
noncomputable def basis479 : Word := boundPage 479
noncomputable def basis480 : Word := boundPage 480
noncomputable def basis481 : Word := boundPage 481
noncomputable def basis482 : Word := boundPage 482
noncomputable def basis483 : Word := boundPage 483
noncomputable def basis484 : Word := boundPage 484
noncomputable def basis485 : Word := boundPage 485

noncomputable def slice26 : List Word :=
  [basis468,basis469,basis470,basis471,basis472,basis473,basis474,basis475,basis476,basis477,basis478,basis479,basis480,basis481,basis482,basis483,basis484,basis485]


noncomputable def book : Book :=
  let parts := [slice00,slice01,slice02,slice03,slice04,slice05,slice06,slice07,slice08,slice09,slice10,slice11,slice12,slice13,slice14,slice15,slice16,slice17,slice18,slice19,slice20,slice21,slice22,slice23,slice24,slice25,slice26]
  fun t => ((parts[t/18]?.getD [])[t%18]?).getD []

theorem atZero : score book 0 = 255 := by decide +kernel

theorem atFull : score book (size-1) = 836 := by decide +kernel

end Shellsort.Data
