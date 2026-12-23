"""Independent small-instance tests for exact min-sum subset convolution.

The checks use integer bit masks, with the prefix stored in the low bits.
The test driver uses reduced search constants.
Equal masks are evaluated once and their multiplicities are retained. We check the actual
shrinkage of each reduced search and compare every output with enumeration.
The full mode evaluates every candidate by ranked products. The other mode
uses direct scores to increase coverage and checks the chosen filter and all
its moments by products. Neither mode measures the asymptotic running time.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, factorial, prod
from random import Random
from typing import NamedTuple


def submasks(mask):
    a = mask
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & mask


def oracle(f, g):
    return [min(f[a] + g[s ^ a] for a in submasks(s)) for s in range(len(f))]


def oracle_equal(x, y, z):
    return [sum(x[a] + y[s ^ a] == z[s] for a in submasks(s)) for s in range(len(x))]


def assignments(m):
    full = (1 << m) - 1
    for b in range(1 << m):
        for a in submasks(full ^ b):
            yield a, b


def left_items(m, a, b, delta):
    for union in suffix_layer(m, a+b):
        locked = delta & ~union
        for rest in submasks(union & ~delta):
            if (locked | rest).bit_count() == a:
                yield locked | rest, union


def right_items(m, delta):
    for b in range(1 << m):
        for locked in submasks(delta & ~b):
            yield locked, b


def zeta(x, d, sign):
    for i in range(d):
        bit = 1 << i
        for s in range(1 << d):
            if s & bit:
                for key, value in x[s ^ bit].items():
                    x[s][key] += sign * value


def product_table(x, y, d, k, mod):
    """Ranked subset convolution with cyclic coefficients at one total rank."""
    zeta(x, d, 1)
    zeta(y, d, 1)
    out = [Counter() for _ in x]
    for s, (p, q) in enumerate(zip(x, y)):
        for (i, a), v in p.items():
            for (j, b), w in q.items():
                if i + j == k:
                    out[s][(a + b) % mod] += v * w
    zeta(out, d, -1)
    return out


def addresses(rows):
    out = [0]
    for r in rows:
        out += [r ^ old for old in out]
    return out


def suffix_layer(d, k):
    return [s for s in range(1 << d) if s.bit_count() == k]


POWERS = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))


def moments(x, y):
    return 1, x, y, x * x, x * y, y * y


def energy(z, row):
    count, x, y, xx, xy, yy = row
    return xx + yy + 2 * xy - 2 * z * (x + y) + z * z * count


class Dims(NamedTuple):
    m: int
    d: int
    k: int
    a: int
    b: int
    x: int

    def capacity(self):
        return comb(self.k, self.x).bit_length()-1


# Upper endpoints and the three suffix fractions.
BANDS = (
    (777, 1181, (179, 502), (134, 551), (185, 388)),
    (1419, 2147, (227, 657), (1, 4), (311, 666)),
    (1896, 2863, (162, 473), (99, 394), (313, 672)),
    (1914, 2887, (247, 724), (145, 576), (249, 535)),
    (1232, 1857, (177, 520), (158, 627), (328, 705)),
    (2507, 3777, (52, 153), (175, 694), (287, 617)),
    (1075, 1619, (200, 589), (28, 111), (173, 372)),
    (1685, 2537, (248, 731), (161, 638), (359, 772)),
    (2258, 3399, (176, 519), (185, 733), (126, 271)),
    (2572, 3871, (121, 357), (155, 614), (305, 656)),
    (1757, 2644, (269, 794), (76, 301), (53, 114)),
    (537, 808, (188, 555), (177, 701), (291, 626)),
    (1778, 2675, (43, 127), (173, 685), (331, 712)),
    (2177, 3275, (194, 573), (124, 491), (152, 327)),
    (1531, 2303, (196, 579), (74, 293), (350, 753)),
    (966, 1453, (200, 591), (170, 673), (185, 398)),
    (2347, 3530, (112, 331), (121, 479), (317, 682)),
    (1135, 1707, (157, 464), (97, 384), (343, 738)),
    (1800, 2707, (206, 609), (191, 756), (350, 753)),
    (2356, 3543, (23, 68), (143, 566), (33, 71)),
    (133, 200, (209, 618), (166, 657), (317, 682)),
    (2567, 3860, (209, 618), (95, 376), (343, 738)),
    (137, 206, (187, 553), (71, 281), (343, 738)),
    (2500, 3759, (118, 349), (47, 186), (343, 738)),
    (1829, 2750, (165, 488), (118, 467), (277, 596)),
    (2564, 3855, (237, 701), (47, 186), (145, 312)),
    (1009, 1517, (215, 636), (187, 740), (323, 695)),
    (1166, 1753, (166, 491), (165, 653), (349, 751)),
    (1031, 1550, (217, 642), (163, 645), (244, 525)),
    (1786, 2685, (145, 429), (93, 368), (257, 553)),
    (1653, 2485, (73, 216), (162, 641), (145, 312)),
    (455, 684, (195, 577), (162, 641), (257, 553)),
    (153, 230, (268, 793), (116, 459), (257, 553)),
    (463, 696, (271, 802), (23, 91), (178, 383)),
    (2490, 3743, (74, 219), (23, 91), (145, 312)),
    (2510, 3773, (174, 515), (183, 724), (178, 383)),
    (2530, 3803, (173, 512), (23, 91), (191, 411)),
    (956, 1437, (223, 660), (23, 91), (369, 794)),
    (2087, 3137, (25, 74), (137, 542), (257, 553)),
    (2264, 3403, (25, 74), (160, 633), (112, 241)),
    (2606, 3917, (149, 441), (23, 91), (362, 779)),
    (1805, 2713, (253, 749), (68, 269), (257, 553)),
    (1157, 1739, (251, 743), (137, 542), (79, 170)),
    (2497, 3753, (203, 601), (68, 269), (257, 553)),
    (2179, 3275, (201, 595), (183, 724), (79, 170)),
    (1857, 2791, (227, 672), (114, 451), (204, 439)),
    (340, 511, (128, 379), (203, 803), (112, 241)),
    (1883, 2830, (128, 379), (158, 625), (191, 411)),
    (517, 777, (229, 678), (159, 629), (79, 170)),
    (2255, 3389, (230, 681), (68, 269), (191, 411)),
    (873, 1312, (257, 761), (158, 625), (191, 411)),
    (2460, 3697, (180, 533), (203, 803), (362, 779)),
    (2476, 3721, (180, 533), (158, 625), (329, 708)),
    (356, 535, (103, 305), (158, 625), (204, 439)),
    (1613, 2424, (232, 687), (158, 625), (329, 708)),
    (1985, 2983, (26, 77), (157, 621), (362, 779)),
    (2361, 3548, (183, 542), (179, 708), (303, 652)),
    (2560, 3847, (155, 459), (158, 625), (263, 566)),
    (1289, 1937, (209, 619), (112, 443), (204, 439)),
    (2596, 3901, (131, 388), (179, 708), (362, 779)),
    (1494, 2245, (209, 619), (157, 621), (171, 368)),
    (2069, 3109, (185, 548), (89, 352), (362, 779)),
    (1705, 2562, (53, 157), (200, 791), (362, 779)),
    (2481, 3728, (184, 545), (179, 708), (217, 467)),
    (577, 867, (187, 554), (177, 700), (79, 170)),
    (2326, 3495, (80, 237), (133, 526), (329, 708)),
    (2149, 3229, (133, 394), (89, 352), (204, 439)),
    (2559, 3845, (161, 477), (199, 787), (362, 779)),
    (794, 1193, (213, 631), (89, 352), (263, 566)),
    (1001, 1504, (215, 637), (199, 787), (296, 637)),
    (404, 607, (161, 477), (133, 526), (171, 368)),
    (2446, 3675, (215, 637), (133, 526), (171, 368)),
    (1646, 2473, (163, 483), (22, 87), (125, 269)),
    (1662, 2497, (136, 403), (22, 87), (296, 637)),
    (1049, 1576, (247, 732), (175, 692), (329, 708)),
    (2331, 3502, (244, 723), (199, 787), (263, 566)),
    (2357, 3541, (55, 163), (197, 779), (296, 637)),
    (2168, 3257, (82, 243), (22, 87), (46, 99)),
    (1975, 2967, (111, 329), (109, 431), (125, 269)),
    (2445, 3673, (194, 575), (131, 518), (309, 665)),
    (1352, 2031, (195, 578), (196, 775), (309, 665)),
    (1143, 1717, (167, 495), (131, 518), (355, 764)),
    (464, 697, (141, 418), (65, 257), (125, 269)),
    (1651, 2480, (254, 753), (65, 257), (355, 764)),
    (1681, 2525, (253, 750), (87, 344), (289, 622)),
    (2203, 3309, (113, 335), (152, 601), (335, 721)),
    (2249, 3378, (142, 421), (65, 257), (243, 523)),
    (2556, 3839, (144, 427), (43, 170), (46, 99)),
    (524, 787, (204, 605), (171, 676), (309, 665)),
    (2154, 3235, (175, 519), (150, 593), (263, 566)),
    (1110, 1667, (265, 786), (64, 253), (309, 665)),
    (2298, 3451, (206, 611), (171, 676), (243, 523)),
    (1493, 2242, (208, 617), (149, 589), (348, 749)),
    (2498, 3751, (271, 804), (127, 502), (243, 523)),
    (329, 494, (91, 270), (169, 668), (256, 551)),
    (2447, 3674, (249, 739), (146, 577), (335, 721)),
    (1129, 1695, (94, 279), (146, 577), (348, 749)),
    (824, 1237, (127, 377), (187, 739), (361, 777)),
    (2311, 3469, (225, 668), (145, 573), (282, 607)),
    (1076, 1615, (163, 484), (62, 245), (59, 127)),
    (667, 1001, (135, 401), (143, 565), (361, 777)),
    (1872, 2809, (246, 731), (201, 794), (282, 607)),
    (1849, 2774, (217, 645), (20, 79), (59, 127)),
    (2, 3, (262, 779), (20, 79), (355, 764)),
    (2436, 3653, (119, 354), (59, 233), (348, 749)),
    (1555, 2331, (207, 616), (119, 470), (303, 652)),
    (851, 1275, (226, 673), (179, 707), (179, 385)),
    (1648, 2467, (152, 453), (142, 561), (248, 533)),
    (1731, 2587, (265, 791), (165, 652), (307, 659)),
    (1, 1, (1, 3), (199, 786), (339, 724)),
)

# Proof weights for the left matching list and the moving pairs.
TILTS = (
    (802960, 604065, 534160, 192928),
    (819368, 603457, 541444, 191445),
    (825958, 599737, 545348, 191551),
    (829304, 597421, 547148, 191627),
    (831361, 595918, 548169, 191667),
    (832767, 594866, 548833, 191692),
    (833666, 594153, 549256, 191713),
    (834496, 593526, 549616, 191721),
    (834958, 593134, 549833, 191736),
    (835477, 592726, 550057, 191744),
    (835888, 592413, 550226, 191746),
    (836086, 592220, 550326, 191758),
    (836510, 591916, 550487, 191755),
    (836603, 591798, 550542, 191766),
    (836781, 591644, 550618, 191770),
    (837065, 591444, 550725, 191768),
    (837200, 591326, 550785, 191772),
    (837252, 591258, 550813, 191778),
    (837521, 591075, 550911, 191774),
    (837610, 590993, 550947, 191777),
    (837758, 590870, 551010, 191779),
    (837777, 590841, 551020, 191782),
    (837874, 590762, 551061, 191784),
    (837997, 590678, 551103, 191782),
    (838022, 590625, 551123, 191789),
    (838089, 590582, 551145, 191787),
    (838193, 590508, 551184, 191786),
    (838139, 590509, 551175, 191794),
    (838346, 590371, 551247, 191790),
    (838372, 590355, 551257, 191790),
    (838464, 590287, 551288, 191788),
    (838496, 590255, 551306, 191791),
    (838520, 590213, 551318, 191795),
    (838644, 590140, 551360, 191791),
    (838670, 590112, 551371, 191792),
    (838762, 590052, 551402, 191790),
    (838709, 590071, 551391, 191795),
    (838761, 590017, 551413, 191798),
    (838858, 589963, 551441, 191793),
    (838871, 589942, 551451, 191796),
    (838811, 589963, 551435, 191801),
    (839010, 589853, 551496, 191792),
    (838936, 589881, 551479, 191798),
    (839067, 589793, 551521, 191795),
    (838983, 589819, 551501, 191803),
    (839018, 589805, 551513, 191801),
    (839184, 589703, 551564, 191795),
    (839195, 589686, 551570, 191797),
    (839152, 589689, 551565, 191803),
    (839212, 589639, 551587, 191803),
    (839271, 589606, 551606, 191801),
    (839273, 589609, 551605, 191800),
    (839281, 589596, 551610, 191802),
    (839310, 589565, 551623, 191803),
    (839336, 589537, 551632, 191804),
    (839424, 589488, 551661, 191801),
    (839501, 589423, 551691, 191802),
    (839378, 589492, 551653, 191807),
    (839502, 589415, 551693, 191803),
    (839544, 589379, 551709, 191804),
    (839518, 589390, 551702, 191806),
    (839644, 589311, 551741, 191802),
    (839680, 589282, 551757, 191802),
    (839610, 589308, 551738, 191808),
    (839781, 589205, 551791, 191802),
    (839769, 589205, 551791, 191804),
    (839773, 589174, 551798, 191809),
    (839857, 589129, 551825, 191805),
    (839792, 589154, 551806, 191810),
    (839887, 589098, 551839, 191807),
    (839892, 589075, 551843, 191810),
    (839923, 589042, 551857, 191812),
    (840029, 588983, 551889, 191807),
    (840053, 588958, 551900, 191809),
    (840150, 588894, 551930, 191806),
    (840061, 588914, 551913, 191816),
    (840199, 588839, 551952, 191810),
    (840152, 588851, 551942, 191814),
    (840314, 588745, 551996, 191810),
    (840310, 588739, 551997, 191812),
    (840374, 588689, 552018, 191812),
    (840394, 588650, 552031, 191816),
    (840533, 588558, 552078, 191813),
    (840550, 588539, 552083, 191814),
    (840530, 588533, 552082, 191818),
    (840601, 588469, 552108, 191819),
    (840669, 588413, 552133, 191820),
    (840820, 588309, 552183, 191817),
    (840956, 588206, 552229, 191816),
    (841006, 588135, 552256, 191823),
    (841115, 588053, 552293, 191822),
    (841138, 588012, 552303, 191825),
    (841255, 587918, 552345, 191825),
    (841411, 587794, 552400, 191826),
    (841516, 587697, 552438, 191828),
    (841778, 587513, 552524, 191823),
    (841895, 587388, 552572, 191829),
    (842070, 587229, 552633, 191832),
    (842238, 587074, 552694, 191836),
    (842447, 586867, 552771, 191842),
    (842843, 586533, 552910, 191845),
    (843242, 586231, 553035, 191840),
    (843618, 585866, 553170, 191850),
    (844110, 585350, 553381, 191876),
    (844744, 584791, 553560, 191875),
    (845524, 583882, 553857, 191922),
    (846801, 582482, 554313, 191980),
    (848702, 580260, 554971, 192082),
    (852313, 576156, 556059, 192229),
    (866596, 560153, 559003, 192537),
)


def factors(u, v, p, q):
    one = 1000000
    r, t = one-2*q, one-p
    left = (u*one, one**2, one*v, u*v, one**2)
    move = (r*p**2, q*one**2, r*t**2, r*p*t, r*p*t+q*one**2)
    return left, move


WEIGHTS = [factors(*params) for params in TILTS]


def volume(factors, m, r):
    return sum(factors[:3])**(m-r) * sum(factors[3:])**r


def weight(factors, a, b, c):
    return factors[0]**a * factors[1]**b * factors[2]**c


@lru_cache(maxsize=None)
def code(m, t):
    """Select one binary generator at a time. Keep repeated images."""

    def quality(d):
        r = d.bit_count()
        return (1 << m) * factorial(r) * factorial(m-r)

    moves = [0]
    for _ in range(t):
        col = min(range(1 << m), key=lambda u: sum(quality(u ^ d) for d in moves))
        moves += [col ^ d for d in moves]
    assert sum(quality(d) for d in moves[1:]) <= (2**t-1) * (m+1) * factorial(m)
    for r in range(m+1):
        count = sum(d.bit_count() == r for d in moves[1:])
        assert 2**m * count <= (2**t-1) * (m+1) * comb(m, r)
    return tuple(moves)


def cells(dims):
    m, d, k, i, j, _ = dims
    return [(a, b, s) for a, b in assignments(m) if a.bit_count() == i
            and b.bit_count() == j for s in suffix_layer(d, k)]


def phases(m, weights):
    assert len(weights) == m
    return [sum(w for i, w in enumerate(weights) if v >> i & 1) for v in range(1 << m)]


def dense(data, dims, moves, weights, modulus, stats, corrections, all_powers):
    """Shared rank products. Read the two possible carries modulo a power of two."""
    x, y, z = data
    m, d, k, na, nb, nx = dims
    offset = modulus
    mod = 1 << (2 * offset - 1).bit_length()
    phase = phases(m, weights)
    space = (1 << m) - 1
    hx, hy, hz = [[(value + phase[i & space]) % modulus
                   for i, value in enumerate(arr)] for arr in data]
    layer = suffix_layer(d, k)
    powers = POWERS if all_powers else POWERS[:1]
    table, leaders, readings = {}, 0, 0
    for left, b in assignments(m):
        if b.bit_count() != nb:
            continue
        donors = [left ^ (delta & ~b) for delta in moves]
        if left != min(donors):
            continue
        leaders += 1
        for c, (r, t) in enumerate(powers):
            p = [Counter() for _ in range(1 << d)]
            q = [Counter() for _ in p]
            for u in range(1 << d):
                rank = u.bit_count()
                for donor in donors:
                    if rank == nx and donor.bit_count() == na:
                        i = donor | u << m
                        p[u][rank, hx[i]] += x[i] ** r
                j = b | u << m
                q[u][rank, hy[j]] += y[j] ** t
            result = product_table(p, q, d, k, mod)
            stats['products'] += 1
            # Emit the requested addresses, preserving repeated images.
            for recv in donors:
                if recv.bit_count() != na:
                    continue
                readings += int(c == 0)
                for s in layer:
                    key = hz[recv | b | s << m]
                    row = table.setdefault((recv, b, s), [None] * len(powers))
                    value = result[s][key] + result[s][(key + offset) % mod]
                    if row[c] is not None:
                        stats['duplicate_samples'] += 1
                        assert row[c] == value
                    row[c] = value
    rows = comb(m, nb) * 2**(m-nb)
    if tuple(moves) == code(m, len(moves).bit_length()-1):
        assert len(moves)*leaders <= rows + len(moves)*(m+1)*2**m
        assert readings <= comb(m, nb)*comb(m-nb, na) + len(moves)*(m+1)*2**m
    # Count each retained incidence through a fixed point of the action.
    fixed = sum(delta & ~b == 0 for b in suffix_layer(m, nb) for delta in moves)
    assert readings == comb(m-nb, na)*fixed
    assert len(table) == comb(m, nb)*comb(m-nb, na)*comb(d, k)
    assert set(table) == set(cells(dims))
    if not corrections:
        return sum(row[0] for row in table.values())
    for delta in moves[1:]:
        buckets = defaultdict(list)
        kept = 0
        for locked, b in right_items(m, delta):
            stats['right_entries'] += 1 << d
            if b.bit_count() != nb:
                continue
            kept += comb(d, k-nx)
            for v in suffix_layer(d, k-nx):
                j = b | v << m
                buckets[locked, b & ~delta, v, hy[j]].append(b)
        assert kept <= rows * comb(d, k-nx)
        stats['stored_offers'] += kept
        for donor, union in left_items(m, na, nb, delta):
            locked = donor & delta
            b_off = union & ~donor & ~delta
            for s in layer:
                for u in submasks(s):
                    if u.bit_count() != nx:
                        continue
                    stats['left_entries'] += 1
                    i, v = donor | u << m, s ^ u
                    key = hz[union | s << m] - hx[i]
                    for read in (0, offset):
                        for b in buckets.get((locked, b_off, v, (key + read) % mod), ()):
                            recv = donor ^ (delta & ~b)
                            assert union == recv | b and (donor & b) == 0
                            stats['debits'] += 1
                            stats['moving_debits'] += recv != donor
                            j = b | v << m
                            row = table[recv, b, s]
                            for c, (r, t) in enumerate(powers):
                                row[c] -= x[i]**r * y[j]**t
    return table


def raw(data, dims, cell):
    m = dims.m
    x, y, z = data
    a, b, s = cell
    for u in submasks(s):
        if u.bit_count() != dims.x:
            continue
        yield x[a | u << m], y[b | (s ^ u) << m], z[a | b | s << m]


def check_moments(data, dims, table, modulus, stats):
    claims = {}
    for cell, row in table.items():
        expected = [0] * 6
        exact = error = 0
        for x, y, z in raw(data, dims, cell):
            residual = x + y - z
            exact += residual == 0
            if residual % modulus == 0:
                for c, value in enumerate(moments(x, y)):
                    expected[c] += value
                error += residual**2
        assert row == expected and energy(z, row) == error
        stats['cells'] += 1
        if not error:
            assert row[0] == exact
            claims[cell] = row[0]
        else:
            stats['failures'] += 1
    return claims


def phase_score(data, dims, moves, weights, modulus):
    """Direct donor enumeration to check an uncorrected product score."""
    x, y, z = data
    m, d, k, na, nb, nx = dims
    phase = phases(m, weights)
    fixed = moving = 0
    for a, b, s in cells(dims):
        for delta in moves:
            donor = a ^ (delta & ~b)
            for u in submasks(s):
                if donor.bit_count() != na or u.bit_count() != nx:
                    continue
                residual = (x[donor | u << m] + y[b | (s ^ u) << m] - z[a | b | s << m]
                            + phase[donor] - phase[a])
                if residual % modulus == 0:
                    fixed += donor == a
                    moving += donor != a
    return fixed, moving


def choose_weights(data, dims, moves, factors, stats, full):
    m, d, k, na, nb, nx = dims
    weights = (0,) * m
    previous = 1
    if len(moves) == 1 and not full:
        return weights
    old = phase_score(data, dims, moves, weights, previous)[1]
    for p in factors:
        fixed, scores = set(), []
        modulus = previous * p
        for t in range(p):
            trial = tuple(w + previous * t ** (i + 1) for i, w in enumerate(weights))
            a, b = phase_score(data, dims, moves, trial, modulus)
            fixed.add(a)
            score = a + b
            if full:
                score = dense(data, dims, moves, trial, modulus, stats, False, False)
                assert score == a + b
                stats['phase_products_checked'] += 1
            scores.append((score, t, b, trial))
        assert len(fixed) == 1
        assert sum(s[2] for s in scores) <= old * m
        _, _, new, weights = min(scores)
        assert p * new <= old * m
        previous, old = modulus, new
    return weights


def modular(data, dims, factors, unit, save, stats, full, all_powers):
    m, d, k, na, nb, nx = dims
    nominal = len(factors) * unit
    shifts = code(m, max(0, nominal - save))
    weights = choose_weights(data, dims, shifts, factors, stats, full)
    return dense(data, dims, shifts, weights, prod(factors), stats, True, all_powers)


@lru_cache(maxsize=None)
def tiny_pool(lower, count):
    primes = []
    p = max(lower, 2)
    while len(primes) < count:
        if all(p % q for q in range(2, p)):
            primes.append(p)
        p += 1
    return primes


def chart(data, dims, save, stats, full, steps, pool_size):
    m, d, k, na, nb, nx = dims
    n = m + d
    out = [0] * (1 << n)
    domain = cells(dims)
    unit = dims.capacity() // steps
    base = 1 << unit
    pending, cache = domain[:], {}
    # A tiny pool is sufficient for the test instances. Check every shrink.
    pool = tiny_pool(base, pool_size)
    for batch in range(2 * n + 1):
        if not pending:
            break
        factors = []
        residuals = [a + b - c for key in pending for a, b, c in raw(data, dims, key)]
        true = residuals.count(0)
        false = len(residuals) - true
        for _ in range(steps):
            scores = []
            for p in pool:
                trial = factors + [p]
                modulus = prod(trial)
                score = sum(r % modulus == 0 for r in residuals)
                if full:
                    tab = modular(data, dims, trial, unit, save, stats, full, False)
                    actual = sum(tab[key][0] for key in pending)
                    assert score == actual
                    score = actual
                    stats['candidate_counts_checked'] += 1
                scores.append((score, p))
            score, p = min(scores)
            if p in factors:
                stats['repeated_primes'] += 1
            factors.append(p)
            new = score - true
            assert 4 * base * new <= false
            false = new
        tab = modular(data, dims, factors, unit, save, stats, full, True)
        claims = check_moments(data, dims, tab, prod(factors), stats)
        for cell, count in claims.items():
            assert count == cache.setdefault(cell, count)
        todo = [key for key in pending if key not in claims]
        assert 2 * len(todo) <= len(pending)
        pending = todo
        stats['later_batches'] += batch > 0
    assert not pending and len(cache) == len(domain)
    for (a, b, s), count in cache.items():
        out[a | b | s << m] += count
    return out


def profile(n, a, b):
    c = n - a - b
    ratios = next(band[2:] for band in BANDS if band[1]*(a+b) <= band[0]*n)
    x, y, z = (u*(k+1)//v for (u, v), k in zip(ratios, (a, b, c)))
    m, d, k = n-x-y-z, x+y+z, x+y
    freq = comb(a, x)*comb(b, y)*comb(c, z)
    base = (4096*(n+1)**3*freq*280873494**n)//(comb(n, d)*100000000**n)+1
    fee = comb(m, b-y) * 2**(m-b+y+d)
    save = (base//fee).bit_length() - 1
    assert save >= 0 and base >= 3**m * 2**d
    return Dims(m, d, k, a-x, b-y, x), save


def locations(n, mask):
    return sorted(range(n), key=lambda i: mask >> i & 1)


def packed(order, s):
    return sum((s >> i & 1) << j for j, i in enumerate(order))


def frequency(counts, ranks):
    return prod(comb(a, x) for a, x in zip(counts, ranks))


@lru_cache(maxsize=None)
def block(counts, ranks):
    n, d = sum(counts), sum(ranks)
    a, b, _ = counts
    x, y, _ = ranks
    count, freq = comb(n, d), frequency(counts, ranks)
    assert 0 < freq <= count
    masks = suffix_layer(n, d)
    waiting = {(u, v) for u, v in assignments(n) if u.bit_count() == a and v.bit_count() == b}
    covers = {m: {(u, v) for u, v in waiting
                  if (m & u).bit_count() == x and (m & v).bit_count() == y} for m in masks}
    assert all(sum(r in s for s in covers.values()) == freq for r in waiting)
    family = Counter()
    for _ in range((2*n+1) * (count//freq+1)):
        best = min(masks, key=lambda m: len(waiting - covers[m]))
        assert len(waiting)*freq <= len(waiting & covers[best])*count
        waiting -= covers[best]
        family[best] += 1
    assert not waiting
    return family


def slack(n, depth):
    if not depth:
        return (2*n+1)*2
    return (n+1)**9 * slack(n, depth-1)**2


@lru_cache(maxsize=None)
def cover(counts, targets, depth=2):
    """Combine greedy covers on blocks of at most a quarter of the positions."""
    if not depth:
        return block(counts, targets)
    n, d = sum(counts), sum(targets)
    freq = frequency(counts, targets)
    assert freq
    family = Counter()
    for left in product(*(range(c+1) for c in counts)):
        if sum(left) != n//2:
            continue
        right = tuple(c-i for c, i in zip(counts, left))
        for u in product(*(range(t+1) for t in targets)):
            v = tuple(t-i for t, i in zip(targets, u))
            if (n+1)**3 * frequency(left, u) * frequency(right, v) < freq:
                continue
            for mask, i in cover(left, u, depth-1).items():
                for other, j in cover(right, v, depth-1).items():
                    family[mask | other << (n//2)] += i*j
    assert family and all(mask.bit_count() == d for mask in family)
    assert sum(family.values())*freq <= slack(n, depth) * comb(n, d)
    return family


def schedule(n, a, b):
    dims, _ = profile(n, a, b)
    counts = a, b, n-a-b
    targets = a-dims.a, b-dims.b, dims.d-dims.k
    return cover(counts, targets)


def profiles(n):
    # The formal enumeration clamps invalid pairs. Keep the repetitions.
    return Counter((min(a, b, n-b), b) for a, b in product(range(n+1), repeat=2))


def equal(x, y, z, stats, save=None, full=False, steps=2, pool_size=24):
    n = len(x).bit_length() - 1
    out = [0] * (1 << n)
    for (a, b), repeats in profiles(n).items():
        dims, bits = profile(n, a, b)
        for mask, copies in schedule(n, a, b).items():
            order = locations(n, mask)
            data = [[None] * (1 << n) for _ in range(3)]
            for row, arr in zip(data, (x, y, z)):
                for i, v in enumerate(arr):
                    row[packed(order, i)] = v
                assert None not in row
            args = dims, bits if save is None else save, stats, full, steps, pool_size
            tab = chart(data, *args)
            rev = chart((data[1], data[0], data[2]), *args)
            stats['charts'] += 2
            stats['duplicate_masks'] += repeats*copies - 1
            for s in range(1 << n):
                j = packed(order, s)
                out[s] += repeats*copies*(tab[j]+rev[j])
    exact = oracle_equal(x, y, z)
    assert list(map(bool, out)) == list(map(bool, exact))
    assert all(reported >= count for reported, count in zip(out, exact))
    stats['redundant_outputs'] += sum(i > j > 0 for i, j in zip(out, exact))
    stats['equality_queries'] += 1
    return out


def solve(f, g, stats, save=None, full=False):
    n = len(f).bit_length() - 1
    assert len(f) == len(g) == 1 << n
    width = max(abs(v).bit_length() for arr in (f, g) for v in arr)
    shift = 1 << width
    h = [0] * (1 << n)
    for j in reversed(range(width + 1)):
        x, y = [[(v + shift) >> j for v in arr] for arr in (f, g)]
        counts = [equal(x, y, [2 * value + bit for value in h], stats, save, full,
                        steps=1 if full else 2, pool_size=8 if full else max(32, 2*width)) for bit in (0, 1)]
        h = [2 * v + (0 if a else 1 if b else 2) for v, a, b in zip(h, *counts)]
        assert h == oracle(x, y)
    return [v - 2 * shift for v in h]


def check_tickets():
    for m in range(7):
        total_right = 0
        for delta in range(1 << m):
            buckets = defaultdict(list)
            r = delta.bit_count()
            for locked, b in right_items(m, delta):
                buckets[locked, b & ~delta].append(b)
            assert sum(map(len, buckets.values())) == 2**(m-r) * 3**r
            total_right += 2**(m-r) * 3**r
            for i in range(m+1):
                for j in range(m+1-i):
                    items = list(left_items(m, i, j, delta))
                    seen = Counter()
                    for donor, union in items:
                        for b in buckets[donor & delta, union & ~donor & ~delta]:
                            if b.bit_count() != j:
                                continue
                            recv = donor ^ (delta & ~b)
                            assert union == recv | b and not (donor & b)
                            seen[recv, b] += 1
                    expected = Counter((a, b) for a, b in assignments(m)
                                       if a.bit_count() == i and b.bit_count() == j
                                       and (a ^ (delta & ~b)).bit_count() == i)
                    assert seen == expected
                    for left, move in WEIGHTS:
                        assert len(items)*weight(left, i, j, m-i-j) <= volume(left, m, r)
                        assert len(seen)*weight(move, i, j, m-i-j) <= volume(move, m, r)
        assert total_right == 5**m
        for t in range(5):
            code(m, t)


def check_covers(stats):
    for n in range(11):
        groups = defaultdict(list)
        for u, v in assignments(n):
            if u.bit_count() <= v.bit_count():
                groups[u.bit_count(), v.bit_count()].append((u, v))
        assert set(groups) == set(profiles(n))
        for (a, b), rows in groups.items():
            dims, _ = profile(n, a, b)
            family = schedule(n, a, b)
            stats['distinct_masks_by_rank'] += len(family)
            stats['cover_pairs'] += len(rows)
            for u, v in rows:
                mask = next(mask for mask in family if (mask & u).bit_count() == dims.x
                            and (mask & v).bit_count() == dims.k-dims.x)
                order = locations(n, mask)
                i, j = packed(order, u), packed(order, v)
                assert i & j == 0 and (i | j) == packed(order, u | v)
                prefix = (1 << dims.m)-1
                assert (i & prefix).bit_count() == dims.a and (j & prefix).bit_count() == dims.b
                assert ((i | j) >> dims.m).bit_count() == dims.k


def check_codes():
    for m in range(5):
        for t in range(3):
            copies = [Counter() for _ in range(1 << t)]
            for rows in product(range(1 << m), repeat=t):
                shifts = addresses(rows)
                leaders = sum(a == min(a ^ (delta & ~b) for delta in shifts)
                              for a, b in assignments(m))
                fixes = sum(3 ** (m - delta.bit_count()) for delta in shifts)
                assert leaders * 2 ** t == fixes
                for i, d in enumerate(shifts):
                    copies[i][d] += 1
            for counts in copies[1:]:
                assert len(counts) == 2 ** m and len(set(counts.values())) == 1


def transform(rows, stride):
    """Simultaneous row rotations at every frequency."""
    length = len(rows)
    if length == 1:
        return rows
    even = transform(rows[::2], 2 * stride)
    odd = transform(rows[1::2], 2 * stride)
    m = len(rows[0])
    h = length // 2
    return [[even[k % h][a] + odd[k % h][(a + stride*k) % m]
             for a in range(m)] for k in range(length)]


def quadratic(f, g):
    n = len(f)
    return [sum(f[i] * g[(z-i) % n] for i in range(n)) for z in range(n)]


def cyclic(f, g):
    """Recursive multiplication with exact integer division and cyclic carry."""
    p = len(f).bit_length() - 1
    assert len(f) == len(g) == 1 << p
    if p <= 5:
        return quadratic(f, g)
    low, high = 1 << (p // 2), 1 << (p - p // 2)
    stride = 4 * low // high

    def blocks(f):
        padded = [f[i*low:(i+1)*low] + [0]*(3*low) for i in range(high)]
        return transform(padded, stride)

    products = [cyclic(x, y) for x, y in zip(blocks(f), blocks(g))]
    # The inverse uses negative shifts. Equivalently, index the forward
    # transform by the negative of the output block number.
    rows = transform(products, -stride)
    out = [0] * (high * low)
    for k in range(high):
        for t in range(2*low):
            value, rem = divmod(rows[k][t] - rows[k][t+2*low], high)
            assert rem == 0
            out[(k*low + t) % len(out)] += value
    return out


def check_cyclic(stats):
    rng = Random(972335)
    for p in range(12):
        n = 2**p
        for b in (0, 4, 40, 95):
            f, g = [[rng.randint(-(1 << b), 1 << b) for _ in range(n)] for _ in range(2)]
            assert cyclic(f, g) == quadratic(f, g)
            stats['cyclic_checks'] += 1
    for p in range(6, 10):
        n = 2**p
        for i in (0, 1, n//2-1, n//2, n-1):
            f = [0]*n
            f[i] = (-1)**i * (1 << 261)
            g = list(range(n))
            assert cyclic(f, g) == quadratic(f, g)
            stats['cyclic_checks'] += 1


def check_residues():
    for modulus in range(1, 16):
        for shift in (0, 2):
            ambient = (1 << (2 * modulus - 1).bit_length()) << shift
            for x, y, z in product(range(-9, 10), repeat=3):
                d = x % modulus + y % modulus - z % modulus
                assert ((d % ambient == 0) + ((d - modulus) % ambient == 0)
                        == ((x + y - z) % modulus == 0))


def check_variants(stats):
    def sequential(m, f, g, leaf):
        if len(f) == 1 << m:
            return leaf(f, g)
        r = len(f) // 2
        u = sequential(m, f[:r], g[:r], leaf)
        v = sequential(m, f[r:], g[:r], leaf)
        w = sequential(m, f[:r], g[r:], leaf)
        return u + list(map(min, v, w))

    def compare(f, g, leaf=oracle):
        size = len(f)
        n = size.bit_length() - 1
        assert size == len(g) == 1 << n
        expected = [min((f[t] + g[s-t], t) for t in range(s+1) if t & s == t)
                    for s in range(size)]
        values = [v for v, _ in expected]
        kept = (100*n)//149
        assert sequential(kept, f, g, leaf) == values
        width = max(abs(v).bit_length() for arr in (f, g) for v in arr)
        x = [size*v+t for t, v in enumerate(f)]
        y = [size*v for v in g]
        assert max(abs(v) for v in x+y) < 1 << (n+width)
        assert [divmod(v, size) for v in leaf(x, y)] == expected
        assert [divmod(v, size) for v in sequential(kept, x, y, leaf)] == expected
        stats['variant_pairs'] += 1

    for n, alphabet in ((0, (-1, 0, 1)), (1, (-1, 0, 1)), (2, (-1, 1))):
        size = 1 << n
        for a in product(alphabet, repeat=2*size):
            compare(a[:size], a[size:])
    rng = Random(224515)
    for n in range(10):
        size = 1 << n
        for bits in (0, 1, 31, 63, 127, 257, 1025):
            limit = (1 << bits) - 1
            alphabet = (-limit, -limit, -limit//2, 0, limit)
            compare(*([rng.choice(alphabet) for _ in range(size)] for _ in range(2)))
        compare([-17]*size, [-1]*size)
        compare([-t for t in range(size)], [0]*size)
    # Exercise both reductions with the full sharing procedure at small parameters.
    for n in range(3):
        size = 1 << n
        compare([t%2-1 for t in range(size)], [1-t%3 for t in range(size)],
                lambda f, g: solve(f, g, stats, save=0, full=True))


def worked_example():
    """Check the false hit and both carries in the paper's two-row example."""
    dims = Dims(4, 2, 2, 1, 1, 1)
    x, y, z = [[0]*64 for _ in range(3)]
    x[1 | 16], x[1 | 32] = 2, 6
    x[4 | 16], x[4 | 32] = 4, 3
    y[2 | 16], y[2 | 32] = 7, 3
    z[3 | 48] = 7
    row = (1, 2, 3)
    data = (x, y, z)
    coeffs = Counter((a % 5 + b % 5) % 16 for i in (1, 4)
                     for a, b, _ in raw(data, dims, (i, 2, 3)))
    assert coeffs == {3: 1, 5: 2, 7: 1}
    for mu, nu in POWERS:
        mixture = sum(a**mu * b**nu for i in (1, 4)
                      for a, b, _ in raw(data, dims, (i, 2, 3)) if (a+b) % 5 == 2)
        assert mixture == 4**mu * 3**nu
    corrected = dense(data, dims, [0, 7], [0]*4, 5, Counter(), True, True)
    assert corrected[row] == [0]*len(POWERS)
    check_moments(data, dims, corrected, 5, Counter())
    print("The two-row example removed the false hit in all six moments.")


def check():
    worked_example()
    if not __debug__:
        raise RuntimeError('Run this test with Python assertions enabled.')
    rng = Random(471133)
    stats = Counter()
    check_tickets()
    check_codes()
    check_covers(stats)
    check_cyclic(stats)
    check_residues()
    check_variants(stats)
    for n in range(6):
        for m in range(n + 1):
            d = n - m
            data = tuple([rng.randrange(-16, 17) for _ in range(1 << n)] for _ in range(3))
            for k in range(d + 1):
                for t in sorted({0, 1, 2, m + 1}):
                    moves = addresses([rng.getrandbits(m) for _ in range(t)])
                    for modulus in (1, 2, 5, 9, 17):
                        weights = [rng.getrandbits(k + 5) if modulus > 2 else 0 for _ in range(m)]
                        for i in range(m+1):
                            for j in range(m+1-i):
                                for x in range(k+1):
                                    dims = Dims(m, d, k, i, j, x)
                                    tab = dense(data, dims, moves, weights, modulus, stats, True, True)
                                    check_moments(data, dims, tab, modulus, stats)
                                    stats['standalone_trials'] += 1
            equal(*data, stats, save=0, steps=1, pool_size=48)
    # All four prime choices collide. A second batch must certify the remaining cells.
    targets = [0] * 16
    for i, prime in enumerate((2, 3, 5, 7)):
        targets[1 << i] = prime
    vals = chart(([0]*16, [0]*16, targets), Dims(4, 0, 0, 1, 0, 0), 0, stats, True, 1, 4)
    assert not any(vals) and stats['later_batches'] > 0
    # Signed residuals can cancel in a linear checksum.
    assert energy(0, [2, 0, 0, 2, 0, 0]) > 0
    data = ([0, -2, 2, 0], [0]*4, [0]*4)
    dims = Dims(0, 2, 2, 0, 0, 1)
    tab = dense(data, dims, [0, 0, 0, 0], [], 2, stats, True, True)
    assert not check_moments(data, dims, tab, 2, stats)
    assert stats['duplicate_samples'] > 0 and 0 < stats['stored_offers'] < stats['right_entries']
    # Use actual phase and prime searches with nontrivial address sets.
    data = tuple([rng.randrange(-9, 10) for _ in range(32)] for _ in range(3))
    dims = Dims(3, 2, 2, 1, 0, 1)
    chart(data, dims, 0, stats, True, 1, 16)
    for n in range(5):
        size = 1 << n
        zeros = [0] * size
        cases = [(zeros, zeros), ([2] * size, [-5] * size),
                 ([i % 3 - 1 for i in range(size)], [i % 2 for i in range(size)])]
        for _ in range(8):
            cases.append(tuple([rng.randrange(-20, 20) for _ in range(size)] for _ in range(2)))
        for ci, (f, g) in enumerate(cases):
            result = solve(f, g, stats, save=None if ci % 2 else 0)
            assert result == oracle(f, g)
            stats['instances'] += 1
            if n <= 2 and ci <= 2:
                assert solve(f, g, stats, save=0, full=True) == oracle(f, g)
                stats['instances'] += 1
                stats['full_instances'] += 1
    for width in (63, 64, 129, 257):
        u = 1 << width
        f = [-u, u - 1, 0, -u + 1]
        g = [u - 1, -u, u, -u + 2]
        assert solve(f, g, stats) == oracle(f, g)
        stats['instances'] += 1
    for key in ('failures', 'debits', 'moving_debits', 'later_batches', 'repeated_primes',
                'duplicate_masks', 'redundant_outputs'):
        assert stats[key] > 0
    print('All comparisons passed.', dict(stats))


if __name__ == '__main__':
    check()
