"""Small persistent AVL dictionaries for the executable example.

Empty trees and absent values use None. Integer keys need no bound.
"""

from __future__ import annotations


class Node:
    __slots__ = ("key", "value", "left", "right", "height", "size")

    def __init__(self, key, value, left=None, right=None):
        self.key = key
        self.value = value
        self.left = left
        self.right = right
        self.height = 1 + max(height(left), height(right))
        self.size = 1 + size(left) + size(right)


def height(t):
    return t.height if t else 0


def size(t):
    return t.size if t else 0


def balance(k, v, a, b):
    if height(a) > height(b) + 1:
        s = a.right
        if height(s) > height(a.left):
            return Node(s.key, s.value, Node(a.key, a.value, a.left, s.left),
                        Node(k, v, s.right, b))
        return Node(a.key, a.value, a.left, Node(k, v, s, b))
    if height(b) > height(a) + 1:
        s = b.left
        if height(s) > height(b.right):
            return Node(s.key, s.value, Node(k, v, a, s.left),
                        Node(b.key, b.value, s.right, b.right))
        return Node(b.key, b.value, Node(k, v, a, s), b.right)
    return Node(k, v, a, b)


def put(t, k, v=True):
    """Return a new root. Assigning None removes a key."""
    if t is None:
        return None if v is None else Node(k, v)
    if k < t.key:
        return balance(t.key, t.value, put(t.left, k, v), t.right)
    if t.key < k:
        return balance(t.key, t.value, t.left, put(t.right, k, v))
    if v is not None:
        return Node(k, v, t.left, t.right)
    if t.left is None or t.right is None:
        return t.left or t.right
    s = first(t.right)
    return balance(s.key, s.value, t.left, put(t.right, s.key, None))


def first(t):
    while t.left:
        t = t.left
    return t


def last(t):
    while t.right:
        t = t.right
    return t


def get(t, k):
    while t:
        if k < t.key:
            t = t.left
        elif t.key < k:
            t = t.right
        else:
            return t.value
    return None


def ceil(t, k):
    hit = None
    while t:
        if t.key < k:
            t = t.right
        else:
            hit = t
            t = t.left
    return hit


def floor(t, k):
    hit = None
    while t:
        if k < t.key:
            t = t.left
        else:
            hit = t
            t = t.right
    return hit


def items(t, lo=None, hi=None):
    """Increasing items with lo <= key <= hi. Either bound can be open."""
    if not t:
        return
    if lo is None or lo < t.key:
        yield from items(t.left, lo, hi)
    if (lo is None or not t.key < lo) and (hi is None or not hi < t.key):
        yield t.key, t.value
    if hi is None or t.key < hi:
        yield from items(t.right, lo, hi)


def ceiling(period, t, x):
    """First periodic entry at least x. Return both lifted coordinates."""
    s = x % period
    hit = ceil(t, s)
    shift = x - s
    if hit is None:
        hit = first(t)
        shift += period
    return hit.key + shift, hit.value + shift


def next_key(period, t, x):
    if t is None:
        return x + period
    return ceiling(period, t, x)[0]
