"""Translate the prefix tree emitted by Lean to checked C++ for test runs only."""

from sys import stdin


tokens = iter(stdin.read().split())
ops = {"+": "add", "-": "sub", "*": "mul", "/": "divv", "%": "rem",
       "L": "left", "R": "right", "<": "lt"}


def number(limit):
    x = int(next(tokens))
    if not 0 <= x < limit:
        raise ValueError(x)
    return str(x)


def expr():
    node = next(tokens)
    if node == "lit":
        return f"word({number(1 << 32)}ULL)", 1
    if node == "reg":
        return f"word(r{number(1024)})", 1
    if node == "load":
        bank = number(32)
        a, t = expr()
        return f"word(at({bank}, {a}))", t + 1
    a, t = expr()
    b, v = expr()
    return f"{ops[node]}({a}, {b})", t + v + 1


def code(depth=1, live=True):
    def emit(s):
        if live:
            print("  " * depth + s)
    node = next(tokens)
    if node == "skip":
        emit("time += 1;")
    elif node == "seq":
        emit("time += 1;")
        code(depth, live)
        code(depth, live)
    elif node == "store":
        bank = number(32)
        a, t = expr()
        x, v = expr()
        emit(f"time += {t + v + 1};")
        emit(f"at({bank}, {a}) = {x};")
    elif node == "branch":
        test, t = expr()
        emit(f"time += {t + 1};")
        emit(f"if ({test}) {{")
        code(depth + 1, live)
        emit("} else {")
        # Test lengths have K <= 15, hence height < 64. Parse the full tree
        # and make entry to the other branch a test failure.
        small = test == "lt(word(r6), word(64ULL))"
        if small:
            emit('  throw std::runtime_error("unexpected large-input branch");')
        code(depth + 1, live and not small)
        emit("}")
    elif node in ("bind", "repeat"):
        r = number(1024)
        val, t = expr()
        # Evaluate in the previous lexical scope even if a register is rebound.
        emit("{")
        emit(f"  const W val{depth} = {val};")
        if node == "bind":
            emit(f"  time += {t + 1};")
            emit(f"  const W r{r} = val{depth};")
            code(depth + 1, live)
        else:
            emit(f"  time += {t + 2} + 2 * val{depth};")
            emit(f"  for (W r{r} = 0; r{r} < val{depth}; ++r{r}) {{")
            code(depth + 2, live)
            emit("  }")
        emit("}")
    else:
        raise ValueError(node)


code()
if next(tokens, None) is not None:
    raise ValueError("extra data")
