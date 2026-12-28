"""Reproduce the known Z/27 threshold and count size profiles for Z/81."""
from itertools import combinations


def missing_example(n, size, target):
    """Find an increasing set with no three distinct elements summing to target."""
    calls = 0

    def search(chosen, available):
        nonlocal calls
        calls += 1
        needed = size - len(chosen)
        if needed == 0:
            return chosen
        while available.bit_count() >= needed:
            bit = available & -available
            available ^= bit
            b = bit.bit_length() - 1
            # Earlier choices are all smaller than b. Exclude only future terms.
            allowed = available
            for a in chosen:
                allowed &= ~(1 << ((target - a - b) % n))
            answer = search(chosen + (b,), allowed)
            if answer is not None:
                return answer
        return None

    example = search((), (1 << n) - 1)
    if example is not None:
        assert len(set(example)) == size
        assert all(sum(t) % n != target for t in combinations(example, 3))
    return example, calls


def main():
    # Translation shifts a three-term sum by 3b, negation exchanges 1 and 2 mod 3.
    # Therefore missing targets 0 and 1 represent all the targets modulo 27.
    n = 27
    for size, target in [(12, 0), (13, 0), (13, 1)]:
        example, calls = missing_example(n, size, target)
        assert (example is not None) == (size == 12)
        print(f"mod {n}, size {size}, missing {target}: {example}, nodes {calls}")
    profiles = sum(0 <= 31 - x - y <= 27 for x in range(28) for y in range(28))
    assert profiles == 498
    print(f"mod 81, size 31: {profiles} ordered size profiles only")


if __name__ == "__main__":
    main()
