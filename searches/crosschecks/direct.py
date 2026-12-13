"""Scan every actual power by ordinary decimal modular doubling, without a tree."""
import sys

limit = int(sys.argv[1])
cap = 80
modulus = 10**cap
periods = [0] + [4 * 5**(j-1) for j in range(1, cap+1)]
counts = [1] + [0]*cap
least = [0] + [limit+1]*cap
solutions = []
suffix = 1
for m in range(limit+1):
    x = suffix
    j = 0
    while j < cap and x % 10 <= 4:
        x //= 10
        j += 1
        if j <= m <= periods[j]:
            counts[j] += 1
            least[j] = min(least[j], m)
    if j == cap:
        power = 1 << m
        while power and power % 10 <= 4:
            power //= 10
        if not power:
            solutions.append(m)
    suffix = (suffix * 2) % modulus
print('N =', limit)
print('solutions m:', *solutions)
print(f'unresolved at {cap}: {counts[cap]}')
for j, n in enumerate(counts):
    if n:
        print(f'depth {j}: {n} least {least[j]}')
