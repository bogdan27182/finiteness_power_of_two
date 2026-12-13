"""Independent unbounded-in-m reference by direct evaluation of every CRT lift."""
import sys

H = int(sys.argv[1])
nodes = [0]*(H+1)
steps = [0]*(H+1)
max_e = [0]*(H+1)
last = [0]*(H+1)
solutions = {0}


def next_digit(e, j):
    n = j+1
    return ((pow(2, e-n, 5**n) << n) // 10**j) % 10


def visit(e, j, h):
    nodes[h] += 1
    max_e[h] = max(max_e[h], e)
    while True:
        assert j <= e
        last[h] = max(last[h], j)
        steps[h] += 1
        if h < H:
            for q in range(1,5):
                child = e + 4*q*5**(j-1)
                if next_digit(child, j) <= 4:
                    visit(child, j+1, h+1)
        if next_digit(e,j) > 4:
            if j == e:
                solutions.add(e)
            break
        j += 1


for root in (1,2):
    visit(root,1,0)
for h in range(H+1):
    print(f'h={h} nodes={nodes[h]} evaluations={steps[h]} last_position={last[h]} max_partial_exponent={max_e[h]}')
print('solutions:', *sorted(solutions))
