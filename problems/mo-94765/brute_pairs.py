"""Independent small-range check using explicit pairs and decimal strings."""
from itertools import combinations
import argparse

def check(length):
    lower, upper = 10**(length-1), 10**length
    grouped = {}
    digit_sum = lambda t: sum(map(int, str(t)))
    for x in range(lower,upper):
        if x%10:
            grouped.setdefault(digit_sum(x),[]).append(x)
    total = 0
    maximum = 0
    worst = []
    for inputs in grouped.values():
        for a,b in combinations(inputs,2):
            total += 1
            first = next((n for n in range(2,b) if digit_sum(n*a)!=digit_sum(n*b)),None)
            if first is None: raise AssertionError((a,b))
            if first > maximum:
                maximum = first
                worst = [(a,b)]
            elif first == maximum:
                worst.append((a,b))
    print(length,total,maximum,worst)

if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("length",nargs="+",type=int)
    for d in p.parse_args().length: check(d)
