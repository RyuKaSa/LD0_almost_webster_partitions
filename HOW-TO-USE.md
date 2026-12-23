# How to use this result

_The text below was written by Claude Opus 5.6 and is copied without change from the original attempt._

You have k products. Product i needs d_i units in each period of D units. In which order do you make them, so that each product is spread evenly?
The same question occurs for the order of seats between parties, for turns between users, and for time slots.

## 1. The rule (no computer necessary)

1. For each product, calculate the ideal position of its n-th unit: **⌈(n − 1/2) · D / d_i⌉** (round up).
2. If one product must stay exactly on its ideal positions, reserve these positions.
3. Sort all other units by their ideal position. If two units have the same ideal position, use any order.
4. Put the first unit in the first free position, the second unit in the second free position, and so on.

The order repeats with the period D.

## 2. What the theorems guarantee

The error is the largest distance between a unit and its ideal position.

| Situation | Guaranteed error | Lean theorem |
|---|---|---|
| 3 products, one exact with a share of less than 1/2 | 1 | `webster_three`, `webster_three_rational` |
| k products, no exact product | ⌊k/2⌋ | `webster_all_perturbed` |
| k products, product x exact with the share d | each E with 2E(1 − d) > k − 2 | `webster_one_exact` |

No rule can give a smaller bound than ⌊k/2⌋ for all inputs with k products (`floor_half_is_optimal`).
For a special input, the error can be smaller than the guaranteed error.

## 3. The program

`computation/partition.py` applies the rule. It needs only Python 3. The numbers are the units of each product in one period:

```
python3 computation/partition.py 7 3 10 --exact 1
```

`--exact 1` keeps product 1 on its ideal positions. Leave it out if all products can move. The last lines of the output are:

```
order in one period: 3 1 3 2 1 3 3 1 3 1 2 3 1 3 3 1 2 3 1 3
largest error: 1   guaranteed: 1
```

## 4. The theorem in your own Lean file

Compile `Proof.lean` one time, then import it. In the folder `proof/`, make a file `Use.lean`:

```lean
import Proof
open Webster

example : ∃ a b c b' c' : Nat → Nat, IsWebster (2 / 9 : Rat) a ∧ IsWebster (3 / 9 : Rat) b ∧ IsWebster (4 / 9 : Rat) c ∧
    IsPartition 3 (triple a b' c') ∧ Within 1 b' b ∧ Within 1 c' c :=
  webster_three_rational (2 / 9) (3 / 9) (4 / 9) (by grind) (by grind) (by grind) (by grind) (by grind)
```

Then run:

```
lean Proof.lean -o Proof.olean && LEAN_PATH=. lean Use.lean
```

No error message means that Lean accepts the example. The general theorems are for each linearly ordered field with the `Lean.Grind` classes
of core Lean. The use with the real numbers of Mathlib was not tested.

## 5. When you must not use it

- **An exact share of 1/2 or more:** the error 1 is not guaranteed. For (1/2, 1/4, 1/4) with the first product exact, it is impossible. Make a different product exact.
- **Two exact products:** the theorems permit only one.
- **Smallest possible count error:** this rule controls the *position* of each unit. If you must keep the *number of units made until now* as near as possible
  to the ideal number, use the methods for the product rate variation problem (for example, Steiner and Yeomans, 1993).

## 6. How to cite

Use [CITATION.cff](CITATION.cff). Please also cite the source of the question: X. Li, *Webster sequences, apportionment problems, and just-in-time
sequencing*, Discrete Applied Mathematics 306 (2022), 52-69, [doi:10.1016/j.dam.2021.09.020](https://doi.org/10.1016/j.dam.2021.09.020).
