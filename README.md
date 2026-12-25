# Erdős problem 151: all graphs on at most 46 vertices

[Erdős problem 151](https://www.erdosproblems.com/151) asks whether every graph on n vertices has a set of at most n − H(n) vertices meeting every maximal clique, where H(n) is the independence number guaranteed in triangle-free graphs on n vertices. The full problem is open.

[PROOF.md](PROOF.md) gives a draft proof for every graph with **n ≤ 46**. The previous bound for all graphs that we found was n ≤ 39 ([veljjanoski/erdos151](https://github.com/veljjanoski/erdos151)).

**Status:** AI-written draft (Claude). No human referee, no Lean proof.

| file | what it does |
|---|---|
| `links.py` | table of connected cubic graphs on ≤ 8 vertices |
| `closure.py` | the finite check (seconds) |
| `closure2.py` | the same check, written independently (minutes) |
| `control.py` | the check with its key constraint off; must find K5, K3,3,3 and a 10-vertex graph |
| `lemmas.py` | random tests of the lemmas |

Run with Python 3, `pip install networkx python-sat`.
