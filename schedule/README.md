# [27 participants](Schedule-27.pdf)

The first page is for the facilitator. Print one-sided on A4 in landscape, use a separate table for each number and put three chairs at each table. Cut along the lines in the remaining pages and give out one card per person. Announce each round to everyone. The top line on a card is the round and the number underneath is the table. No names are stored here.

Assign the seven designated participants numbers 01 through 07, and everyone else 08 through 27. Number the tables 01 through 09. Everyone meets each of the other 26 people once, over 13 rounds. Whenever two designated participants meet, the third is also designated. Seven triples consist entirely of designated participants. On the first page they are shown in bold.

Participant 01 stays at Table 01. Everyone else visits all nine tables, four of them twice and five once. They change tables after each round. The last table differs from the first too.

## Seating constraints

A participant has a fixed table if every active round assigns them the same table. Each table holds exactly one triple. In the 27-person plan, two fixed participants would either never meet or meet every round. Therefore one is the largest possible number with a fixed table.

## How the labels correspond to the paper

The [input CSV](KTS-27-7.csv) uses zero-based labels. The printable plan adds one to each label, reorders the rounds and assigns triples to tables. The [permutations](plan-27.json) specify the zero-based source round in `order` and the zero-based positions of the triples within each source round in `tables`. No triple or partition into rounds has changed. See the [mathematical proof](../paper/main.pdf) for the underlying design.

## Reproduce the checks

Python 3.10+ and Poppler with `pdftotext` suffice for verification. Building the PDF also uses pdfLaTeX with the Helvetica, geometry, xcolor and eso-pic packages. From this directory use an unused output name for the reconstructed copy.

```sh
python3 -IBO check.py
python3 -IBO make.py regenerated
python3 -IBO check.py regenerated
```

The checker reads text positions from the actual PDF, reconstructs the schedule independently of the two permutations and compares the rounds with the CSV. This plan assumes full attendance. It has not been tested with participants.
