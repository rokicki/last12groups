"""Propose a lower bound for each open patch end from the existing audit."""
from prices1 import prices, link, Path
from receipts import check_fours


def encode(rows, sign):
    for record, fee in sorted(rows.items(), key=lambda row: link(row[0], sign)):
        assert -2**31 <= fee < 2**31
        yield str(link(record, sign)*2**32 + fee + 2**31)


def ends(path, forward, backward):
    data = list(encode(forward,1)) + list(encode(backward,0))
    path.write_text("\n".join(data)+"\n", encoding="ascii")
    print(path.name, len(data))


if __name__ == "__main__":
    start, finish = check_fours(*prices())
    folder = Path(__file__).resolve().parent
    ends(folder/"starts1.txt", start, finish)
    ends(folder/"stops1.txt", finish, start)
