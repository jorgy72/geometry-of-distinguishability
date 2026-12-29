"""Supply integer coefficients to nine_check. The masks and orders follow."""
import json,sys
from pathlib import Path
name=sys.argv[1] if len(sys.argv)>1 else "nine_fixed.json"
Z=json.loads((Path(__file__).resolve().parents[1]/'evidence'/name).read_text())
for m in range(37):
    row=[0]*2435
    for i,c in Z.get(str(m),[]):
        assert not row[i] and type(c)==int and 0<=i<len(row)
        row[i]=c
    print(*row)
