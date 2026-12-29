import json
import subprocess
import sys
from pathlib import Path

import numpy as np

code = Path(sys.argv[1]).resolve() / "checks/code"
sys.path.insert(0, str(code))
from complement import pair_columns
from design import design_matrix, read

reps = read("law_reps")["7"]
left, right = pair_columns(reps)
source = (
    (code / "law_ranks.cpp").read_text().split("// Given an echelon")[0]
    + r"""
int main(){
 int m,n;
 cin>>m>>n;vector<Vec> a(m,Vec(n));for(auto& row:a)for(auto& y:row)cin>>y;
 int r=rank_over_Q(a);vector<int> piv;vector<bool> occupied(n,false);
 for(int k=0;k<r;k++){
  int j=0;while(j<n&&a[k][j]==0)j++;
  assert(j<n&&(piv.empty()||j>piv.back()));piv.push_back(j);occupied[j]=true;
 }
 for(int l=0;l<n;l++)if(!occupied[l]){
  vector<mpq_class> x(n);x[l]=1;
  for(int k=r-1;k>=0;k--){
   int j=piv[k];mpq_class s=0;
   for(int b=j+1;b<n;b++)if(a[k][b]!=0&&x[b]!=0)s+=a[k][b]*x[b];
   x[j]=-s/a[k][j];
  }
  Z scale=1;
  for(auto&t:x)mpz_lcm(scale.get_mpz_t(),scale.get_mpz_t(),t.get_den_mpz_t());
  cout<<l;for(auto&t:x)cout<<" "<<scale*t;cout<<endl;
 }
}
"""
)
Path("null.cpp").write_text(source)
subprocess.run(
    ["g++", "-O3", "-std=c++20", "null.cpp", "-o", "null", "-lgmpxx", "-lgmp"],
    check=True,
)
data = dict(pairs=[[reps[i], reps[j]] for i, j in zip(left, right)], examples=[])
for words in ["17ccfff 337ddff 377cdff 37dddff", "337cdff 337dfff 377cdff 377ddff"]:
    case = {"words": words.split()}
    M = design_matrix(case["words"], reps, False)
    for sign in (-1, 1):
        B = M[:, left] + sign * M[:, right]
        B = np.unique(
            B * np.sign(B[np.arange(len(B)), np.argmax(B != 0, axis=1)])[:, None],
            axis=0,
        )
        np.savetxt("in.txt", B, fmt="%d", header="%d %d" % B.shape, comments="")
        with open("in.txt") as f:
            out = subprocess.check_output(["./null"], stdin=f, text=True)
        ker = [list(map(int, row.split())) for row in out.splitlines()]
        print(
            words,
            sign,
            len(ker),
            max(len(str(abs(a))) for row in ker for a in row),
            flush=True,
        )
        case["odd" if sign == -1 else "even"] = ker
    data["examples"].append(case)
    Path("rank-certificate.json").write_text(
        json.dumps(data, separators=(",", ":")) + "\n"
    )
