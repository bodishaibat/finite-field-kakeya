"""Quick structural tests. Run verify.py on Linux for the actual proof check."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
def read(name):
    return (root / name).read_text(encoding="utf-8")

def check(test, explanation):
    if not test:
        raise ValueError(explanation)

def inspect():
    files = {'.'.join(p.relative_to(root).with_suffix('').parts):p.read_text(encoding="utf-8")
             for p in root.rglob("*.lean") if ".lake" not in p.relative_to(root).parts}
    check(len(files) == 39, "Unexpected Lean file count")
    cfg = json.loads(read("comparator.json"))
    check(set(cfg["permitted_axioms"]) == {"propext","Quot.sound","Classical.choice"}, "Axiom allowlist")
    check(cfg["challenge_module"]=="Challenge" and cfg["solution_module"]=="Solution", "Challenge mapping")
    names = ["planeEndpoint","planeRange","planeSup","lineMoment"]
    check(cfg["theorem_names"]==["FiniteKakeya."+k for k in names], "Comparison list")
    def signatures(key):
        return re.findall(r"(?ms)^theorem (\w+) (.*?) := by", files[key])
    check(signatures("Challenge")==signatures("Solution"), "Statement mismatch")
    check([n for n,_ in signatures("Challenge")]==names, "Unexpected theorem")
    check(len(files["Challenge"].encode()) <= 102400 and len(files["Challenge"].splitlines())<=1000,"Challenge limit")
    check(len(re.findall(r"(?m)^  sorry$",files["Challenge"]))==4,"Challenge declarations")
    deps = {}
    for key,s in files.items():
        check(s.startswith("module\n") and len(s.splitlines())<=10000, key+" module header or length")
        if key!="Challenge":
            check(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool)\b",s), key+" proof marker")
        deps[key]=set()
        for mod in re.findall(r"(?m)^(?:public )?import (\S+)",s):
            if mod.startswith("Mathlib."):
                continue
            check(mod in files, key+" missing import "+mod)
            deps[key].add(mod)
    check(not deps["Challenge"],"Project import in challenge")
    visited=set()
    def walk(key,path):
        check(key not in path, "Cyclic import")
        if key in visited:
            return
        for child in deps[key]:
            walk(child,path+[key])
        visited.add(key)
    walk("Solution",[])
    check(visited==set(files)-{"Challenge"}, "Solution import closure")
    check(read("lean-toolchain").strip()=="leanprover/lean4:v4.37.1","Lean pin")
    packages=json.loads(read("lake-manifest.json"))["packages"]
    check(all(re.fullmatch("[0-9a-f]{40}",p["rev"]) for p in packages), "Unpinned dependency")
    check(next(x["rev"] for x in packages if x["name"]=="mathlib")=="58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf","Mathlib pin")
    check("Attribution-NonCommercial 4.0 International" in read("LICENSE"),"Licence mismatch")
    print("Source checks passed for 36 development files, the root module and four statement pairs.")

if __name__ == "__main__":
    inspect()
