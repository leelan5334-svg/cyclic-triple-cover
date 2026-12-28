"""Build the extension for all cyclic orders, including the earlier branches."""
import argparse, hashlib, json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
from prove import ROOT,SRC,REV,PIN,require,environment
OUT=ROOT/".build/review"
GROUPS="Question View Arithmetic Small Finish".split()
SOURCES=["CyclicReview/"+name for name in GROUPS]
TARGETS={"CyclicReview.all_orders","CyclicReview.sums_iff","CyclicReview.value_matches"}

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dev",nargs="+")
    p.add_argument("--record",action="store_true")
    args=p.parse_args()
    if args.dev and args.record:
        p.error("No audit log from incomplete builds")
    plan=[m if m=="TripleCover" else "CyclicReview/"+m for m in args.dev] if args.dev else SOURCES
    if not args.dev:
        require((ROOT/".build/full/AllCritical/Answer.olean").is_file(),"Run tools/full.py first.")
    cmd,env=environment(not args.dev)
    env["LEAN_PATH"]=os.pathsep.join([str(OUT),str(ROOT/".build/full"),str(ROOT/".build/composite"),env["LEAN_PATH"]])
    build=OUT
    if not args.dev:
        scratch=tempfile.TemporaryDirectory(prefix="clean-",dir=OUT.parent)
        build=Path(scratch.name)
        env["LEAN_PATH"]=os.pathsep.join([str(build),*env["LEAN_PATH"].split(os.pathsep)[1:]])
    notes=[f"Lean 4.36.0 {PIN}.",f"Mathlib {REV}. All dependency pins matched."]
    if not args.dev:
        files={f.relative_to(SRC).with_suffix("").as_posix() for f in (SRC/"CyclicReview").rglob("*.lean")}
        require(files==set(SOURCES),"Module list mismatch")
        notes.append("Empty initial extension directory. The base power and composite proofs are built separately.")
    roots=[]
    for name in plan:
        src=SRC/(name+".lean")
        out=build/(name+".olean")
        out.parent.mkdir(parents=True,exist_ok=True)
        data=src.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|unsafe|native_decide|axiom|implemented_by)\b",data),f"Trust extension in {name}")
        notes.append(f"{name}.lean  sha256 {hashlib.sha256(src.read_bytes()).hexdigest()}")
        for root in re.findall(r"(?m)^#print axioms (\S+)$",data):
            roots.append(root if "." in root else "TripleCover."+root)
        print("Compiling",name,flush=True)
        use_env=env.copy()
        if name=='CyclicReview/Question':
            use_env['LEAN_PATH']=os.pathsep.join(env['LEAN_PATH'].split(os.pathsep)[4:])
            require(not re.search(r'(?m)^import (?!Mathlib\.)',data),'Question imports a non-Mathlib module')
        proc=subprocess.run([*cmd,"-o",str(out),name+".lean"],cwd=SRC,env=use_env,
                  text=True,encoding="utf-8",stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.stdout.strip():
            print(proc.stdout.strip(),flush=True)
            notes+=proc.stdout.strip().splitlines()
        if proc.returncode:
            raise SystemExit(proc.returncode)
    if args.dev: return
    require(TARGETS <= set(roots),"Missing main theorem")
    report=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)","\n".join(notes))
    require(len(set(roots))==len(roots) and sorted(roots)==sorted(n for n,_ in report),"Audit list mismatch")
    for name,axioms in report:
        require(set(axioms.replace(","," ").split())<={"propext","Classical.choice","Quot.sound"},"Unverified proof "+name)
    notes.append(f"PASS. Rebuilt {len(plan)} modules and audited {len(roots)} declarations.")
    log=ROOT/"verification"/"review.txt"
    result="\n".join(notes)+"\n"
    if args.record: log.write_text(result,encoding="utf-8")
    elif log.is_file(): require(log.read_text(encoding="utf-8")==result,"Log mismatch")
    for name in plan:
        dest=OUT/(name+".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(build/(name+".olean"),dest)
    scratch.cleanup()
    print(notes[-1],flush=True)

if __name__=="__main__":
    main()
