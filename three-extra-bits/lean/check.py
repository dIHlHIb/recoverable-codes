"""Offline, serial rebuild with independent input checks and three negative tests."""
import gzip
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")
env = dict(os.environ, LEAN_PATH=".", LEAN_NUM_THREADS="1")
cases = dict(enumerate((28, 29, 32, 34, 36, 38, 40, 43), 5))
allowed = {"propext", "Classical.choice", "Quot.sound"}
direct = {f"Three.cert{k}" for k in cases} | {f"Three.walk{k}_ok" for k in cases}
native = direct | {f"Three.upper{k}" for k in cases} | {"Three.attainable", "Three.maxima"}
ban = (r"\b(sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|opaque|"
       r"notation|infix[lr]?|postfix|prefix|syntax|macro|macro_rules|elab|"
       r"elab_rules|run_tac|run_cmd|ofReduceBool|ofReduceNat)\b")


def ready():
    pause = os.environ.get("CHECK_PAUSE_FILE")
    if pause and Path(pause).exists():
        raise SystemExit("Checks paused")
    if shutil.disk_usage(root).free < 4.3 * (1 << 30):
        raise SystemExit("Insufficient free space")


def certificates(work):
    ready()
    writer = work / "certify"
    subprocess.run(["cc", "-std=c99", "-O2", "-Wall", "-Wextra", "-pedantic",
                    str(root.parent / "certify.c"), "-o", str(writer)],
                   check=True, cwd=work, env=env)
    for k in cases:
        ready()
        name = f"case{k}.cert"
        with gzip.open(root.parent / "certificates" / (name + ".gz"), "rb") as archive:
            stored = archive.read(4_000_001)
        if len(stored) > 4_000_000:
            raise SystemExit("Oversize certificate " + name)
        actual = subprocess.check_output([str(writer), str(k)], cwd=work, env=env)
        if actual != stored:
            raise SystemExit("Regeneration mismatch in " + name)
        (work / name).write_bytes(stored)


def mutations(work):
    # Require the precise negative decision. Missing imports, bad syntax,
    # resource errors and crashes do not count as a successful test.
    for name, k in (("duplicateCut", 5), ("missingChild", 6), ("strongerBound", 7)):
        ready()
        data = bytearray((work / f"case{k}.cert").read_bytes())
        bound = cases[k]
        if name == "duplicateCut":
            p = data.index(48)  # first leaf
            if data[p+2] == data[p+1]:
                raise SystemExit("Unexpected first leaf")
            data[p+2] = data[p+1]
        elif name == "missingChild":
            length = k+5
            if data[-length] != 48:
                raise SystemExit("Missing final leaf")
            del data[-length:]
        else:
            bound -= 1
        (work / "bad.cert").write_bytes(data)
        prop = f"Cuts.accept {k+3} {bound} {k} badData = true"
        (work / "Mutation.lean").write_text(
            'import Replay\ndef badData : String := include_str "bad.cert"\n'
            f"theorem {name} : {prop} := by native_decide\n")
        result = subprocess.run([lean, "-j1", "./Mutation.lean"], cwd=work, env=env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        msg = " ".join(result.stdout.split())
        expected = f"tactic 'native_decide' evaluated that the proposition {prop} is false"
        if result.returncode != 1 or msg.count("error:") != 1 or expected not in msg:
            raise SystemExit(f"Unexpected result for {name}\n{result.stdout}")
        print("Rejected", name, flush=True)


def check(work):
    env["TMPDIR"] = str(work)
    ready()
    version = subprocess.check_output([lean, "--version"], env=env, text=True)
    if "version 4.19.0," not in version:
        raise SystemExit("Use Lean 4.19.0")
    print(version.strip(), flush=True)
    certificates(work)
    files = {p.stem: p.read_text() for p in sorted(root.glob("*.lean"))}
    done, seen, reports, calls = set(), set(), [], set()

    def build(mod):
        if mod in done:
            return
        src = files[mod]
        code = re.sub(r"/-.*?-/", " ", src, flags=re.S)
        code = re.sub(r"--[^\n]*", " ", code)
        hit = re.search(ban, code)
        if hit:
            raise SystemExit(f"Unexpected source in {mod}: {hit.group()}")
        for line in code.splitlines():
            if "native_decide" in line:
                m = re.fullmatch(r"theorem (\w+) : .* := by native_decide", line)
                if not m or "Three." + m[1] not in direct:
                    raise SystemExit(f"Unexpected native evaluation in {mod}")
                calls.add("Three." + m[1])
        for dep in re.findall(r"^import\s+([\w.]+)", src, re.M):
            if dep in files:
                build(dep)
        ready()
        print("Checking", mod, flush=True)
        file = mod + ".lean"
        (work / file).write_text(src)
        result = subprocess.run([lean, "-j1", "-o", mod + ".olean", "./" + file],
                                cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        if result.returncode or "sorry" in result.stdout:
            raise SystemExit("Check failed in " + mod)
        lines = [s for s in result.stdout.splitlines()
                 if "depends on axioms:" in s or "does not depend on any axioms" in s]
        if len(lines) != len(re.findall(r"^#print axioms ", src, re.M)):
            raise SystemExit("Missing axiom report in " + mod)
        for line in lines:
            name = line.split("'")[1]
            deps = set(re.findall(r"[\w.]+", line.partition("depends on axioms:")[2]))
            if "Lean.ofReduceBool" in deps:
                seen.add(name)
                deps.remove("Lean.ofReduceBool")
            if deps - allowed:
                raise SystemExit("Unexpected axiom in " + line)
        reports.extend(lines)
        done.add(mod)

    for mod in files:
        build(mod)
    if not reports or seen != native or calls != direct:
        raise SystemExit("Unexpected native proof dependencies")
    log = "\n".join(reports) + "\n"
    if log != (root / "AXIOMS.txt").read_text():
        raise SystemExit("Axiom report differs from AXIOMS.txt")
    mutations(work)
    print("Lean checks and all three negative tests passed.")


if __name__ == "__main__":
    ready()
    with tempfile.TemporaryDirectory(dir=root.parent) as directory:
        check(Path(directory))
