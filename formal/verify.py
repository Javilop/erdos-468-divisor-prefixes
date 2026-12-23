#!/usr/bin/env python3
"""Check the arithmetic module, its public signatures and altered conclusions."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, LEAN_NUM_THREADS="1")
HEADER = "import Exceptional\nopen Exceptional\n"
TESTS = [
    ("divisor_cover", """example {S N : List Nat} {C D : Nat}
    (pair : S.Pairwise Nat.Coprime) (lower : ∀ s ∈ S, D ≤ s) (hD : 0 < D)
    (size : ∀ n ∈ N, 0 < n ∧ n < D ^ (C + 1))
    (cover : ∀ s ∈ S, ∃ n ∈ N, s ∣ n) : S.length ≤ C * N.length :=
    divisor_cover pair lower hD size cover""",
     "S.length ≤ C", "S.length < C"),
    ("exceptional_count", """example {S : List Nat} {M h K T C D : Nat}
    (h₀ : 0 < h) (h₁ : h < M) (hD : 0 < D) (size : M * T ≤ D ^ (C + 1))
    (pair : S.Pairwise Nat.Coprime) (bounds : ∀ s ∈ S, D ≤ s ∧ s ≤ K)
    (small : ∀ s ∈ S, ∃ a : Int, a.natAbs * K < M * T ∧
        (a * (s : Int)) % (M : Int) = (h : Int)) :
    S.length ≤ 2 * C * T :=
    exceptional_count h₀ h₁ hD size pair bounds small""",
     "2 * C * T", "C * T"),
    ("exclude_new_factor", """example {B B' v J q : Nat} (eq : B' * v = B * J)
    (unit : Nat.Coprime q B) (even : q ∣ B' → q ^ 2 ∣ B') (good : ¬ q ^ 2 ∣ J) :
    ¬ q ∣ B' :=
    exclude_new_factor eq unit even good""",
     "¬ q ∣ B'", "q ∣ B'"),
    ("exclude_new_power", """example {B' v E J q f k R : Nat} (hq : 0 < q)
    (eq : B' * v = E * J) (fac : E = q ^ f * R) (unit : Nat.Coprime q R)
    (gain : q ∣ B' → q ^ (f + k) ∣ B') (good : ¬ q ^ k ∣ J) : ¬ q ∣ B' :=
    exclude_new_power hq eq fac unit gain good""",
     "¬ q ∣ B'", "q ∣ B'"),
    ("exponent_floor", """example {q d a : Nat} (hd : 1 < d) (hq : q % d = 1) (ha : 0 < a)
    (F : List Nat) (support : ∀ s ∈ F, s % d = 0 ∨ s % d = 1)
    (fact : ((List.range (a + 1)).map fun i => q ^ i).sum = F.prod) :
    d ≤ a + 1 :=
    exponent_floor hd hq ha F support fact""",
     "d ≤ a + 1", "d < a + 1"),
]

# The two signs are both needed even for a nonunit frequency. Here C = T = 1.
WITNESSES = """
example : [5,7].length ≤ 2 * 1 * 1 := by
  apply exceptional_count (M := 24) (h := 10) (D := 5) (K := 7)
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl <;> decide
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨-2, by decide, by decide⟩

example : Nat.gcd 10 24 = 2 ∧ [5,7].length = 2 * 1 * 1 := by decide
-- Dropping the square hypothesis lets q = 3 enter B' = 3.
example : 3 * 2 = 2 * 3 ∧ Nat.Coprime 3 2 ∧ ¬ 3 ^ 2 ∣ 3 ∧ 3 ∣ 3 := by decide

-- Equality in the exponent floor for q = 7 and d = 3.
example : 3 ≤ 2 + 1 := by
  apply exponent_floor (q := 7) (by decide) (by decide) (by decide) [3,19]
  · intro s hs
    simp at hs
    rcases hs with rfl | rfl <;> decide
  · decide
"""


def check(folder):
    ENV["LEAN_PATH"] = str(folder)
    for name in ("lean-toolchain", "Exceptional.lean"):
        shutil.copyfile(ROOT / name, folder / name)

    def invoke(args):
        return subprocess.run(args, cwd=folder, env=ENV, text=True, timeout=360,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    lean = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    names = ["Exceptional." + name for name, *_ in TESTS]
    reports = "".join("#print axioms " + n + "\n" for n in names)
    claims = "\n\n".join(test[1] for test in TESTS)
    audit = HEADER + claims + "\n" + WITNESSES + "\n" + reports
    (folder / "Audit.lean").write_text(audit, encoding="utf-8")
    for module in ("Exceptional", "Audit"):
        result = invoke(lean + ["-o", module + ".olean", module + ".lean"])
        print(result.stdout, end="")
        if result.returncode:
            raise SystemExit("Failed to compile " + module)
        print("PASS " + module)
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    rows += [(n, "") for n in re.findall(
        r"'([^']+)' does not depend on any axioms", result.stdout)]
    if sorted(n for n, _ in rows) != sorted(names):
        raise SystemExit("Unexpected or missing axiom reports")
    for name, used in rows:
        if used and not {x.strip() for x in used.split(",")} <= {"propext", "Quot.sound"}:
            raise SystemExit("Unexpected axioms in " + name)
    altered = HEADER
    bounds = []
    for name, claim, old, new in TESTS:
        if claim.count(old) != 1:
            raise SystemExit("Invalid control in " + name)
        first = 1 + altered.count("\n")
        changed = claim.replace(old, new)
        bounds.append((first, first + changed.count("\n")))
        altered += changed + "\n\n"
    (folder / "Altered.lean").write_text(altered, encoding="utf-8")
    result = invoke(lean + ["Altered.lean"])
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (?:Application )?[Tt]ype mismatch\b",
                        result.stdout, re.M)
    if (not result.returncode or len(errors) != len(bounds)
            or result.stdout.count(": error:") != len(bounds)
            or any(not any(lo <= int(n) <= hi for n in errors) for lo, hi in bounds)):
        print(result.stdout)
        raise SystemExit("Expected one type mismatch per altered conclusion")
    print(f"PASS {len(TESTS)} altered conclusions rejected")
    replay = invoke(["leanchecker", "-v", "--fresh", "Audit"])
    print(replay.stdout, end="")
    if replay.returncode or "replaying Audit with --fresh" not in replay.stdout:
        raise SystemExit("Fresh replay failed")
    print("PASS fresh replay including all imports")


if __name__ == "__main__":
    version = subprocess.check_output(["lean", "--version"], env=ENV, text=True, cwd=ROOT)
    print(version.strip())
    if "version 4.36.0," not in version:
        raise SystemExit("Need Lean 4.36.0")
    with tempfile.TemporaryDirectory(prefix=".check-", dir=ROOT) as folder:
        check(Path(folder))
