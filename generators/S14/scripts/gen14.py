"""S14: generate the T-list part at 14 (keys14_cover, excl14_route, ...) from MrowTList.lean (read only)."""
import re
L = "/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/"
msrc = open(L + "HK/S4/MrowTList.lean").read()
mm = re.search(r'def tlistRoutes14 : List \(ClusterType × List ℕ\) := \[(.*?)\]\n\n', msrc, re.S)
ents = [(int(t.group(1)), bool(t.group(2))) for t in re.finditer(r'\(hk(\d\d)(\.mirror)?, \[', mm.group(1))]
idx = {e: i for i, e in enumerate(ents)}
excl = sorted({k for k, _ in ents})
assert all((k, False) in idx and (k, True) in idx for k in excl)
allowed = [k for k in range(1, 37) if k not in excl]
assert allowed == [1, 3, 5, 6, 11, 12, 19, 22, 23, 25, 26, 27, 36], allowed
cases = []
for k in excl:
    cases.append("  · cases m\n"
                 "    · exact ⟨tlistRoutes14.get ⟨%d, by decide⟩, List.get_mem _ _, rfl⟩\n"
                 "    · exact ⟨tlistRoutes14.get ⟨%d, by decide⟩, List.get_mem _ _, rfl⟩" % (idx[(k, False)], idx[(k, True)]))
out = []
out.append("/-- The keys allowed at length 14 by the T-list. -/")
out.append("def allowed14 : List ℕ := [%s]" % ", ".join(map(str, allowed)))
out.append("")
out.append("/-- The keys that the T-list excludes at length 14 (`tlistRoutes14`). -/")
out.append("def excl14 : List ℕ := [%s]" % ", ".join(map(str, excl)))
out.append("")
out.append("theorem keys14_cover : ∀ k < 37, 1 ≤ k → k ∈ allowed14 ∨ k ∈ excl14 := by\n  decide +kernel")
out.append("")
out.append("/-- Every oriented type of an excluded key is a type of `tlistRoutes14`. -/")
out.append("theorem excl14_route (k : ℕ) (hk : k ∈ excl14) (m : Bool) :\n    ∃ p ∈ tlistRoutes14, Tree.tdxKeyT k m = p.1 := by")
out.append("  simp only [excl14, List.mem_cons, List.not_mem_nil, or_false] at hk")
out.append("  rcases hk with %s" % " | ".join(["rfl"] * len(excl)))
out.extend(cases)
open("/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/S14/wd/gen14_tlist.lean.txt", "w").write("\n".join(out) + "\n")
print(len(ents), "entries; excluded", len(excl), "allowed", allowed)
