module

public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# The program's sites are data memory (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.Handler`: `wordAt_val_eq`, `SitesAt.foot_mapped`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

public section

/-- Two words read at the same address are the same. -/
theorem wordAt_val_eq {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v)
    (h' : WordAt d a n v') : v = v' :=
  h.2.symm.trans h'.2

/-- **The program's sites' bytes are data memory.** -/
theorem SitesAt.foot_mapped {d : DataMem} {p : BitVec 64} (hs : SitesAt d p) {q : BitVec 64}
    (hq : sitesFoot d p q) : (d.get? q).isSome := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmh, -, hmf, -, hml, -, hn⟩ := hs
  rcases hq with ⟨j, hj, rfl⟩ | ⟨fp', fl', lp', ll', hfp', hfl', hlp', hll', hq⟩
  · exact hmh j hj
  obtain rfl := wordAt_val_eq hfp' hfp
  obtain rfl := wordAt_val_eq hfl' hfl
  obtain rfl := wordAt_val_eq hlp' hlp
  obtain rfl := wordAt_val_eq hll' hll
  rcases hq with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨sp, sl, hsp, hsl, j, hj, rfl⟩⟩
  · exact hmf j hj
  · exact hml j hj
  · obtain ⟨sp, sl, hsp, -, -, -, -⟩ := hn i hi
    exact hsp.1 j hj
  · obtain ⟨sp, sl, -, hsl, -, -, -⟩ := hn i hi
    exact hsl.1 j hj
  · obtain ⟨sp', sl', hsp', hsl', -, hm, -⟩ := hn i hi
    obtain rfl := wordAt_val_eq hsp hsp'
    obtain rfl := wordAt_val_eq hsl hsl'
    exact hm j hj

end

end ProverX64V3Clmul.Execute.SegWalk
