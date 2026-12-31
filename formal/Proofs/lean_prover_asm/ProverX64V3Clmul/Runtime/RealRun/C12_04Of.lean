module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12_04
public import ProverX64V3Clmul.Runtime.ZeroedSiteEntry

/-!
# `Frame` and `WhirEntry` from the checks of C12.04

Apart from `Rows/C12_04.lean`, so that the real-run program does not import the proofs of the zeroed requests.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime.ZeroedSite

public section

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

omit [Kraken.Labels] in
/-- **`Frame`** from `frameB`. -/
theorem frame_of {n : Nat} (h : frameB s n = true) : Frame s.data n := by
  simp only [frameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [Frame, Stop.rsp_data]
  exact ⟨h1, h2, mappedAt_of h3⟩

/-- **`WhirEntry`** from its checks, the runtime's invariant given. -/
theorem whirEntry_of {rt : Runtime} {S : Nat} (hdf : dfB s = true) (hal : decide ((s.reg .rsp).toNat % 16 = 8) = true)
    (hrt : rtPreB R s (7824 + S) = true) (hinv : rt.Inv (s.σ R) s.data.dmem) (ht : tablesAtB s (7824 + S) standardTables = true)
    (hr : regionsRoAtB R s (7824 + S) [] (tableRegions standardTables) = true) : WhirEntry rt S (s.σ R) s.data where
  df := df_of hdf
  align := by simpa [Stop.rsp_data] using hal
  rt := rtPre_of hrt hinv
  tables := tablesAt_of ht
  regions := regionsRoAt_of hr

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
