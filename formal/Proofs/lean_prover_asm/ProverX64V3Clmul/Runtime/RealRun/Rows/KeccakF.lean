module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF

/-!
# C2.01: the Keccak permutation

`keccakF_correct`: `keccak_f`, placed anywhere, meets `KeccakFSpec`. The premise is the placed code; the entry facts are `KeccakFPre`, inside the conclusion. The row
checks its five parts one by one (`keccakFPre_of` puts them together).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Statement.Keccak

@[expose] public section

def keccakFRow : Row :=
  let e := keccakFSym
  { id := "C2.01", thm := "Deployment.C2.Target.keccakF_correct_holds", stops := [{ id := e, sym := some e }]
    premises := [
      placedPremise "Placed" ProverX64V3Clmul.Keccak.Keccak256KeccakF.code,
      codeAt e e,
      atStop e "pre.KeccakFPre.df" dfB fun _ ↦ "df is set",
      atStop e "pre.KeccakFPre.StackOk" (stackB · keccakFStack) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost e "pre.KeccakFPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s keccakFStack keccakFTables)
        fun h _ ↦ letI : Host := h; s!"the table is at {(Kraken.label! rcLabel).toBitVec.toNat}",
      atStop e "pre.KeccakFPre.BufAt" (fun s ↦ bufAtB s keccakFStack (s.reg .rdi) 200) fun s ↦ s!"rdi {s.reg .rdi} rsp {s.reg .rsp}",
      atHost e "pre.KeccakFPre.ApartTables" (fun h s ↦ letI : Host := h; apartTablesB (s.reg .rdi) 200 keccakFTables)
        fun _ s ↦ s!"rdi {s.reg .rdi}"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
