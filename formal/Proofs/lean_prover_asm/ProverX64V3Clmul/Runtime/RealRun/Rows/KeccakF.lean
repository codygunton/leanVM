module

public import ProverX64V3Clmul.Runtime.RealRun.Kinds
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
  let at_ := fun (name : String) (f : Stop → Verdict × String) ↦ ({ name, stops := [e], check := fun c ↦ c.at e f } : Premise)
  { id := "C2.01", thm := "Deployment.C2.Target.keccakF_correct_holds", stops := [{ id := e, sym := some e }]
    premises := [
      { name := "Placed code k", check := fun c ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (placedB ProverX64V3Clmul.Keccak.Keccak256KeccakF.code) "the code is not placed", s!"k = {placeOf ProverX64V3Clmul.Keccak.Keccak256KeccakF.code}") },
      at_ "KeccakFPre: df = false" fun s ↦ (verdictOf (dfB s) "df is set", ""),
      at_ "KeccakFPre: StackOk" fun s ↦ (verdictOf (stackB s keccakFStack) s!"rsp {s.reg .rsp}", ""),
      { name := "KeccakFPre: TablesAt (round constants)", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (tablesAtB s keccakFStack keccakFTables) s!"the table is at {(Kraken.label! rcLabel).toBitVec.toNat}", "") },
      at_ "KeccakFPre: BufAt rdi 200" fun s ↦ (verdictOf (bufAtB s keccakFStack (s.reg .rdi) 200) s!"rdi {s.reg .rdi} rsp {s.reg .rsp}", ""),
      { name := "KeccakFPre: ApartTables rdi 200", stops := [e], check := fun c ↦ c.at e fun s ↦ c.onHost fun h ↦ letI : Host := h
          (verdictOf (apartTablesB (s.reg .rdi) 200 keccakFTables) s!"rdi {s.reg .rdi}", "") }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
