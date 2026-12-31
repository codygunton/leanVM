module

public import ProverX64V3Clmul.Runtime.RealRun.Kinds
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# P.05: the windows of a table's fill, and `IN_TASK`

The first text of P.05 lets a window lie over the byte `IN_TASK` of the calling thread; the approved text asks that the windows, `filled` and `IN_TASK` are pairwise apart
(`ProverAsm.Contract.Layout.TableFill.Entry.wsPw`). This row checks that one field at the fill of the table `Arith`, not the whole `Entry`. The windows are read from the slice at RDX
with RCX entries, the thread's block is the FS base of the calling thread.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit

@[expose] public section

/-- The recorded slice of windows at `o`: the address and the count of words of each. -/
def windowsOf (s : Stop) (o : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  (List.range n).map fun i ↦ (BitVec.ofNat 64 (wordVal s (off o (16 * i)) 8), wordVal s (off o (16 * i + 8)) 8)

/-- What a fill writes besides its frame, `it` the byte `IN_TASK`: `Call.ws` for the recorded windows. -/
def fillWs (s : Stop) (it : BitVec 64) : List (BitVec 64 × Nat) :=
  (windowsOf s (s.reg .rdx) (s.reg .rcx).toNat).map (fun w ↦ (w.1, 8 * w.2)) ++ [(off (s.reg .rsi) 96, 8), (it, 1)]

/-- The regions that are not empty are pairwise apart. -/
def pairwiseApartB (rs : List (BitVec 64 × Nat)) : Bool := decide ((rs.filter (0 < ·.2)).Pairwise fun r r' ↦ apartB r.1 r.2 r'.1 r'.2 = true)

theorem pairwiseApart_of {rs : List (BitVec 64 × Nat)} (h : pairwiseApartB rs = true) :
    (rs.filter (0 < ·.2)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := (of_decide_eq_true h).imp apart_of

namespace Rows

def fillSym : String := "_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table4fill"

/-- `IN_TASK`, as the image names it. -/
def inTaskVar : String := "_RNvNCNKNvCsbEINLP2WzYj_8parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL"

/-- A check on the recorded windows and the address of `IN_TASK`. -/
def onWindows (f : Stop → BitVec 64 → Bool) (c : Ctx) (s : Stop) : Verdict × String :=
  match (c.rcd.image.dtpoff.lookup inTaskVar : Option Nat) with
  | none => (.notChecked "the image has no IN_TASK", "")
  | some o =>
    let it := BitVec.ofNat 64 (s.thread.fsBase + o)
    (verdictOf (f s it) s!"IN_TASK {it.toNat}, windows {(fillWs s it).map fun r ↦ (r.1.toNat, r.2)}", s!"tb = {s.thread.fsBase}")

def windowRow : Row :=
  let at_ := fun (name : String) (f : Stop → BitVec 64 → Bool) ↦
    ({ name := name, stops := [fillSym], check := fun c ↦ c.at fillSym (onWindows f c) } : Premise)
  { id := "P.05:window", thm := "Deployment.P05.Target.p05", stops := [{ id := fillSym, sym := some fillSym }]
    premises := [
      at_ "Entry.inTask" (fun s it ↦ wordAtB s it 1 0),
      at_ "the windows and filled are apart (the first text has no more)" (fun s it ↦ pairwiseApartB (fillWs s it).dropLast),
      at_ "Entry.wsPw: windows, filled and IN_TASK are apart" (fun s it ↦ pairwiseApartB (fillWs s it)),
      .notChecked "the other fields of Entry" "this row has one field"] }

end Rows

end

end ProverX64V3Clmul.Runtime.RealRun
