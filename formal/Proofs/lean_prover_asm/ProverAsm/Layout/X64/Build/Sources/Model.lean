module

public import ProverAsm.Model.Layout.Verifier.Tables
public import ProverAsm.Layout.X64.Build.Sources.Cuts

/-!
# The tables' numbers

The model of `verifier::layout::tables` has the numbers that the cuts use: each table's opcode, columns, padding, pushes
and pulls, and its columns whose names begin with `cnt` (`tab_ok`, `tab_cnt`).
-/

namespace ProverAsm.Layout.X64.Sources

open ProverAsm.Model.Layout.Verifier

@[expose] public section

/-- Table `t` of the verifier. -/
def tab (t : Nat) : TableRs := tablesRs.getD t default

/-- The name begins with `cnt`, as the code tests it: its length, then its first three bytes. -/
def isCnt (s : String) : Bool := decide (3 ≤ s.utf8ByteSize) && s.toUTF8.toList.take 3 == [0x63, 0x6e, 0x74]

/-- A table has the cuts' numbers. -/
def tabNums (t : Nat) : Bool :=
  (tab t).opcode == t && (tab t).columns.length == nCol t && (tab t).padding.length == nCol t &&
    (tab t).flushes.push.length == nPush t && (tab t).flushes.pull.length == nPush t &&
    (tab t).flushes.push.all (fun r => !r.isEmpty) && (tab t).flushes.pull.all fun r => !r.isEmpty

end

public section

theorem tab_len : tablesRs.length = 6 := by decide +kernel

theorem tab_nums : ∀ t < 6, tabNums t = true := by decide +kernel

theorem tab_cnt : ∀ t < 6, (tab t).columns.countP isCnt = nCnt t := by decide +kernel

theorem tab_names : ∀ t < 6, (tab t).columns.all (fun s => decide (0 < s.utf8ByteSize)) = true := by decide +kernel

end

end ProverAsm.Layout.X64.Sources
