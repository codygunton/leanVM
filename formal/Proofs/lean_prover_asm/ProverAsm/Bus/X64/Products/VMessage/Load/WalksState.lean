module

public import ProverAsm.Bus.X64.Products.VMessage.Load.Cuts
public import ProverAsm.Bus.X64.Products.VMessage.Search.Walks
public meta import ProverAsm.Bus.X64.Products.VMessage.Load.Cuts
public meta import ProverAsm.Bus.X64.Products.VMessage.Search.Walks

/-!
# `vertical::message`'s task: the group's walks: what its walks start from

The definitions and facts of `Walks` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The group's cuts. -/
def gcuts : List Nat := [gi.i, gp.i, pc.i, bt.i, bk.i, k0.i]

/-- The byte of slot `s`'s lane `i` in a group: vector `s / 6`, half `s % 6 / 3`, limb `s % 3`, the
row `8 (4 h + i) + s / 6` of the group's 64. -/
def slotOff (s i : Nat) : Nat := 24 * (8 * (4 * (s % 6 / 3) + i) + s / 6) + 8 * (s % 3)

/-- The slots' lanes loaded from region `r` at `o`. -/
def σSlots (r o : Nat) : List (Nat × Sym) :=
  (List.range 48).flatMap fun s => (List.range 4).map fun i => (100 + 4 * s + i, .load r (o + slotOff s i) 8)

/-- The edge from `sn` to the padded copy. -/
def σNp : List (Nat × Sym) := [(46, .bin .shl .W64 (.var 29) (.lit 6))]

/-- The edge from `sn` to the group in place: its rows' base. -/
def σNi : List (Nat × Sym) := [(45, .bin .sub .W64 (.var 30) (.lit 1360))]

/-- The shift, `loBits - 3` modulo 64. -/
def shS : Sym := .bin .and .W32 (.bin .add .W32 (.lit 61) (.load 8 72 4)) (.lit 63)

/-- The edge from the block's test to the block current. -/
def σT : List (Nat × Sym) := [(32, shS)]

/-- `flush`'s results: the `Message`'s accumulators and totals, its words from 1792 (ghosts 300 to 359). -/
def resF : List (Nat × Nat × Nat) := (List.range 60).map fun k => (6, 1792 + 8 * k, 300 + k)

/-- The edge from the block's test to `flush`'s return: the shift, the new block. -/
def σFl : List (Nat × Sym) := [(32, shS), (46, .bin .shr .W64 (.var 29) shS)]

/-- The edge from `flush`'s return to the block current: the new block stored. -/
def σR : List (Nat × Sym) := [(24, .var 46)]

/-- The `eq` factors' index, the group's low bits. -/
def loS : Sym := .bin .bzhi .W64 (.var 29) (.var 32)

/-- The edge from the block current to the block's entry: the `eq` factors' buffer, `192` times the
index, their address. -/
def σK : List (Nat × Sym) :=
  [(33, .load 8 56 8), (34, .bin .shl .W64 (.bin .add .W64 loS (.bin .mul .W64 loS (.lit 2))) (.lit 6)),
    (35, .bin .add .W64 (.load 8 56 8)
      (.bin .shl .W64 (.bin .add .W64 loS (.bin .mul .W64 loS (.lit 2))) (.lit 6)))]

end

public section

theorem gi_kinds : kindsOk gi ksS 8 = true := by decide
theorem bt_kinds : kindsOk bt ksS 8 = true := by decide
theorem bk_kinds : kindsOk bk ksS 8 = true := by decide

theorem fr_kinds : kindsOk fr ksS 9 = true := by decide

end

end ProverAsm.Bus.X64.Products.VMessage
