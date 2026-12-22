module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Entry
public import ProverAsm.Bus.X64.LayoutTables.Cols.N4.Cuts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.N4.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Entry
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure02

/-!
# `cols::<4>`' contract

The walks of the entry and of the 4 searches' cuts, their checks, and `cols4_spec`: `[&str; 4]::try_map` with
`cols`' closure meets `ColsSpec 4` with 72 bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N4

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutColsClosure02

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts 0 (colsEntry I.F I.n).S
sym_walk wH0 := run code (jumpTable code) cuts (I.hI 0) (I.H 0).S
sym_walk wB0 := run code (jumpTable code) cuts (I.bI 0) (I.B 0).S
sym_walk wT0 := run code (jumpTable code) cuts (I.tI 0) (I.T 0).S
sym_walk wZ0 := run code (jumpTable code) cuts (I.zI 0) (I.Z 0).S
sym_walk wH1 := run code (jumpTable code) cuts (I.hI 1) (I.H 1).S
sym_walk wB1 := run code (jumpTable code) cuts (I.bI 1) (I.B 1).S
sym_walk wT1 := run code (jumpTable code) cuts (I.tI 1) (I.T 1).S
sym_walk wZ1 := run code (jumpTable code) cuts (I.zI 1) (I.Z 1).S
sym_walk wH2 := run code (jumpTable code) cuts (I.hI 2) (I.H 2).S
sym_walk wB2 := run code (jumpTable code) cuts (I.bI 2) (I.B 2).S
sym_walk wT2 := run code (jumpTable code) cuts (I.tI 2) (I.T 2).S
sym_walk wZ2 := run code (jumpTable code) cuts (I.zI 2) (I.Z 2).S
sym_walk wH3 := run code (jumpTable code) cuts (I.hI 3) (I.H 3).S
sym_walk wB3 := run code (jumpTable code) cuts (I.bI 3) (I.B 3).S
sym_walk wT3 := run code (jumpTable code) cuts (I.tI 3) (I.T 3).S
sym_walk wZ3 := run code (jumpTable code) cuts (I.zI 3) (I.Z 3).S

/-- The searches' walks and checks. -/
theorem walks : Walks I code (jumpTable code) cuts := by
  intro s hs
  match s, hs with
  | 0, _ => exact ⟨⟨_, wH0, by decide +kernel⟩, ⟨_, wB0, by decide +kernel⟩, ⟨_, wT0, by decide +kernel⟩,
      ⟨_, wZ0, by decide +kernel⟩⟩
  | 1, _ => exact ⟨⟨_, wH1, by decide +kernel⟩, ⟨_, wB1, by decide +kernel⟩, ⟨_, wT1, by decide +kernel⟩,
      ⟨_, wZ1, by decide +kernel⟩⟩
  | 2, _ => exact ⟨⟨_, wH2, by decide +kernel⟩, ⟨_, wB2, by decide +kernel⟩, ⟨_, wT2, by decide +kernel⟩,
      ⟨_, wZ2, by decide +kernel⟩⟩
  | 3, _ => exact ⟨⟨_, wH3, by decide +kernel⟩, ⟨_, wB3, by decide +kernel⟩, ⟨_, wT3, by decide +kernel⟩,
      ⟨_, wZ3, by decide +kernel⟩⟩

section
variable [Host] {k S : Nat}

/-- **`[&str; 4]::try_map` with `cols`' closure meets `ColsSpec 4`**, with 72 bytes of stack. -/
theorem cols4_spec (hp : Placed code k) (hS : 72 ≤ S) : ColsSpec 4 S :=
  cols_spec_of I hp rfl (by decide) (by decide) (hp.label (j := 0) (by decide +kernel)) walks ⟨_, wE, by decide +kernel⟩ hS

end

end

#guard_axioms cols4_spec

end ProverAsm.Bus.X64.LayoutTables.Cols.N4
