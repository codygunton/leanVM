module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Entry
public import ProverAsm.Bus.X64.LayoutTables.Cols.N3.Cuts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.N3.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Cols.Entry
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutColsClosure0

/-!
# `cols::<3>`' contract

The walks of the entry and of the three searches' cuts, their checks, and `cols3_spec`: `[&str; 3]::try_map` with
`cols`' closure meets `ColsSpec 3` with 56 bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols.N3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutColsClosure0

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts 0 (colsEntry I.F I.n).S
sym_walk wH0 := run code (jumpTable code) cuts (I.hI 0) (I.H 0).S
sym_walk wB0 := run code (jumpTable code) cuts (I.bI 0) (I.B 0).S
sym_walk wT0 := run code (jumpTable code) cuts (I.tI 0) (I.T 0).S
sym_walk wH1 := run code (jumpTable code) cuts (I.hI 1) (I.H 1).S
sym_walk wB1 := run code (jumpTable code) cuts (I.bI 1) (I.B 1).S
sym_walk wT1 := run code (jumpTable code) cuts (I.tI 1) (I.T 1).S
sym_walk wH2 := run code (jumpTable code) cuts (I.hI 2) (I.H 2).S
sym_walk wB2 := run code (jumpTable code) cuts (I.bI 2) (I.B 2).S
sym_walk wT2 := run code (jumpTable code) cuts (I.tI 2) (I.T 2).S

/-- The searches' walks and checks. -/
theorem walks : Walks I code (jumpTable code) cuts := by
  intro s hs
  match s, hs with
  | 0, _ => exact ⟨⟨_, wH0, by decide +kernel⟩, ⟨_, wB0, by decide +kernel⟩, ⟨_, wT0, by decide +kernel⟩, ⟨_, wT0, by decide +kernel⟩⟩
  | 1, _ => exact ⟨⟨_, wH1, by decide +kernel⟩, ⟨_, wB1, by decide +kernel⟩, ⟨_, wT1, by decide +kernel⟩, ⟨_, wT1, by decide +kernel⟩⟩
  | 2, _ => exact ⟨⟨_, wH2, by decide +kernel⟩, ⟨_, wB2, by decide +kernel⟩, ⟨_, wT2, by decide +kernel⟩, ⟨_, wT2, by decide +kernel⟩⟩

section
variable [Host] {k S : Nat}

/-- **`[&str; 3]::try_map` with `cols`' closure meets `ColsSpec 3`**, with 56 bytes of stack. -/
theorem cols3_spec (hp : Placed code k) (hS : 56 ≤ S) : ColsSpec 3 S :=
  cols_spec_of I hp rfl (by decide) (by decide) (hp.label (j := 0) (by decide +kernel)) walks ⟨_, wE, by decide +kernel⟩ hS

end

end

#guard_axioms cols3_spec

end ProverAsm.Bus.X64.LayoutTables.Cols.N3
