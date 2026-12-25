module

public import ProverX64V3Clmul.BitFold.TabVal
public meta import ProverX64V3Clmul.BitFold.TabVal
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast

/-!
# `BitFold::new`, x86v3clmul: the subset-sum loop

- `zeroed_step`: after `memset`, the loop's first entry, `v = 1`: the weights of chunk `j` become
  region 5, table `j`'s place in the block region 6;
- `tab_step`: an entry `v` of the loop, to the next one, or, after entry 255, `memcpy` of the stack
  table into the block, at `copied` with tables `0` to `j`.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Mle
open ProverAsm.Statement.Commit (off)
open LeanVM.Parameters
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

@[expose] public section

sym_walk wZeroed := run code (jumpTable code) cuts zeroed.i zeroed.S

sym_walk wTab := run code (jumpTable code) cuts tab.i tab.S

/-- Table `j`'s place in the block: `T + 6216 j`. -/
def tabAt : Sym := .bin .add .W64 (.var 21) (.bin .mul .W64 (.var 23) (.lit 6216))

/-- The loop's entry: `v = 1`, table `j`'s place. -/
def σT0 : List (Nat × Sym) := [(25, tabAt), (40, .lit 1)]

/-- The loop's step: `v + 1`. -/
def σTT : List (Nat × Sym) := [(40, .bin .add .W64 (.var 40) (.lit 1))]

/-- `memcpy`'s range: table `j` in the block. -/
def climC : List (Nat × Nat × Nat) := [(6, 0, 6216)]

/-- A leaf writes `slotSym` on the first 256 entries of the stack table. -/
def slotsOk (S : SState) : Bool :=
  (List.range 256).all fun k ↦ (List.range 3).all fun q ↦ (List.range 8).all fun i ↦
    findWrite 0 (184 + 24 * k + 8 * q + i) S.mem == some (slotSym k q, i)

/-- A leaf writes nothing on the last three entries of the stack table. -/
def noneOk (S : SState) : Bool := (List.range 72).all fun o ↦ findWrite 0 (6328 + o) S.mem == none

/-- `slotsOk` on the entries `32 c` to `32 c + 31`: a kernel check per chunk bounds its memory. -/
def slotsOkC (S : SState) (c : Nat) : Bool :=
  (List.range' (32 * c) 32).all fun k ↦ (List.range 3).all fun q ↦ (List.range 8).all fun i ↦
    findWrite 0 (184 + 24 * k + 8 * q + i) S.mem == some (slotSym k q, i)

end

theorem slotsOk_of_chunks {S : SState} (h : ∀ c < 8, slotsOkC S c = true) : slotsOk S = true :=
  List.all_eq_true.mpr fun k hk ↦ by
    have hk' := List.mem_range.mp hk
    exact List.all_eq_true.mp (h (k / 32) (by omega)) k (List.mem_range'_1.mpr ⟨by omega, by omega⟩)

public theorem slots_of_ok {S : SState} (h : slotsOk S = true) : ∀ k < 256, ∀ q < 3, ∀ i < 8,
    findWrite 0 (184 + 24 * k + 8 * q + i) S.mem = some (slotSym k q, i) := by
  intro k hk q hq i hi
  simp only [slotsOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h k hk q hq i hi

public theorem none_of_ok {S : SState} (h : noneOk S = true) : ∀ o < 72,
    findWrite 0 (6328 + o) S.mem = none := by
  intro o ho
  simp only [noneOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h o ho

public theorem ok_zeroed :
    edgeOkF 18 σT0 zeroed tab 5 wZeroed.S0 [] = true ∧
    (zeroed.dirty ++ []).all (covered σT0 [] zeroed tab) = true ∧ wZeroed.S0.mem = [] := by
  decide +kernel

/-! The loop's leaf checks, each its own kernel check: the edges, then the stack table's 256
entries by chunks of 32 (`slotsOkC`), on each of the two leaves. -/

theorem ok_tab_next : edgeOkF 18 σTT tab tab 7 wTab.S0 lim0 = true ∧
    (tab.dirty ++ lim0).all (covered σTT [] tab tab) = true ∧ writesWithin wTab.S0 lim0 = true ∧
    noneOk wTab.S0 = true := by
  decide +kernel

theorem ok_tab_copy : callOk2 [] [] [] tab copied 5 wTab.S1 lim0 climC [] = true ∧
    ([(0, 0, 6560)] ++ lim0).all (covered [] [] tab copied) = true ∧
    writesWithin wTab.S1 lim0 = true ∧ noneOk wTab.S1 = true ∧
    wTab.S1.reg .rsp = some (.ptr 0 0) ∧ wTab.S1.reg .rdi = some tabAt ∧
    wTab.S1.reg .rsi = some (.ptr 0 184) ∧ wTab.S1.reg .rdx = some (.lit 6216) := by
  decide +kernel

theorem ok_tab_s0_0 : slotsOkC wTab.S0 0 = true := by decide +kernel
theorem ok_tab_s0_1 : slotsOkC wTab.S0 1 = true := by decide +kernel
theorem ok_tab_s0_2 : slotsOkC wTab.S0 2 = true := by decide +kernel
theorem ok_tab_s0_3 : slotsOkC wTab.S0 3 = true := by decide +kernel
theorem ok_tab_s0_4 : slotsOkC wTab.S0 4 = true := by decide +kernel
theorem ok_tab_s0_5 : slotsOkC wTab.S0 5 = true := by decide +kernel
theorem ok_tab_s0_6 : slotsOkC wTab.S0 6 = true := by decide +kernel
theorem ok_tab_s0_7 : slotsOkC wTab.S0 7 = true := by decide +kernel

theorem ok_tab_s1_0 : slotsOkC wTab.S1 0 = true := by decide +kernel
theorem ok_tab_s1_1 : slotsOkC wTab.S1 1 = true := by decide +kernel
theorem ok_tab_s1_2 : slotsOkC wTab.S1 2 = true := by decide +kernel
theorem ok_tab_s1_3 : slotsOkC wTab.S1 3 = true := by decide +kernel
theorem ok_tab_s1_4 : slotsOkC wTab.S1 4 = true := by decide +kernel
theorem ok_tab_s1_5 : slotsOkC wTab.S1 5 = true := by decide +kernel
theorem ok_tab_s1_6 : slotsOkC wTab.S1 6 = true := by decide +kernel
theorem ok_tab_s1_7 : slotsOkC wTab.S1 7 = true := by decide +kernel

public theorem ok_tab :
    edgeOkF 18 σTT tab tab 7 wTab.S0 lim0 = true ∧
    (tab.dirty ++ lim0).all (covered σTT [] tab tab) = true ∧ writesWithin wTab.S0 lim0 = true ∧
    slotsOk wTab.S0 = true ∧ noneOk wTab.S0 = true ∧ slotsOk wTab.S1 = true ∧ noneOk wTab.S1 = true ∧
    callOk2 [] [] [] tab copied 5 wTab.S1 lim0 climC [] = true ∧
    ([(0, 0, 6560)] ++ lim0).all (covered [] [] tab copied) = true ∧
    writesWithin wTab.S1 lim0 = true ∧
    wTab.S1.reg .rsp = some (.ptr 0 0) ∧ wTab.S1.reg .rdi = some tabAt ∧
    wTab.S1.reg .rsi = some (.ptr 0 184) ∧ wTab.S1.reg .rdx = some (.lit 6216) := by
  have s0 : slotsOk wTab.S0 = true := slotsOk_of_chunks fun
    | 0, _ => ok_tab_s0_0 | 1, _ => ok_tab_s0_1 | 2, _ => ok_tab_s0_2 | 3, _ => ok_tab_s0_3
    | 4, _ => ok_tab_s0_4 | 5, _ => ok_tab_s0_5 | 6, _ => ok_tab_s0_6 | 7, _ => ok_tab_s0_7
    | _ + 8, h => absurd h (by omega)
  have s1 : slotsOk wTab.S1 = true := slotsOk_of_chunks fun
    | 0, _ => ok_tab_s1_0 | 1, _ => ok_tab_s1_1 | 2, _ => ok_tab_s1_2 | 3, _ => ok_tab_s1_3
    | 4, _ => ok_tab_s1_4 | 5, _ => ok_tab_s1_5 | 6, _ => ok_tab_s1_6 | 7, _ => ok_tab_s1_7
    | _ + 8, h => absurd h (by omega)
  obtain ⟨e0, c0, w0, n0⟩ := ok_tab_next
  obtain ⟨k1, c1, w1, n1, r1⟩ := ok_tab_copy
  exact ⟨e0, c0, w0, s0, n0, s1, n1, k1, c1, w1, r1⟩

end ProverX64V3Clmul.BitFold
