module

public import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: a row's lanes are copied one by one (x86-64)

`copy_ones`: the loop at directive 3938, until the number of words that are left is a multiple of four.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mB : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st st' : MachineState} {rp b : BitVec 64} {rc : Nat} {G : Nat → Nat}
  {z n w e j c : Nat} {v : Fin 5 → BitVec 64} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (C : CopyCx ps m0 mB own R rp b rc G z n w e)
include H hAr hS hp C

local notation "At'" => CopyAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mB b G z n e v
local notation "Go" => Eventually (step1 Host.exe)

/-- **One word a turn**, until the number of words is a multiple of four more: `J` were copied before. -/
theorem copy_ones {J : Nat} (hJ : J < n) (hJ' : J = 0 ∨ J + n % 4 = n) (cont : CopyEnd (fun j m ↦ At' j m) k n (fv m0 mB 128) s0 (Go Z)) :
    ∀ (c j : Nat), j + c = J + n % 4 → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3938) → At' j st.data → reg st.data .rcx = rp + BitVec.ofNat 64 (8 * z) → reg st.data .rsi = BitVec.ofNat 64 j →
      reg st.data .rdx = BitVec.ofNat 64 (8 * j) → reg st.data .rdi = BitVec.ofNat 64 J → reg st.data .r8 = BitVec.ofNat 64 c → Reaches s0 st → Go Z st := by
  obtain ⟨z1, z2, z3⟩ := C.sizes
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro j hj _ st hpc h hcx hsi hdx hdi h8 hr
  have hjn : j + 1 ≤ n := by omega
  obtain ⟨hE, hO⟩ := copy_extra H C h (c := 1) hjn (by decide)
  let es := copyEs rp b z j 1
  let rs : List (BitVec 64) := [b, rp + BitVec.ofNat 64 (8 * z), v 0, v 1, v 2, v 3, v 4, BitVec.ofNat 64 e, 0, BitVec.ofNat 64 j, BitVec.ofNat 64 (8 * j), BitVec.ofNat 64 J, BitVec.ofNat 64 (c + 1)]
  have hA : Mid8At m0 es u38' (mg m0 mB es rs []) := rfl
  let E := u38'.envAt k (mg m0 mB es rs []) st.data
  have b1 : E.base 1 = rp + BitVec.ofNat 64 (8 * (z + j)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = b + BitVec.ofNat 64 (8 * j) := base8' (i := 1) hA rfl
  have q : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 30) (.lit 1)) (.lit 0)).eval E = decide (c = 0) :=
    nv_eq (nv_sub (a := .var 30) (b := .lit 1) (E := E) (x := c + 1) (y := 1) rfl rfl (by omega)) (b := .lit 0) (y := 0) rfl (by omega) (by decide)
  have g1368 : (NativeRustcX64.Sym.var (1000 + 368)).eval E = BitVec.ofNat 64 n := gfv.trans (by rw [C.f368])
  have q4 : (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 29) (.var (1000 + 368))) (.lit 18446744073709551612))) (.not (.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.var (1000 + 368))) (.lit 18446744073709551612)))).eval E = decide (n - J < 4) :=
    left4_eval (E := E) (x := .var 29) rfl g1368 hJ z2
  have dx : (NativeRustcX64.Sym.bin .add .W64 (.lit 8) (.var 28)).eval E = BitVec.ofNat 64 (8 * (j + 1)) := (nv_add (a := .lit 8) (b := .var 28) (E := E) (x := 8) (y := 8 * j) rfl rfl).trans (by congr 1; omega)
  have v0 : ∀ i < 1, hasWord u38' y38'.S0 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have v1 : ∀ i < 1, hasWord u38' y38'.S1 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have v2 : ∀ i < 1, hasWord u38' y38'.S2 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  refine mid_walk8 H hAr h.mid hS hp y38' hA hE hO hpc (us := [368, 2608, 16, 528, 128]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.rax, hcx, h.r10, h.r11, h.r13, h.rbp, h.rbx, h.r12, hsi, hdx, hdi, h8, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · refine (pv_add (a := .var 19) (E := E) (i := 8 * z) rfl (nv_mul (a := .var 27) (x := j) (E := E) rfl 8) (n := 8 * (z + j)) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · show _ = E.base 2 + BitVec.ofInt 64 0
    rw [b2]
    exact (BitVec.add_zero _).symm
  · have hc := isT (nv_not q) hl.2.1.1
    refine ih (j + 1) (by omega) (by omega) st' hl.2.2 (copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl v0 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 19) rfl)
      ((leaf_reg hl rfl).trans (nv_add (a := .var 27) (b := .lit 1) (E := E) (x := j) (y := 1) rfl rfl)) ((leaf_reg hl rfl).trans dx) (leaf_reg hl (v := .var 29) rfl)
      ((leaf_reg hl rfl).trans (nv_sub (a := .var 30) (b := .lit 1) (E := E) (x := c + 1) (y := 1) rfl rfl (by omega))) hr'
  · have h4 := isT q4 hl.2.1.1
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl v1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e1 : j + 1 = n := by omega
    rw [e1] at h1 dx
    exact cont st' hl.2.2 h1 ((leaf_reg hl rfl).trans dx) ((leaf_reg hl (v := .var (1000 + 128)) rfl).trans gfv) hr'
  · have h4 := isF q4 hl.2.1.1
    have hc := not_not.mp (isF (nv_not q) hl.2.1.2.1)
    have h1 := copy_next H hAr hS hp C h hjn (by decide) hA hl rfl rfl v2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine copy_tail H hAr hS hp C cont ((n - (j + 1)) / 4) (j + 1) (by omega) (by omega) st' hl.2.2 h1 ((leaf_reg hl rfl).trans (C.tail_ptr (x := .var 25) (E := E) rfl gfv gfv)) ((leaf_reg hl rfl).trans (C.tail_idx (E := E) (nv_add (a := .var 27) (b := .lit 1) (E := E) (x := j) (y := 1) rfl rfl) gfv hjn))
      ((leaf_reg hl rfl).trans dx) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
