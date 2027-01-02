module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import Elf.X64.Sym.Div
import ProverAsm.Heavy

/-!
# A stretch: a division

`Path.div`: a stretch goes over a `div` by a register, which the walks stop at. RAX and RDX are the quotient and the remainder, and all else is as before.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- The state at a division: nothing but the frame is known. -/
def divCut : Cut2 where
  i := 0
  rs := [(17, frameSize)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

/-- The registers that a division leaves alone. -/
def divKeeps : List Reg64 := [.rcx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

end

public section

theorem divCut_regs : ∀ r ∈ divKeeps, (afterDiv 20 21 divCut.S).reg r = some (.reg r) := by decide +kernel

theorem divCut_sp : (afterDiv 20 21 divCut.S).reg .rsp = some (.ptr 0 (8 : Nat)) ∧ writesWithin (afterDiv 20 21 divCut.S) [] = true ∧ (afterDiv 20 21 divCut.S).reg .rax = some (.var 20) ∧
    (afterDiv 20 21 divCut.S).reg .rdx = some (.var 21) := by decide +kernel

variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t

/-- **A division of the stretch** at the directive `i`, by the register `r`. -/
theorem Path.div (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st.data) {code : List Directive} (hpl : Placed code k) {i : Nat} {w : Width} {r : Reg64}
    (hw : w = .W32 ∨ w = .W64) (hi : code[i]? = some (divDir w r)) (hpc : st.pc = Host.addrOf (k + i)) (hdx : low w (reg st.data .rdx) = 0) (hb : low w (reg st.data r) ≠ 0) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes st'.data → FrSame m0 [] st.data.dmem st'.data.dmem → OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem →
      (∀ r ∈ divKeeps, reg st'.data r = reg st.data r) → reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) → reg st'.data .rdx = umodW w (reg st.data .rax) (reg st.data r) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let g := ghosts m0 [0, 0, udivW w (reg st.data .rax) (reg st.data r), umodW w (reg st.data .rax) (reg st.data r)]
  have hrs : divCut.regions g = frameReg m0 :: [] := rfl
  have hwf := tmpl_wf (k := k) (st := st) H P.kept hrs (fun _ h ↦ by cases h) .nil
  have hm : Match (divCut.envAt k g st.data) divCut.S st.data := Cut2.match_of (fun p hp' ↦ by
    rw [List.mem_singleton.mp hp']
    exact (P.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
  obtain ⟨d1, d2, d3, d4⟩ := divCut_sp
  have hst := step_div hw (r := r) (i := 20) (j := 21) (placed_infix hpl hi) hm hdx hb rfl rfl
  have e0 : (⟨st.data, Host.addrOf (k + i)⟩ : MachineState) = st := by rw [← hpc]
  rw [e0] at hst
  refine (eventually_reaches hst).bind fun st' ⟨⟨pc', hm'⟩, hr⟩ ↦ ?_
  have hl : (⟨[], afterDiv 20 21 divCut.S, .at (i + 1)⟩ : Leaf).Holds (divCut.envAt k g st.data) k st' := ⟨hm', trivial, pc'⟩
  obtain ⟨k1, f1, q1⟩ := tmpl_leaf H P.kept hrs (fun _ h ↦ by cases h) .nil hl d1 (f' := depth m0) (by omega) d2 (fun _ h ↦ by cases h)
  have s1 : ∀ q, ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ q1 q hq fun _ h ↦ by cases h
  have kr : ∀ r ∈ divKeeps, reg st'.data r = reg st.data r := fun r hr ↦ tmpl_reg hl (divCut_regs r hr)
  have o1 : OwnSame (l1 ++ pv.block 1 ++ l2) st.data.dmem st'.data.dmem := fun b hb q hq ↦ s1 q (P.kept.own_stk H hb hq)
  exact cont st' pc' ⟨k1, (kr _ (by simp [divKeeps])).trans P.rbp, (kr _ (by simp [divKeeps])).trans P.r13, P.frame.into f1 (by unfold within; rfl), P.sub, P.own.trans (o1.sub fun _ h ↦ P.mem h), quiet_transcript H hps P.kept P.tr s1⟩ f1 o1 kr
    (tmpl_reg hl d3) (tmpl_reg hl d4) (hs.trans hr)

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.Path.div
