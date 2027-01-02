module

public import ProverAsm.Bus.X64.Balance.Runs.BuiltEnd
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The sides' blocks in `leaf::prove_balance` (directives 776 to 1195)

- `side_next`: from a side's end (1190) to the next side's head (915), or after the last side to 1195. `sides_all`: the three sides.
- `at_blocks`: the record of directive 1195. `built_step`: from the drawn challenges (`AtDrawn`) to the sides' blocks (`AtBlocks`), or a refused allocation.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Bus.X64.Balance.Decompose (push pull sideBlks sideLay sideBeta)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Protocol.Compile (Sponge)
open ProverAsm.Model.Bus.Stages

public section

section
variable [Host] {k Sr : Nat} {c : Call} {F : Fix} {s : BusState} {sp : Sponge} {lines : Nat → BitVec 64 × Nat} {cols : BitVec 64} {buf : BitVec 64 × Nat} {T : Nat → BitVec 64 × Nat} {l : Nat} {s0 st : MachineState} {m : MachineData} {R : MachineState → Prop} {σ' : RtState}

/-- **From the end of side `l`** (1190) to the head of the next side, or to 1195. -/
theorem side_next (C : BltLib k Sr c s0) (hl : l < 3) (h : SideEnd c F s sp lines cols buf T l st.data) (hpc : st.pc = Host.addrOf (k + 1190)) (hs : Reaches s0 st)
    (next : ∀ st2, l + 1 < 3 → SideAt c F s sp lines cols buf T (l + 1) st2.data → st2.pc = Host.addrOf (k + 915) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2)
    (done : ∀ st2, Blt c F s sp lines cols (lensN c.a s 3) (front c.a s 3 0) buf T [] st2.data → st2.pc = Host.addrOf (k + 1195) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hB⟩ := h.blt.glob.base
  have hb : Body c σ1 lines (bltOwn c F cols buf T (front c.a s l (sideBlks c.a l).length).length []) 0 st.data := hB.body
  have W : Walk k c _ _ _ _ (sdE l) _ _ := walkL (i := 1190) (ret := 0) (regs := [(.r11, .lit (64 * l)), (.r14, .lit l)]) (words := []) (vs := []) hE C.placed (by omega) hb hpc ⟨h.r11.trans lit_eval.symm, h.r14.trans lit_eval.symm, trivial⟩ trivial
  refine W.go (sdE_walk l hl) hs fun lf st2 hlf hll hs2 ↦ ?_
  simp only [sdELf, atStill, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, l2⟩, e11⟩, e14⟩ := hlf
  obtain ⟨b2, t2, r2⟩ := W.still hll l2 (by decide)
  have hh := h.blt.walked C b2 t2 (by decide)
  rw [← front_next] at hh
  have hpc2 := at_pc hll (beq_iff_eq.mp l1)
  by_cases h2 : l = 2
  · subst h2
    exact done st2 hh hpc2 hs2
  · rw [ite_eq_right h2] at hpc2
    exact next st2 (by omega) ⟨hh, (r2 _ (by simp)).trans h.r9, (r2 _ (by simp)).trans h.r10, (regIs_eval hll e11).trans lit_eval, (regIs_eval hll e14).trans lit_eval⟩ hpc2 hs2

/-- **The sides from `l` on**, or a refused allocation. -/
theorem sides_all (C : BltLib k Sr c s0) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (done : ∀ buf T st2, Blt c F s sp lines cols (lensN c.a s 3) (front c.a s 3 0) buf T [] st2.data → st2.pc = Host.addrOf (k + 1195) → Reaches s0 st2 → Eventually (step1 Host.exe) R st2) :
    ∀ n l buf T st, n = 3 - l → l < 3 → SideAt c F s sp lines cols buf T l st.data → st.pc = Host.addrOf (k + 915) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | 0, _, _, _, _, e, hl, _, _, _ => absurd hl (by omega)
  | n + 1, l, _, _, _, e, hl, h, hpc, hs => side_all C hl h hpc hs hR fun buf T _ h2 p2 s2 ↦
    side_next C hl h2 p2 s2 (fun st3 hl3 h3 p3 s3 ↦ sides_all C hR done n (l + 1) buf T st3 (by omega) hl3 h3 p3 s3) (done buf T)

/-- **The record of directive 1195.** -/
theorem at_blocks (h : Blt c F s sp lines cols (lensN c.a s 3) (front c.a s 3 0) buf T [] m) : ∃ σ', AtBlocks c F ⟨cols, buf, T⟩ s sp σ' lines m := by
  obtain ⟨⟨⟨σ1, hB⟩, h1, h2, h3, h4, -, -⟩, h5, h6, -, h7⟩ := h
  rw [front_all] at hB h5 h6
  rw [List.append_nil] at hB
  exact ⟨σ1, hB, ⟨h1, h2, h5, fun l hl ↦ by have := h7 l hl; rwa [lensN, ite_eq_left hl] at this, fun l hl ↦ by have := (h3 l hl).2.1; rwa [show 1888 + 8 + 64 * l = 1896 + 64 * l by omega] at this, h4⟩, h6⟩

/-- **From the drawn challenges to the sides' blocks** (directives 776 to 1195), or a refused allocation. -/
theorem built_step (C : BltLib k Sr c s0) (hA : AtDrawn c F s sp σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 776)) (hs : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st2 ↦ BalanceRefused k s0 st2 ∨ ((∃ F' B σ'', AtBlocks c F' B s sp σ'' lines st2.data) ∧ st2.pc = Host.addrOf (k + 1195) ∧ Reaches s0 st2)) st := by
  have hS := C.stack
  refine arr_step C.jobs C.malloc C.entry C.placed (by omega) hA hpc hs (fun _ h ↦ .inl h) fun F' σ2 st2 p2 h2 s2 ↦ ?_
  refine cols_step C h2 p2 s2 (fun _ h ↦ .inl h) fun cols T st3 p3 h3 r9 r10 r11 r14 s3 ↦ ?_
  have h3' : SideAt c F' s sp lines cols (8#64, 0) T 0 st3.data := ⟨⟨h3.glob, h3.blocks, h3.num, h3.ptr, h3.lens⟩, r9, r10, r11, r14⟩
  refine sides_all C (fun _ h ↦ .inl h) (fun buf T st4 h4 p4 s4 ↦ .done _ (.inr ⟨?_, p4, s4⟩)) 3 0 _ T st3 rfl (by decide) h3' p3 s3
  obtain ⟨σ4, h4⟩ := at_blocks h4
  exact ⟨F', _, σ4, h4⟩

end

#guard_axioms built_step

end

end ProverAsm.Bus.X64.Balance.CutState
