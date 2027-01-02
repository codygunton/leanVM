module

public import ProverAsm.Whir.Rec.Commit.SlotsNew
public import ProverAsm.Whir.Rec.Commit.Walks6
public import ProverAsm.Whir.Open.Calls.Memalign
import all ProverAsm.Whir.Rec.Commit.Walks5
import all ProverAsm.Whir.Rec.Commit.Walks6
import ProverAsm.Commit.X64.Keep.PlanArith
public meta import ProverAsm.Whir.Rec.Kit.Stage
import ProverAsm.Heavy

/-!
# A level's next commitment: the slots' block is there

- `SlotRegs`: what the code keeps from the block to the sum of the slots: the sizes in registers, the block and its capacity in the frame, the closures' words.
- `slots_block` (2842 to 2896): `posix_memalign` gives the block of `T` slots, or refuses it and the run ends at `handle_error`.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The slots' sizes and the closures' words**: `T` slots of 128 bytes at `buf`, the polynomial's `size` scalars; the map closure at `400(%rsp)` names the two vectors, the word at `1504(%rsp)` the map closure. -/
structure SlotRegs [Kraken.Labels] (m0 : MachineData) (T size : Nat) (buf : BitVec 64) (m : MachineData) : Prop where
  r12 : reg m .r12 = BitVec.ofNat 64 size
  r14 : reg m .r14 = BitVec.ofNat 64 (128 * T)
  r15 : reg m .r15 = BitVec.ofNat 64 T
  w16 : FrWord m0 16 buf.toNat m
  w96 : FrWord m0 96 T m
  w400 : FrWord m0 400 (fr m0 496).toNat m
  w408 : FrWord m0 408 (fr m0 2104).toNat m
  w1504 : FrWord m0 1504 (fr m0 400).toNat m

/-- The ghosts at the return of `posix_memalign`, and of the block's zeroing: RAX, the thread counts, the slots' number, bytes and address; what the loops count. -/
def gB (m0 : MachineData) (rax : BitVec 64) (perf eff T : Nat) (buf q : BitVec 64) (a c d e : BitVec 64) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 18 => rax
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | 25 => BitVec.ofNat 64 T
  | 26 => BitVec.ofNat 64 (128 * T)
  | 27 => buf
  | 30 => q
  | 32 => a
  | 33 => c
  | 34 => d
  | 35 => e
  | _ => 0

/-- The ranges that the code from 2842 to 2896 writes. -/
def frsB : List (Nat × Nat) := frOf limO0 ++ [(3136, 3144)] ++ frOf [(0, 24, 32), (0, 104, 112)]

end

public section

theorem site_slots : (2879, some "posix_memalign@GOTPCREL") ∈ callsIn recCode 0 recCode.length := by heavy_decide

/-- The code's test of EAX. -/
theorem eax_zero (x : BitVec 64) : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [show (BitVec.ofNat 64 0).setWidth 32 = 0#32 from rfl, BitVec.and_self, BitVec.setWidth_setWidth_of_le _ (by decide)]
  rfl

/-- The code's test of a register. -/
theorem reg_zero (x : BitVec 64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rfl

/-- A word of the frame that holds a small number. -/
theorem word_nat' [Kraken.Labels] {m0 m : MachineData} {o n : Nat} (h : FrWord m0 o (BitVec.ofNat 64 n).toNat m) (hn : n < 2 ^ 64) : FrWord m0 o n m := by rwa [nat64 hn] at h

section
variable [Kraken.Labels] {m0 m m' : MachineData} {T size : Nat} {buf : BitVec 64} {L : List (Nat × Nat)}

/-- **They stay** where the code keeps three registers and these words. -/
theorem SlotRegs.keep (h : SlotRegs m0 T size buf m) (hf : FrSame m0 recFrame frN L m.dmem m'.dmem) (hL : ([16, 96, 400, 408, 1504].all fun o ↦ clear L o) = true) (r12 : reg m' .r12 = reg m .r12)
    (r14 : reg m' .r14 = reg m .r14) (r15 : reg m' .r15 = reg m .r15) : SlotRegs m0 T size buf m' := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hL
  exact ⟨r12.trans h.r12, r14.trans h.r14, r15.trans h.r15, hf.frWord h.w16 hL.1 (by decide), hf.frWord h.w96 hL.2.1 (by decide), hf.frWord h.w400 hL.2.2.1 (by decide), hf.frWord h.w408 hL.2.2.2.1 (by decide),
    hf.frWord h.w1504 hL.2.2.2.2 (by decide)⟩

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k size : Nat} {st s0 : MachineState}

/-- **From 2842 to 2896: the block of the slots**, or a refused `posix_memalign` and its exit. -/
theorem slots_block (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hmem : PosixMemalignSpec rt Sr)
    (hSr : Sr + (recFrame + 8) ≤ S) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (w512 : FrWord m0 512 size st.data)
    (hpc : st.pc = Host.addrOf (k + 2842)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' buf, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ'' lines' ((buf, 128 * T) :: own) frsB st'.data → (buf, 128 * T) ∉ own → buf.toNat % 128 = 0 →
      SlotRegs m0 T size buf st'.data → (∃ perf eff, T = perf + eff ∧ reg st'.data .r13 = BitVec.ofNat 64 perf ∧ reg st'.data .rbp = BitVec.ofNat 64 eff) → st'.pc = Host.addrOf (k + 2896) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hS : recFrame + 8 ≤ S := by omega
  have hT : T < 2 ^ 56 := hE.few.2.2
  have hrf : recFrame = 7816 := rfl
  refine slots_call hE hI htb hp hS hk w512 hpc hr fun st1 hM hpc1 hret hr1 rdi rsi rdx rbx r12 r14 r15 hT1 w400 w408 w1504 ↦ ?_
  obtain ⟨perf, eff, rfl, r13, rbp⟩ := hT1
  have h1T : 0 < perf + eff := by
    obtain ⟨⟨_, _, -, -, -, h, h1⟩, -⟩ := topo_readOk H hAr hk
    omega
  have hdx : (reg st1.data .rdx).toNat = 128 * (perf + eff) := by rw [rdx, nat64 (by omega)]
  refine ProverAsm.Whir.Open.memalign_step H hAr hmem hSr (by decide) (by decide) hM.kept hpc1 (o := 3136) (by decide) rdi rsi ⟨by decide, 7, by decide, rfl⟩ hdx (by omega) hr1 fun st2 σ2 hpc2 hsp2 hst her hr2 hx ↦ ?_
  obtain ⟨hsv, hf2, hs2, hq2⟩ := hst
  have hpc2' := hpc2.trans hret
  have sv : ∀ {r : Reg64} {v : BitVec 64}, calleeSaved r = true → reg st1.data r = v → reg st2.data r = v := fun h e ↦ (hsv _ h).trans e
  rcases hx with ⟨h0, hR, hk2⟩ | ⟨h0, buf, hw, hal, hnew, hk2⟩
  · -- The block was refused.
    have hax : ∀ b, (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = b → b = true := fun b h ↦ by
      rw [eax_zero, decide_eq_false h0] at h
      exact h.symm
    have hwm : FrWord m0 3136 (BitVec.ofNat 64 (wordOf st2.data.dmem (fr m0 3136) 8)).toNat st2.data := word_self fun i hi ↦ by
      have hsl := slot_cases H hAr (F := recFrame) (by omega) (o := 3136 + i) (by omega)
      have := hk2.stk_map H (hsl.2.2 (by omega))
      rwa [slot, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    refine walk0 (g := gB m0 (reg st2.data .rax) perf eff (perf + eff) (BitVec.ofNat 64 (wordOf st2.data.dmem (fr m0 3136) 8)) 0 0 0 0 0) (s0 := st2) H hAr hS hp hk2 wO1 rfl rfl rfl rfl rfl rfl hpc2' ?_ ?_ ⟨trivial, trivial, trivial, trivial⟩ (.refl _)
      ⟨fun st3 hl3 hr3 ↦ ?_, fun _ hl _ ↦ absurd (hax _ hl.2.1.2.1) ?_, fun _ hl _ ↦ absurd (hax _ hl.2.1.2.1) ?_, trivial⟩
    · intro p hp'
      simp only [atO1, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inr (sv rfl r15))
    · intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨rfl, rfl, by decide, hwm⟩
    · obtain ⟨hM3, -, rg3, -⟩ := leaf0 H hAr hS hk2 rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 24, 32), (0, 104, 112)]) (by decide) (by decide)
      refine walk0 (g := gB m0 0 perf eff (perf + eff) 0 0 0 0 0 0) H hAr hS hp hM3.kept wOR rfl rfl rfl rfl rfl rfl hl3.2.2 ?_ (fun w hw ↦ absurd hw List.not_mem_nil) ⟨rfl, trivial⟩ hr3 ⟨fun st4 hl4 hr4 ↦ ?_, trivial⟩
      · intro p hp'
        simp only [atOR, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr ((rg3 .rbx rfl).trans (sv rfl rbx)))
        · exact .inr (.inr ((rg3 .r14 rfl).trans (sv rfl r14)))
      · refine .done _ (stop _ (rec_lib (fails := fun v ↦ v.setWidth 32 ≠ 0) site_slots rfl hr1 hpc1 hret her hpc2 hsp2 h0 hr4 (.inl ⟨hl4.2.2.1, ?_, hR⟩)))
        exact fun h ↦ absurd ((hl4.1.regs .rdi _ rfl).symm.trans h) (show BitVec.ofNat 64 128 ≠ 0 by decide)
    all_goals decide
  · -- The block is there.
    have hne := (hk2.la.2.2 _ (hk2.own.live _ List.mem_cons_self)).2.2.1
    have hax : ∀ b, (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = b → b = false := fun b h ↦ by
      rw [eax_zero, decide_eq_true h0] at h
      exact h.symm
    have hbx : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 buf buf) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
      rw [reg_zero, decide_eq_false hne] at h
      exact h.symm
    have hM2 : Mid rt S σ (perf + eff) pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ2 lines' ((buf, 128 * (perf + eff)) :: own) (frOf limO0 ++ [(3136, 3144)]) st2.data :=
      ⟨⟨hk2, hM.frame.trans hf2, hM.same.trans hs2, fun _ hb ↦ List.mem_cons_of_mem _ hb⟩, fun q hq ↦ (hq2 q hq).trans (hM.state q hq)⟩
    refine walk0 (g := gB m0 (reg st2.data .rax) perf eff (perf + eff) buf 0 0 0 0 0) H hAr hS hp hk2 wO1 rfl rfl rfl rfl rfl rfl hpc2' ?_ ?_ ⟨trivial, trivial, trivial, trivial⟩ hr2
      ⟨fun _ hl _ ↦ absurd (hax _ hl.2.1.1) ?_, fun _ hl _ ↦ absurd (hbx _ hl.2.1.1) ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
    · intro p hp'
      simp only [atO1, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr rfl)
      · exact .inr (.inr (sv rfl r15))
    · intro w hw'
      obtain rfl := List.mem_singleton.mp hw'
      exact ⟨rfl, rfl, by decide, hw⟩
    · decide
    · decide
    obtain ⟨hM3, fw3, rg3, -⟩ := leaf0 H hAr hS hk2 rfl rfl hl3 (f' := recFrame) (o := 8) rfl (by omega) (lim := [(0, 24, 32), (0, 104, 112)]) (by decide) (by decide)
    have hM4 := hM2.trans hM3
    have f23 := hf2.trans hM3.frame
    exact cont st3 σ2 buf hM4 hnew hal
      ⟨(rg3 .r12 rfl).trans (sv rfl r12), (rg3 .r14 rfl).trans (sv rfl r14), rg3 .r15 rfl, fw3 (o := 16) (v := .var 27) (by decide +kernel), word_nat' (fw3 (o := 96) (v := .var 25) (by decide +kernel)) (by omega),
        f23.frWord w400 (by decide) (by decide), f23.frWord w408 (by decide) (by decide), f23.frWord w1504 (by decide) (by decide)⟩
      ⟨perf, eff, rfl, (rg3 .r13 rfl).trans (sv rfl r13), (rg3 .rbp rfl).trans (sv rfl rbp)⟩ hl3.2.2 hr3

end

#guard_axioms slots_block

end

end ProverAsm.Whir.Rec.Commit
