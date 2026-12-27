module

public import ProverX64V3Clmul.Ntt.Deep.IpResize
public import ProverX64V3Clmul.Ntt.Deep.IpLayers
public import ProverX64V3Clmul.Ntt.Deep.IpSeg3
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: its frame

The closure pushes six registers and takes 264 bytes. Its frame here is 328 bytes: a callee's return address at 0, the
body's RSP at 8, the closure's own return address at 320. The lemmas are those of `DeepPass::in_place`'s closure
(`Deep.fr`), for this size.

- `fr`, `Frame`: a slot, and the frame's words. `gbase`: the RSP at the entries of the allocator's functions. `lowB`:
the RSP at `run_layers`' entry.
- `fr_stk`, `fr_above`, `gbase_stk`, `gbase_above`, `fr_low`: these bytes on the claim's stack, and off a callee's.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep

set_option Elab.async false

@[expose] public section

/-- The address at offset `o` of the closure's frame. -/
def fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 320 + BitVec.ofNat 64 o

/-- The frame holds the words `ws`, and the closure's return address. -/
structure Frame (ws : List (Nat × BitVec 64)) (m0 : MachineData) (d : DataMem) : Prop where
  words : ∀ w ∈ ws, WordAt d (fr m0 w.1) 8 w.2.toNat
  ret : ∀ j < 8, d.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- The RSP at the entries of the allocator's functions. -/
def gbase (m0 : MachineData) : BitVec 64 := fr m0 0 - 128#64

/-- The RSP at `run_layers`' entry: 48 bytes below the closure's frame. -/
def lowB (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 368

end

public section

section
variable {m0 m : MachineData} {N S : Nat} {ws ws' : List (Nat × BitVec 64)} {d d' : DataMem}

theorem fr_add (m0 : MachineData) (o i : Nat) : fr m0 o + BitVec.ofNat 64 i = fr m0 (o + i) := by
  unfold fr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem fr_zero (m0 : MachineData) : fr m0 0 = rspOf m0 - BitVec.ofNat 64 320 := BitVec.add_zero _

/-- The return address is at offset 320. -/
theorem fr_top (m0 : MachineData) : fr m0 320 = rspOf m0 := by
  unfold fr
  exact BitVec.sub_add_cancel _ _

/-- A frame offset from an address `j` bytes below the entry's RSP. -/
theorem fr_dn (m0 : MachineData) {j : Nat} (hj : 320 ≤ j) (hj' : j < 2 ^ 64) (o : Nat) :
    rspOf m0 - BitVec.ofNat 64 j + BitVec.ofNat 64 (j - 320 + o) = fr m0 o := by
  obtain ⟨i, rfl⟩ : ∃ i, j = 320 + i := ⟨j - 320, by omega⟩
  unfold fr
  rw [show 320 + i - 320 + o = i + o by omega, BitVec.ofNat_add, BitVec.ofNat_add]
  bv_omega

theorem fr_toNat (h0 : StackOk m0 N) (hN : 320 ≤ N) {o : Nat} (ho : o < 328) :
    (fr m0 o).toNat = (rspOf m0).toNat - 320 + o := by
  have e := dn_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  unfold fr
  rw [toNat_add_ofNat _ _ (by omega), e]

theorem fr_stk (h0 : StackOk m0 N) (hN : 320 ≤ N) {o : Nat} (ho : o < 328) : scratchRet m0 N (fr m0 o) :=
  dn_stk h0 hN ho

/-- The frame is above the stack of a callee entered at `j` below the entry's RSP. -/
theorem fr_above (h0 : StackOk m0 N) {S j o : Nat} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (h160 : 320 ≤ j)
    (hj : S + j ≤ N) (ho : o < 328) : ¬ scratch m S (fr m0 o) := by
  have h2 := h0.1
  have h3 := (rspOf m0).isLt
  rw [← fr_dn m0 h160 (by omega) o]
  exact dn_above h0 hr hj (by omega)

theorem fr_nw (h0 : StackOk m0 N) (hN : 320 ≤ N) : NoWrap (fr m0 0) 328 := by
  have e := fr_toNat h0 hN (o := 0) (by decide)
  have h1 := h0.1
  have h2 := h0.2.1
  unfold NoWrap
  omega

theorem fr_in (h0 : StackOk m0 N) (hN : 320 ≤ N) {q : BitVec 64} (hq : InRange (fr m0 0) 328 q) :
    scratchRet m0 N q := by
  rw [← BarFix.at_off (fr m0 0) q, fr_add, Nat.zero_add]
  exact fr_stk h0 hN hq

/-- The frame with fewer words. -/
theorem Frame.sub (h : Frame ws m0 d) (hs : ∀ w ∈ ws', w ∈ ws) : Frame ws' m0 d :=
  ⟨fun w hw => h.words w (hs w hw), h.ret⟩

/-- **The frame survives** a change of memory that keeps its bytes. -/
theorem Frame.keep (h : Frame ws m0 d) (hw : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + 8 ≤ 320)
    (hs : ∀ o, 8 ≤ o → o < 328 → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Frame ws m0 d' := by
  refine ⟨fun w hin => (h.words w hin).of_agree fun i hi => ?_, fun j hj => ?_⟩
  · have := hw w hin
    rw [fr_add]
    exact hs _ (by omega) (by omega)
  · have e := hs (320 + j) (by omega) (by omega)
    rw [← fr_add, fr_top] at e
    exact e.trans (h.ret j hj)

/-- A word more. -/
theorem Frame.cons {w : Nat × BitVec 64} (h : Frame ws m0 d) (hw : WordAt d (fr m0 w.1) 8 w.2.toNat) :
    Frame (w :: ws) m0 d :=
  ⟨fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hw
    · exact h.words v hv, h.ret⟩

/-- A word of the frame, as a walk loads it. -/
theorem Frame.load [Kraken.Labels] {env : Env} (h : Frame ws m0 env.mem0) (hb : env.base 0 = fr m0 0) {o : Nat}
    {v : BitVec 64} (hw : (o, v) ∈ ws) : env.load 0 o 8 = v := by
  have e : env.load 0 o 8 = BitVec.ofNat 64 v.toNat := ProverX64V3Clmul.Trace.eval_load (by
    have e := h.words _ hw
    rwa [← Nat.zero_add o, ← fr_add, ← hb] at e)
  rw [e]
  exact ProverX64V3Clmul.Trace.ofNat_toNat' _

theorem gbase_sub (m0 : MachineData) : gbase m0 = rspOf m0 - BitVec.ofNat 64 448 := by
  unfold gbase
  rw [fr_zero]
  bv_omega

/-- The closure's frame starts 128 bytes above. -/
theorem gbase_fr (m0 : MachineData) (o : Nat) : gbase m0 + BitVec.ofNat 64 (128 + o) = fr m0 o := by
  rw [gbase_sub]
  exact fr_dn m0 (j := 448) (by decide) (by decide) o

theorem gbase_stk (h0 : StackOk m0 N) (hN : 448 ≤ N) {o : Nat} (ho : o < 456) :
    scratchRet m0 N (gbase m0 + BitVec.ofNat 64 o) := by
  rw [gbase_sub]
  exact dn_stk h0 hN ho

theorem gbase_above (h0 : StackOk m0 N) (hS : S + 448 ≤ N) (hr : rspOf m = gbase m0) {o : Nat} (ho : o < 456) :
    ¬ scratch m S (gbase m0 + BitVec.ofNat 64 o) := by
  rw [gbase_sub]
  exact dn_above h0 (hr.trans (gbase_sub m0)) hS ho

/-- From offset 8 on, they are off its return address too. -/
theorem gbase_off_ret (h0 : StackOk m0 N) (hS : S + 448 ≤ N) (hr : rspOf m = gbase m0) {o : Nat} (h8 : 8 ≤ o)
    (ho : o < 456) : ¬ scratchRet m S (gbase m0 + BitVec.ofNat 64 o) := by
  have e := dn_toNat h0 (j := 448) (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  rw [gbase_sub] at hr ⊢
  have e1 : (rspOf m0 - BitVec.ofNat 64 448 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 448 + o := by
    rw [toNat_add_ofNat _ _ (by omega), e]
  have e2 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 448 - S := by
    rw [hr, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e]
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2, e1]
  omega

/-- The frame starts 48 bytes above it. -/
theorem low_fr (m0 : MachineData) (o : Nat) : lowB m0 + BitVec.ofNat 64 (48 + o) = fr m0 o :=
  fr_dn m0 (j := 368) (by decide) (by decide) o

theorem low_stk (h0 : StackOk m0 N) (hN : 368 ≤ N) {o : Nat} (ho : o < 376) :
    scratchRet m0 N (lowB m0 + BitVec.ofNat 64 o) := dn_stk h0 hN ho

theorem low_toNat (h0 : StackOk m0 N) (hN : 368 ≤ N) : (lowB m0).toNat = (rspOf m0).toNat - 368 := dn_toNat h0 hN

theorem low_in (h0 : StackOk m0 N) (hN : 368 ≤ N) {q : BitVec 64} (hq : InRange (lowB m0) 376 q) :
    scratchRet m0 N q := by
  rw [← BarFix.at_off (lowB m0) q]
  exact low_stk h0 hN hq

/-- A word of the frame, as a walk at `run_layers`' call loads it. -/
theorem Frame.loadLow [Kraken.Labels] {env : Env} {ws : List (Nat × BitVec 64)} (h : Frame ws m0 env.mem0)
    (hb : env.base 0 = lowB m0) {o : Nat} {v : BitVec 64} (hw : (o, v) ∈ ws) : env.load 0 (48 + o) 8 = v := by
  have e : WordAt env.mem0 (fr m0 o) 8 v.toNat := h.words (o, v) hw
  have ea : env.base 0 + BitVec.ofNat 64 (48 + o) = fr m0 o :=
    (congrArg (fun a => a + BitVec.ofNat 64 (48 + o)) hb).trans (low_fr m0 o)
  rw [← ea] at e
  exact load_addr (r := 0) (o := 48 + o) e

/-- A byte of the frame above the return address slot, off the stack of a callee that the closure calls. -/
theorem fr_off_low {o : Nat} (h0 : StackOk m0 N) (hS : S + 320 ≤ N) (h8 : 8 ≤ o) (ho : o < 328) :
    ¬ InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) (fr m0 o) := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
  have e1 : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 320 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e0]
    omega
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, fr_toNat h0 (by omega) ho]
  omega

/-- The stack of that callee is on the claim's. -/
theorem fr_low (h0 : StackOk m0 N) (hS : S + 320 ≤ N) {q : BitVec 64}
    (hq : InRange (fr m0 0 - BitVec.ofNat 64 S) (S + 8) q) : scratchRet m0 N q := by
  have h1 := h0.1
  have h2 := h0.2.1
  have e0 := fr_toNat h0 (by omega) (o := 0) (by decide)
  have e1 : (fr m0 0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - 320 - S := by
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), e0]
    omega
  have e2 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2]
  omega

/-- The stack of a function entered at the RSP of the allocator's functions. -/
theorem gbase_low {i : Nat} (h0 : StackOk m0 N) (hS : S + 448 ≤ N) (hi : i < S + 456) :
    scratchRet m0 N (gbase m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  have hb : (gbase m0).toNat = (rspOf m0).toNat - 448 := by rw [gbase_sub]; exact dn_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gbase m0) (n := S) (by omega)
  have e2 : (gbase m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 448 - S + i := by
    rw [BitVec.toNat_add, e1, hb, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e2]
  omega

end

end

end ProverX64V3Clmul.Ntt.Rebuild
