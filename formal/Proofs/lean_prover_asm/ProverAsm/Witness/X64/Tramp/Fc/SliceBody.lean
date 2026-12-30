module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceGather
public import ProverAsm.Witness.X64.Tramp.Slice.Body

/-!
# The slice's loops' invariants, and a word's gather and transpose

`from_committed`'s slice (`FcSliceSpec`, directives `150 → 653`) writes, for each lane `l < 25` and
word `w < 8`, the state's words `8·(64 l + z) + w` (`sSlot`) as `sWord`: `transpose64` of lane `l`
of the 64 committed instances from `64 w` (`sliceIn_at`).

- `SPre`: `FcSlicePre` by its parts;
- `SBase`: what the loops keep: RSP, RBX the state, RBP, R10 the start's RBX plus one, the frame
  pointers (`stRegs`), the direction flag, memory kept mapped and the same outside the state and the
  frame's bytes `[96, 160)` and `[192, 1408)` (`SWritten`);
- `SDone m0 t`: the state's words of the lanes and words before `t` are the model's;
- `SLane` (`174`), `SWord` (`181`): the lane and word loops' heads;
- `sWord_mid` (`181 → 635`): the gather and the transpose, the frame's 64 words from `352` the
  lane and word's `sWord`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Witness.X64.Transpose
open ProverAsm.Witness.X64.Lanes (Table TablesIn InTables tableAddr)
open ProverAsm.Model.KeccakGkr.Witness (inputLane transpose64)

@[expose] public section

/-- The state's address at the start: the frame word at `40`. -/
def sSt (m0 : MachineData) : BitVec 64 := fcPtr m0 40

/-- The committed inputs' address at the start: the frame word at `32`. -/
def sInp (m0 : MachineData) : BitVec 64 := fcPtr m0 32

/-- The 512 committed instances at the start. -/
def sIn (m0 : MachineData) : Array LeanVM.Semantics.KeccakState := decodeInputs (sInp m0) 512 m0.dmem

/-- **The model's word** of lane `l`, word `w`, row `z`: `transpose64` of lane `l` of the 64
instances from `64 w`. -/
def sWord (m0 : MachineData) (l w z : Nat) : BitVec 64 :=
  (transpose64 (fun i ↦ inputLane (sIn m0) (64 * w + i) l) z).toBitVec

/-- The state's word `8·(64 l + z) + w`. -/
def sSlot (m0 : MachineData) (l w z : Nat) : BitVec 64 :=
  sSt m0 + BitVec.ofNat 64 (8 * (8 * (64 * l + z) + w))

/-- The bytes the loops write: the state and the frame's bytes `[96, 160)` and `[192, 1408)`. -/
def SWritten (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (sSt m0) stateBytes p ∨ FrameRange (rspOf m0) 96 160 p ∨
    FrameRange (rspOf m0) 192 fcFrameBytes p

/-- **What the loops keep.** -/
structure SBase (m0 m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0
  rbx : reg m .rbx = sSt m0
  rbp : reg m .rbp = reg m0 .rbp
  r10 : reg m .r10 = reg m0 .rbx + 1#64
  regs : ∀ p ∈ stRegs, m.regs.get64 p.1 = symVal (rspOf m) p.2
  df : m.df = m0.df
  mem : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (SWritten m0)

/-- **The words done**: the state's words of the lanes and words before `t` are the model's. -/
def SDone (m0 : MachineData) (t : Nat) (m : MachineData) : Prop :=
  ∀ l w z, 8 * l + w < t → w < 8 → z < 64 → word m.dmem (sSlot m0 l w z) = sWord m0 l w z

/-- **The lane loop's head** (`174`) for lane `l`. -/
structure SLane (m0 : MachineData) (l : Nat) (m : MachineData) : Prop extends SBase m0 m where
  rcx : reg m .rcx = BitVec.ofNat 64 l
  rax : reg m .rax = sSt m0 + BitVec.ofNat 64 (192 + 4096 * l)
  done : SDone m0 (8 * l) m

/-- **The word loop's head** (`181`) for lane `l` and word `w`. -/
structure SWord (m0 : MachineData) (l w : Nat) (m : MachineData) : Prop extends SBase m0 m where
  rcx : reg m .rcx = BitVec.ofNat 64 (l + 1)
  rax : reg m .rax = sSt m0 + BitVec.ofNat 64 (192 + 4096 * l)
  rdx : reg m .rdx = sInp m0 + BitVec.ofNat 64 (8 * l)
  rsi : reg m .rsi = sSt m0 + BitVec.ofNat 64 (192 + 4096 * l + 8 * w)
  r8 : reg m .r8 = BitVec.ofNat 64 w
  done : SDone m0 (8 * l + w) m

/-- **The slice's start**, `FcSlicePre` by its parts. -/
structure SPre [Kraken.Labels] (m0 : MachineData) : Prop where
  align : (rspOf m0).toNat % 32 = 0
  frame : Mapped m0.dmem (rspOf m0) fcFrameBytes
  frameNoWrap : NoWrap (rspOf m0) fcFrameBytes
  swap : SwapRegs m0
  state : Mapped m0.dmem (sSt m0) stateBytes
  stateNoWrap : NoWrap (sSt m0) stateBytes
  inputs : Mapped m0.dmem (sInp m0) stateBytes
  inputsNoWrap : NoWrap (sInp m0) stateBytes
  stFrame : Apart (sSt m0) stateBytes (rspOf m0) fcFrameBytes
  inSt : Apart (sInp m0) stateBytes (sSt m0) stateBytes
  inFrame : Apart (sInp m0) stateBytes (rspOf m0) fcFrameBytes
  tables : TablesIn m0.dmem fcTables
  tablesOff : ∀ p, InTables fcTables p →
    ¬ InRange (sSt m0) stateBytes p ∧ ¬ InRange (rspOf m0) fcFrameBytes p

end

public section

variable {m0 : MachineData}

theorem sPre_of [Kraken.Labels] (h : FcSlicePre m0) : SPre m0 :=
  let ⟨⟨a, b, c⟩, d, e, f, g, i, j, k, l, n, o⟩ := h
  ⟨a, b, c, d, e, f, g, i, j, k, l, n, o⟩

/-- `SBase` carried along a step that keeps RSP, RBX, RBP, R10, the frame pointers and the direction
flag and writes only where the loops write. -/
theorem SBase.step {m d : MachineData} (h : SBase m0 m) (hrsp : rspOf d = rspOf m)
    (hrbx : reg d .rbx = reg m .rbx) (hrbp : reg d .rbp = reg m .rbp)
    (hr10 : reg d .r10 = reg m .r10)
    (hregs : ∀ p ∈ stRegs, d.regs.get64 p.1 = symVal (rspOf d) p.2) (hdf : d.df = m.df)
    (hk : Kept m.dmem d.dmem) {R : BitVec 64 → Prop} (hs : SameOutside m.dmem d.dmem R)
    (hR : ∀ p, R p → SWritten m0 p) : SBase m0 d :=
  ⟨hrsp.trans h.rsp, hrbx.trans h.rbx, hrbp.trans h.rbp, hr10.trans h.r10, hregs, hdf.trans h.df,
    h.mem.trans hk, (h.same.trans hs).mono fun p hp ↦ hp.elim id (hR p)⟩

/-- The gather's and the fix's frame bytes are written bytes. -/
theorem sFrameW_written {f p : BitVec 64} (hf : f = rspOf m0) (h : SFrameW f p) : SWritten m0 p := by
  subst hf
  simp only [SFrameW, FrameRange] at h
  simp only [SWritten, FrameRange, fcFrameBytes]
  omega

variable [Kraken.Labels]

/-- An input's byte is not written. -/
theorem sInput_not_written (hp : SPre m0) {j : Nat} (hj : j < stateBytes) :
    ¬ SWritten m0 (sInp m0 + BitVec.ofNat 64 j) := by
  have h1 := hp.inSt; have h2 := hp.inFrame; have h3 := hp.inputsNoWrap; have h4 := hp.stateNoWrap
  simp only [Apart, NoWrap, stateBytes, fcFrameBytes] at h1 h2 h3 h4 hj
  have ht : (sInp m0 + BitVec.ofNat 64 j).toNat = (sInp m0).toNat + j :=
    Slice.toNat_add_ofNat' (by omega)
  rintro (hs | hf | hf)
  · have := Slice.inRange_toNat (by simp only [stateBytes]; omega) hs
    simp only [stateBytes] at this
    omega
  · simp only [FrameRange] at hf; omega
  · simp only [FrameRange, fcFrameBytes] at hf; omega

/-- A state's byte is not in the frame. -/
theorem sState_not_frame (hp : SPre m0) {j : Nat} (hj : j < stateBytes) {lo hi : Nat}
    (hhi : hi ≤ fcFrameBytes) : ¬ FrameRange (rspOf m0) lo hi (sSt m0 + BitVec.ofNat 64 j) := by
  have h1 := hp.stFrame; have h4 := hp.stateNoWrap
  simp only [Apart, NoWrap, fcFrameBytes, stateBytes, FrameRange] at *
  rw [Slice.toNat_add_ofNat' (by omega)]
  omega

/-- A state word's byte is not in the frame. -/
theorem sSlot_not_frame (hp : SPre m0) {l w z i : Nat} (hl : l < 25) (hw : w < 8) (hz : z < 64)
    (hi : i < 8) {lo hi' : Nat} (hhi : hi' ≤ fcFrameBytes) :
    ¬ FrameRange (rspOf m0) lo hi' (sSlot m0 l w z + BitVec.ofNat 64 i) := by
  rw [sSlot, Slice.add_ofNat_add]
  exact sState_not_frame hp (by simp only [stateBytes]; omega) hhi

/-- `SDone` kept by a step that writes only in the frame's bytes `SFrameW`. -/
theorem SDone.frame (hp : SPre m0) {t : Nat} (ht : t ≤ 200) {m d : MachineData} (h : SDone m0 t m)
    (hs : SameOutside m.dmem d.dmem (SFrameW (rspOf m0))) : SDone m0 t d :=
  fun l w z hlt hw hz ↦ by
    rw [Slice.word_same hs fun i hi hf ↦ hf.elim
      (sSlot_not_frame hp (by omega) hw hz hi (by decide))
      (sSlot_not_frame hp (by omega) hw hz hi (by decide))]
    exact h l w z hlt hw hz

/-- **The constants** where only the loops' bytes change. -/
theorem sConsts (hp : SPre m0) {d : MachineData} (hd : SameOutside m0.dmem d.dmem (SWritten m0)) :
    ConstsIn fcT d.dmem (rspOf m0) where
  tables t ht := by
    obtain ⟨hb, hnw, hal⟩ := hp.tables t ht
    refine ⟨fun i hi ↦ ?_, hnw, hal⟩
    have hin : InTables fcTables (tableAddr t + BitVec.ofNat 64 i) :=
      ⟨t, ht, by
        simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩
    obtain ⟨hs, hf⟩ := hp.tablesOff _ hin
    rw [hd _ ?_, hb i hi]
    have hF := hp.frameNoWrap
    simp only [NoWrap] at hF
    rintro (h | h | h)
    · exact hs h
    · simp only [FrameRange] at h
      exact hf (Slice.inRange_of_toNat (by omega) (by simp only [fcFrameBytes]; omega))
    · simp only [FrameRange] at h
      exact hf (Slice.inRange_of_toNat (by omega) (by omega))
  apart t ht := by
    have hlen : 0 < t.2.1.length := by
      simp only [fcT, fcTables, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide
    have := Slice.apart_of_bytes (a := rspOf m0) (b := tableAddr t) (n := fcFrameBytes) (by decide)
      hlen fun i hi ↦ (hp.tablesOff _ ⟨t, ht, by
        simp only [InRange]; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega⟩).2
    show Apart (rspOf m0) fcFrameBytes _ _
    simp only [Apart] at this ⊢
    exact this.symm

/-- **The stages' frame and constants** where only the loops' bytes change. -/
theorem sFrameOk (hp : SPre m0) {d : MachineData} (hB : SBase m0 d) : Transpose.FrameOk fcT d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hB.rsp]
  · exact hp.align
  · exact hp.frame.of_kept hB.mem
  · exact hp.frameNoWrap
  · exact sConsts hp hB.same

omit [Kraken.Labels] in
/-- The rows of lane `l` and word `w`: from the inputs plus `8 l + 12800 w`. -/
theorem sRows_eq {l w : Nat} {m : MachineData} (h : SWord m0 l w m) :
    sRowsOf m = sInp m0 + BitVec.ofNat 64 (8 * l + 12800 * w) := by
  rw [sRowsOf, h.rdx, h.r8, show (12800#64 : BitVec 64) = BitVec.ofNat 64 12800 from rfl,
    ← BitVec.ofNat_mul, Slice.add_ofNat_add, Nat.mul_comm w]

/-- **A row's word** is the model's lane: row `c` of lane `l` and word `w` is lane `l` of instance
`64 w + c`. -/
theorem sRow_word (hp : SPre m0) {l w c : Nat} (hl : l < 25) (hw : w < 8) (hc : c < 64) :
    word m0.dmem (sInp m0 + BitVec.ofNat 64 (8 * l + 12800 * w) + BitVec.ofNat 64 (200 * c)) =
      (inputLane (sIn m0) (64 * w + c) l).toBitVec := by
  have hr := Slice.rowW_eq (nr := 512) (w := w) (c := c) hp.inputs hl
  have h512 : 64 * w + c < 512 := by omega
  simp only [Slice.rowW, h512, ↓reduceIte] at hr
  rw [Slice.add_ofNat_add, sIn, ← hr, show 8 * l + 12800 * w + 200 * c = 200 * (64 * w + c) + 8 * l by
    omega]

end

section
variable [Host] {m0 : MachineData}

/-- **A word's gather and transpose**: from the word loop's head (`181`) to the scatter (`635`), the
frame's 64 words from `352` the lane and word's `sWord`; RCX, RAX, RDX, RSI kept, R8 incremented,
RDI `0`. -/
public theorem sWord_mid {Rd Wr : BitVec 64 → Prop} {k : Nat} (hp : Placed fcCode k) (hpre : SPre m0) (hin : FcSliceIn Rd Wr m0) {l w : Nat} (hl : l < 25)
    (hw : w < 8) {m : MachineData} (h : SWord m0 l w m) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 635) ∧ SBase m0 st.data ∧
      reg st.data .rcx = reg m .rcx ∧ reg st.data .rax = reg m .rax ∧
      reg st.data .rdx = reg m .rdx ∧ reg st.data .rsi = reg m .rsi ∧
      reg st.data .r8 = BitVec.ofNat 64 (w + 1) ∧ reg st.data .rdi = 0#64 ∧
      SDone m0 (8 * l + w) st.data ∧
      ∀ z < 64, word st.data.dmem (rspOf m0 + BitVec.ofNat 64 (352 + 8 * z)) = sWord m0 l w z)
      ⟨m, Host.addrOf (k + 181)⟩ := by
  have hB := h.toSBase
  have hI := hpre.inputsNoWrap
  have hFr := hpre.inFrame
  simp only [NoWrap, Apart, stateBytes, fcFrameBytes] at hI hFr
  have hrows := sRows_eq h
  have hrn : (sInp m0 + BitVec.ofNat 64 (8 * l + 12800 * w)).toNat =
      (sInp m0).toNat + (8 * l + 12800 * w) := Slice.toNat_add_ofNat' (by omega)
  have hg : SGatherOk m :=
    { toFrameOk := sFrameOk hpre hB
      regs := hB.regs
      rows := by
        rw [hrows]
        intro i hi
        rw [Slice.add_ofNat_add]
        exact hB.mem _ (hpre.inputs _ (by simp only [sRowsSize, stateBytes] at hi ⊢; omega))
      rowsNoWrap := by
        rw [hrows]; simp only [NoWrap, sRowsSize]; omega
      rowsApart := by
        rw [hrows, hB.rsp]; simp only [Apart, sRowsSize, fcFrameBytes]; omega }
  have hrd : ∀ i < sRowsSize, Rd (sRowsOf m + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hrows, Slice.add_ofNat_add]
    exact hin.inputs _ (by simp only [sRowsSize, stateBytes] at hi ⊢; omega)
  refine (sGather_spec hp hg (by rw [hB.rsp]; exact ⟨hin.frame, hin.tables⟩) hrd).bindR fun st1 h1 ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨hpc1, hst1, hrsp1, hbits1, hk1, hr8_1, hdf1, hkm1, hs1⟩ := h1
  simp only at hpc1 hst1 hrsp1 hbits1 hk1 hr8_1 hdf1 hkm1 hs1
  subst hpc1
  refine (sTranspose_spec hp hst1 (by rw [hrsp1, hB.rsp]; exact ⟨hin.frame, hin.tables⟩)).monoR fun st2 h2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hbits2, hk2, hst2, hdf2, hkm2, hs2⟩ := h2
  rw [hrsp1, hB.rsp] at hbits2 hs2
  rw [hB.rsp] at hbits1 hs1
  have k1 : ∀ r ∈ sKeep, r ≠ .r8 → reg st2.data r = reg m r := fun r hr hr8 ↦
    (hk2 r hr).trans (hk1 r hr hr8)
  have hregs2 : ∀ p ∈ stRegs ++ [(.rdi, .lit 0)], st2.data.regs.get64 p.1 = symVal (rspOf st2.data) p.2 :=
    hst2.regs
  have hB2 : SBase m0 st2.data := hB.step (hrsp2.trans hrsp1) (k1 .rbx (by simp [sKeep]) (by decide))
    (k1 .rbp (by simp [sKeep]) (by decide)) (k1 .r10 (by simp [sKeep]) (by decide))
    (fun p hp ↦ hregs2 p (List.mem_append_left _ hp)) (hdf2.trans hdf1) (hkm1.trans hkm2)
    (hs1.trans hs2) fun p hp ↦ hp.elim (sFrameW_written rfl) (sFrameW_written rfl)
  refine ⟨hpc2, hB2, k1 _ (by simp [sKeep]) (by decide), k1 _ (by simp [sKeep]) (by decide),
    k1 _ (by simp [sKeep]) (by decide), k1 _ (by simp [sKeep]) (by decide), ?_,
    hregs2 (.rdi, .lit 0) (by simp), h.done.frame hpre (by omega) ?_, fun z hz ↦ ?_⟩
  · rw [NativeRustcX64.reg, hk2 .r8 (by simp [sKeep]), ← NativeRustcX64.reg, hr8_1, h.r8,
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, Slice.ofNat_add_lit]
  · exact (hs1.trans hs2).mono fun p hp ↦ hp.elim id id
  · refine BitVec.eq_of_getLsbD_eq fun c hc ↦ ?_
    obtain ⟨a1, b1, hsrc⟩ := chainF_eq hz hc
    have hc2 : (chainF z c).2 = z := congrArg Prod.snd hsrc
    rw [hbits2 z hz c hc, hbits1 _ a1 _ b1, hsrc, hc2]
    dsimp only
    rw [Slice.word_same hB.same fun i hi ↦ ?_, hrows, sRow_word hpre hl hw hc, sWord,
      ProverAsm.Model.KeccakGkr.Witness.bit_transpose64 _ _ hc]
    rw [hrows, Slice.add_ofNat_add, Slice.add_ofNat_add]
    exact sInput_not_written hpre (by simp only [stateBytes]; omega)

end

end ProverAsm.Witness.X64.Tramp.Fc
