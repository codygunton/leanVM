module

public import ProverX64V3Clmul.Execute.Grow

/-!
# `Mem::grow`'s run (x86-64)

What the proof of `GrowSpec` (`Grow.lean`) keeps along the run, and its entry and return; the calls
are `GrowCall.lean` and `GrowStep.lean`, the loop and `grow_spec` `GrowLoop.lean`. The loop's states:

- `Head`: at `.LMemGrow_2` (33), `n` pages pushed; `Carry` is what the run keeps.
- `Store`: at `.LMemGrow_5` (26), the next page `p` allocated, the table with room for it.

`Carry` holds, from the entry `m0` (runtime `σ0`, table `h0` of length `len0`) to a state in the
runtime's state `σ` with the table `h` and the pages `ps`: the run's effect on the runtime
(`KeccakGkr.Frame`: memory changed only on the stack below the entry's RSP, in the table's header,
`used`, the old table block, the runtime's memory and unmapped memory), the pushed registers and
the return address, `used`, the table's header, its old entries and the new pages', the pages live
and zeroed, the live blocks, and the new blocks' bytes, each the runtime's, unmapped, or the old
table block's at the entry (`FreshB`).
-/

namespace ProverX64V3Clmul.Execute.Grow

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.MemGrow ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (Frame Frame.refl Frame.trans Frame.mono Frame.of_post toNat_sub_of_le
  toNat_add_of_lt scratchRet_iff scratch_iff isNone_of_kept not_isNone_of_isSome)
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf wordOf_lt)

@[expose] public section

variable [Kraken.Labels]

/-- What the run gave the runtime: the table's `RawVecInner` (to `grow_one`), the old table block,
and what the runtime owned or was unmapped at the entry (the blocks handed out since). -/
def Gg (σ0 : RtState) (h0 : VecHdr) (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) 16 p ∨ InRegions (h0.block 8) p ∨ σ0.own p ∨ (m0.dmem.get? p).isNone

/-- Where the run writes: the stack below the entry's RSP, the table's header and `used`, and
`Gg`. -/
def Ww (S : Nat) (σ0 : RtState) (h0 : VecHdr) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 (S + growFrame) p ∨ InRange (reg m0 .rdi) 24 p ∨
    InRange (reg m0 .rdi + 736#64) 8 p ∨ Gg σ0 h0 m0 p

/-- A byte of a block handed out during the run: the runtime's, unmapped, or the old table
block's, at the entry. -/
def FreshB (σ0 : RtState) (h0 : VecHdr) (m0 : MachineData) (p : BitVec 64) : Prop :=
  σ0.own p ∨ (m0.dmem.get? p).isNone ∨ InRegions (h0.block 8) p

/-- The bytes the run keeps track of: the pushes and the return address, the table's header and
`used`, the table's block and the pages. -/
def Tracked (m0 : MachineData) (h : VecHdr) (ps : List (BitVec 64)) (q : BitVec 64) : Prop :=
  InRange (rspOf m0 - 40#64) 48 q ∨ InRange (reg m0 .rdi) 24 q ∨
    InRange (reg m0 .rdi + 736#64) 8 q ∨ InRegions (h.block 8) q ∨
    ∃ i, ∃ hi : i < ps.length, InRange ps[i] pageBytes q

/-- The pushed registers: their offsets in the frame from its base, `stackBelow m0 growFrame`. -/
def saved : List (Nat × Reg64) := [(8, .rbx), (16, .r12), (24, .r13), (32, .r14), (40, .r15)]

/-- **What the run keeps**, `n` entries of the pages `ps` written. -/
structure Carry (rt : Runtime) (S : Nat) (σ0 : RtState) (h0 : VecHdr) (len0 : Nat)
    (m0 : MachineData) (n : Nat) (σ : RtState) (h : VecHdr) (ps : List (BitVec 64))
    (d : MachineData) : Prop where
  fr : Frame rt σ0 σ (Ww S σ0 h0 m0) (Gg σ0 h0 m0) m0 d
  saves : ∀ x ∈ saved,
    WordAt d.dmem (stackBelow m0 growFrame + BitVec.ofNat 64 x.1) 8 (reg m0 x.2).toNat
  ret : ∀ j < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  used : WordAt d.dmem (reg m0 .rdi + 736#64) 8 (reg m0 .rsi + 1#64).toNat
  hdr : RawVecAt d.dmem (reg m0 .rdi) h
  lenW : WordAt d.dmem (reg m0 .rdi + 16#64) 8 (len0 + n)
  le : len0 + n ≤ h.cap.toNat
  cap : 8 * h.cap.toNat < 2 ^ 63
  live : BlocksLive σ d.dmem (h.block 8)
  old : BytesAt d.dmem h.ptr (NativeRustcX64.bytesOf m0.dmem h0.ptr (8 * len0))
  nle : n ≤ ps.length
  ents : ∀ i (hi : i < ps.length), i < n →
    WordAt d.dmem (h.ptr + BitVec.ofNat 64 (8 * (len0 + i))) 8 ps[i].toNat
  pages : ∀ i (hi : i < ps.length),
    (ps[i], pageBytes) ∈ σ.live ∧ BytesAt d.dmem ps[i] (List.replicate pageBytes 0)
  liveIff : ∀ b, b ∈ σ.live ↔
    (b ∈ σ0.live ∧ b ∉ h0.block 8) ∨ b ∈ h.block 8 ∨ b ∈ ps.map (·, pageBytes)
  fresh : ∀ b ∈ σ.live, b ∉ σ0.live → ∀ i < b.2, FreshB σ0 h0 m0 (b.1 + BitVec.ofNat 64 i)
  pagesFresh : ∀ i (hi : i < ps.length), ∀ j < pageBytes, FreshB σ0 h0 m0 (ps[i] + BitVec.ofNat 64 j)
  memOwn : NotOwned σ [(reg m0 .rdi, memBytes)]
  memLive : ∀ b ∈ σ.live, 0 < b.2 → Apart b.1 b.2 (reg m0 .rdi) memBytes
  blockStack : ∀ b ∈ h.block 8, Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 (S + growFrame))
    (S + growFrame + 8)
  blk : ∀ q, InRegions (h.block 8) q → FreshB σ0 h0 m0 q
  pageNe : ∀ i (hi : i < ps.length), (ps[i], pageBytes) ∉ h.block 8
  nodup : ps.Nodup
  form : h = h0 ∨ h.ptr.toNat % 8 = 0

end

@[expose] public section
variable [Host]

/-- **At the loop's head**, `n` pages pushed, another to come. -/
structure Head (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (h0 : VecHdr) (len0 : Nat)
    (m0 : MachineData) (n : Nat) (σ : RtState) (h : VecHdr) (ps : List (BitVec 64))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 33)
  rsp : rspOf st.data = stackBelow m0 growFrame + 8#64
  r14 : reg st.data .r14 = reg m0 .rdi
  r12 : reg st.data .r12 = BitVec.ofNat 64 (len0 + n)
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((reg m0 .rsi).toNat / 65536 + 1)
  r13 : reg st.data .r13 = (Kraken.label! "calloc").toBitVec
  rbp : reg st.data .rbp = reg m0 .rbp
  df : st.data.df = false
  len : ps.length = n
  more : len0 + n ≤ (reg m0 .rsi).toNat / 65536
  c : Carry rt S σ0 h0 len0 m0 n σ h ps st.data

/-- **At the store** of page `p`, the last of `ps`, the table with room for it. -/
structure Store (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (h0 : VecHdr) (len0 : Nat)
    (m0 : MachineData) (n : Nat) (σ : RtState) (h : VecHdr) (ps : List (BitVec 64))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 26)
  rsp : rspOf st.data = stackBelow m0 growFrame + 8#64
  r14 : reg st.data .r14 = reg m0 .rdi
  r12 : reg st.data .r12 = BitVec.ofNat 64 (len0 + n)
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((reg m0 .rsi).toNat / 65536 + 1)
  r13 : reg st.data .r13 = (Kraken.label! "calloc").toBitVec
  r15 : ps[n]? = some (reg st.data .r15)
  rbp : reg st.data .rbp = reg m0 .rbp
  df : st.data.df = false
  len : ps.length = n + 1
  more : len0 + n ≤ (reg m0 .rsi).toNat / 65536
  room : len0 + n < h.cap.toNat
  c : Carry rt S σ0 h0 len0 m0 n σ h ps st.data

/-- The function's return, with its postcondition. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (h0 : VecHdr) (len0 : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ GrowPost rt S σ0 h0 len0 m0 st.data

end

/-! ## Generic facts -/

public section

/-- A table's block, when it has one: nonempty. -/
theorem block_pos {hv : VecHdr} {b : BitVec 64 × Nat} (hb : b ∈ hv.block 8) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · simp at hb
  · rename_i hc
    rw [List.mem_singleton] at hb
    subst hb
    have : hv.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq (by simpa using h0))
    show 0 < 8 * hv.cap.toNat
    omega

/-- A range that holds a byte is nonempty. -/
theorem pos_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : 0 < n := by
  unfold InRange at h
  omega

/-- **Apart from a range**: the bytes of a non-wrapping range of which none lies in another. -/
theorem apart_of_not_mem {a A : BitVec 64} {n N : Nat} (hn : 0 < n) (hN : 0 < N) (ha : NoWrap a n)
    (h : ∀ i < n, ¬ (A.toNat ≤ (a + BitVec.ofNat 64 i).toNat ∧
      (a + BitVec.ofNat 64 i).toNat < A.toNat + N)) : Apart a n A N := by
  unfold NoWrap at ha
  unfold Apart
  by_cases h1 : a.toNat + n ≤ A.toNat
  · exact .inl h1
  by_cases h2 : A.toNat + N ≤ a.toNat
  · exact .inr h2
  exfalso
  by_cases h3 : A.toNat ≤ a.toNat
  · exact h 0 hn ⟨by rw [toNat_add_of_lt (by omega)]; omega, by rw [toNat_add_of_lt (by omega)]; omega⟩
  · exact h (A.toNat - a.toNat) (by omega)
      ⟨by rw [toNat_add_of_lt (by omega)]; omega, by rw [toNat_add_of_lt (by omega)]; omega⟩

/-- A word of 8 bytes is below `2 ^ 64`. -/
theorem lt_of_wordAt8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  rw [← h.2]; exact wordOf_lt _ _

variable [Kraken.Labels]

/-- A load of a word. -/
theorem load_word {env : Env} {r off v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 v) : env.load r off 8 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

variable {rt : Runtime} {σ σ' σ0 : RtState} {W G : BitVec 64 → Prop} {m0 d1 d2 : MachineData}

/-- **A comparison `x ≤ y`** as the code makes it, `x < y` or `x = y`, of two words. -/
theorem le_eval {env : Env} {a b : Sym} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) :
    ((SBool.cmp .ult .W64 a b).or (SBool.cmp .eq .W64 a b)).eval env = decide (x ≤ y) := by
  have he : (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
    · rintro rfl; rfl
  simp only [SBool.eval, CmpOp.apply, low_W64, ha, hb, he, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- **The run's own writes**, after a run with the effect `Frame`: bytes that the runtime does not
own, none of its GOT slots, keep its state. -/
theorem Frame.then_writes (hf : Frame rt σ0 σ W G m0 d1) {W' : BitVec 64 → Prop}
    (hk : Kept d1.dmem d2.dmem) (hw : SameOutside d1.dmem d2.dmem W')
    (hown : ∀ p, W' p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W' (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ0 σ (fun p ↦ W p ∨ W' p) (fun p ↦ G p ∨ False) m0 d2 := by
  refine Frame.trans hf ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hf.2.1 fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hf.2.2.1 hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun p hp ↦ .inl hp,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hf.2.2.2.2.2.1 hw hgot, ⟨rfl, rfl⟩⟩

end

/-! ## The entry -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h0 : VecHdr} {len0 : Nat}
  {m0 : MachineData}

/-- The environment of the entry's walk: the frame, the `Mem`'s first bytes, `calloc`'s GOT slot. -/
abbrev entEnv (m0 : MachineData) : Env :=
  { Env.ofMachine m0 [(stackBelow m0 growFrame, growFrame + 8), (reg m0 .rdi, memBytes),
      (gotAddr "calloc", 8)] with roRegions := [2] }

theorem GrowPre.T (h : GrowPre rt S σ0 h0 len0 m0) : S + growFrame ≤ (rspOf m0).toNat := h.rt.1.1
theorem GrowPre.top (h : GrowPre rt S σ0 h0 len0 m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := h.rt.1.2.1

theorem GrowPre.T' (h : GrowPre rt S σ0 h0 len0 m0) : S + 48 ≤ (rspOf m0).toNat := h.rt.1.1

theorem GrowPre.frame (h : GrowPre rt S σ0 h0 len0 m0) :
    (stackBelow m0 growFrame).toNat = (rspOf m0).toNat - 48 :=
  stackBelow_toNat (F := growFrame) (by have := h.T'; show 48 ≤ _; omega)



theorem GrowPre.callocGot (h : GrowPre rt S σ0 h0 len0 m0) :
    WordAt m0.dmem (gotAddr "calloc") 8 (Kraken.label! "calloc").toBitVec.toNat ∧
      NoWrap (gotAddr "calloc") 8 ∧
      (∀ i < 8, ¬ σ0.own (gotAddr "calloc" + BitVec.ofNat 64 i)) ∧
      (∀ i < 8, ¬ scratchRet m0 (S + growFrame) (gotAddr "calloc" + BitVec.ofNat 64 i)) ∧
      ∀ i < 8, ¬ InRange (reg m0 .rdi) memBytes (gotAddr "calloc" + BitVec.ofNat 64 i) :=
  have hc : "calloc" ∈ runtimeSyms := by decide
  ⟨(h.rt.2.2.2.2.1.1 _ hc).1, (h.rt.2.2.2.2.1.1 _ hc).2.1, (h.rt.2.2.2.2.1.1 _ hc).2.2,
    h.rt.2.2.2.2.2 _ hc, h.memGot _ hc⟩

/-- The entry's environment is well formed. -/
theorem GrowPre.wf (h : GrowPre rt S σ0 h0 len0 m0) : (entEnv m0).WFRo := by
  obtain ⟨hgw, hgnw, -, hgs, hgm⟩ := h.callocGot
  have hT := h.T
  have htop := h.top
  have hfr := h.frame
  have hmnw := h.memNoWrap
  have hms := h.memStack
  unfold NoWrap at hmnw hgnw
  unfold Apart at hms
  rw [KeccakGkr.toNat_sub_of_le hT] at hms
  refine (Env.wf_of (env := entEnv m0) ⟨⟨(ProverX64V3Clmul.Runtime.StackOk.mono h.rt.1
    (by unfold growFrame; omega)).2.2, frame_noWrap (ProverX64V3Clmul.Runtime.StackOk.mono h.rt.1
    (by unfold growFrame; omega))⟩, ⟨h.mem, h.memNoWrap⟩, ⟨hgw.1, hgnw⟩, trivial⟩ ?_).toWFRo
  simp only [Env.ofMachine, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_imp_iff,
    implies_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold Apart; rw [hfr]; unfold growFrame memBytes at *; omega
  · refine (apart_of_not_mem (by decide) (by unfold growFrame; omega) hgnw fun i hi hin ↦ hgs i hi ?_).symm
    rw [scratchRet_iff hT htop]
    rw [hfr] at hin
    unfold growFrame at *
    omega
  · refine (apart_of_not_mem (by decide) (by decide) hgnw fun i hi hin ↦ hgm i hi ?_).symm
    rw [inRange_iff hmnw]
    exact hin

/-- The entry walk's writes: the pushes, below the entry's RSP, and `used`. -/
theorem ent_written (h : GrowPre rt S σ0 h0 len0 m0) {Sy : SState} (hmem : Sy.mem = wEnt.S0.mem)
    {p : BitVec 64} (hw : Written (entEnv m0) Sy p) :
    ((rspOf m0).toNat - 40 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) ∨
      ((reg m0 .rdi).toNat + 736 ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 744) := by
  obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
  have hfr := h.frame
  have hT := h.T'
  rw [hmem, ent_mem.1] at hwm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
  rcases hwm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb <;>
    obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · exact .inr ⟨by omega, by omega⟩
  all_goals exact .inl ⟨by omega, by omega⟩

/-- **The run's state after the entry's walk.** -/
theorem carry_entry (h : GrowPre rt S σ0 h0 len0 m0) {Sy : SState} {d : MachineData}
    (hm : Match (entEnv m0) Sy d) (hmem : Sy.mem = wEnt.S0.mem) :
    Carry rt S σ0 h0 len0 m0 0 σ0 h0 [] d := by
  have hwf := h.wf
  have hT := h.T
  have htop := h.top
  have hfr := h.frame
  have hmnw := h.memNoWrap
  have hms := h.memStack
  unfold NoWrap at hmnw
  unfold Apart at hms
  rw [KeccakGkr.toNat_sub_of_le hT] at hms
  unfold growFrame memBytes at *
  -- A byte the walk did not write keeps its value.
  have hsame : ∀ p, ¬ (((rspOf m0).toNat - 40 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat) ∨
      ((reg m0 .rdi).toNat + 736 ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 744)) →
      d.dmem.get? p = m0.dmem.get? p :=
    fun p hp ↦ hm.get?_mem0_ro hwf fun hw ↦ hp (ent_written h hmem hw)
  -- The bytes of the `Mem` below 24, as numbers.
  have hmemlo : ∀ i < 24, ¬ (((rspOf m0).toNat - 40 ≤ (reg m0 .rdi + BitVec.ofNat 64 i).toNat ∧
      (reg m0 .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat) ∨
      ((reg m0 .rdi).toNat + 736 ≤ (reg m0 .rdi + BitVec.ofNat 64 i).toNat ∧
        (reg m0 .rdi + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + 744)) := fun i hi ↦ by
    rw [toNat_add_of_lt (by omega)]
    omega
  have hword : ∀ o v, o + 8 ≤ 24 → WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      WordAt d.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun o v ho hv ↦
    WordAt.of_agree hv fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame _ (hmemlo _ (by omega))
  have hown : ∀ p, Written (entEnv m0) Sy p → ¬ σ0.own p := fun p hp ↦ by
    rcases ent_written h hmem hp with h1 | h1
    · exact h.rt.2.2.2.1 p ((scratchRet_iff hT htop).2 ⟨by omega, by omega⟩)
    · exact h.memOwn p ⟨_, List.mem_singleton_self _, (inRange_iff h.memNoWrap).2 ⟨by omega, by
        unfold memBytes; omega⟩⟩
  have hgotw : ∀ l ∈ runtimeSyms, ∀ i < 8,
      ¬ Written (entEnv m0) Sy (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hp ↦ by
    rcases ent_written h hmem hp with h1 | h1
    · exact h.rt.2.2.2.2.2 l hl i hi
        ((scratchRet_iff hT htop).2 ⟨by omega, by omega⟩)
    · exact h.memGot l hl i hi ((inRange_iff h.memNoWrap).2 ⟨by omega, by unfold memBytes; omega⟩)
  refine
    { fr := (Frame.then_writes (Frame.refl (W := Ww S σ0 h0 m0) (G := Gg σ0 h0 m0) h.rt)
        (hm.kept_ro hwf) (hm.sameOutside_ro hwf) hown hgotw).mono (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      saves := ?_
      ret := fun j hj ↦ hsame _ (by rw [toNat_add_of_lt (by omega)]; omega)
      used := ?_
      hdr := ⟨WordAt.of_agree h.hdr.1 fun i hi ↦ hsame _ (by
          rw [toNat_add_of_lt (by omega)]; omega), hword 8 _ (by decide) h.hdr.2⟩
      lenW := hword 16 _ (by decide) h.lenW
      le := h.le
      cap := h.cap
      live := fun b hb ↦ ⟨(h.live b hb).1, fun i hi ↦ hm.kept_ro hwf _ ((h.live b hb).2.1 i hi),
        (h.live b hb).2.2⟩
      old := ?_
      nle := le_refl 0
      ents := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      pages := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      liveIff := fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      fresh := fun b hb hb' ↦ absurd hb hb'
      pagesFresh := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      memOwn := h.memOwn
      memLive := h.memLive
      blockStack := h.blockStack
      blk := fun q hq ↦ .inr (.inr hq)
      pageNe := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
      nodup := List.nodup_nil
      form := .inl rfl }
  · rcases hp with hp | hp
    · exact hp
    · rcases ent_written h hmem hp with h1 | h1
      · exact .inl ((scratch_iff hT).2 ⟨by omega, h1.2⟩)
      · refine .inr (.inr (.inl ((inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega)).2 ?_)))
        rw [show (736#64 : BitVec 64) = BitVec.ofNat 64 736 from rfl, toNat_add_of_lt (by omega)]
        omega
  · exact hp.elim id False.elim
  · have hpush : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 56 →
        (∀ i < 8, findWrite 0 (o + i) Sy.mem = some (.reg r, i)) →
        WordAt d.dmem (stackBelow m0 growFrame + BitVec.ofNat 64 o) 8 (reg m0 r).toNat :=
      fun o r ho hf ↦ wordAt_of_byteOf (hm.bytesAt_write (r := 0) (o := o) (n := 8) (v := .reg r) rfl ho hf)
    intro x hx
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact hpush _ _ (by decide) fun i hi ↦ by rw [hmem, ent_mem.1]; interval_cases i <;> rfl
  · exact wordAt_of_byteOf (hm.bytesAt_write (r := 1) (o := 736) (n := 8)
      (v := .bin .add .W64 (.reg .rsi) (.lit 1)) rfl (by decide) fun i hi ↦ by
        rw [hmem, ent_mem.1]; interval_cases i <;> rfl)
  · intro i hi
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    have hc : h0.cap ≠ 0 := fun hc ↦ by have := h.le; rw [hc] at this; simp at this; omega
    have hb : (h0.ptr, 8 * h0.cap.toNat) ∈ h0.block 8 := by
      simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
    have hle := h.le
    obtain ⟨-, hmap, hnw⟩ := h.live _ hb
    have hbs := h.blockStack _ hb
    have hbm := h.memLive _ ((h.live _ hb).1) (block_pos hb)
    unfold NoWrap at hnw
    unfold Apart at hbs hbm
    rw [KeccakGkr.toNat_sub_of_le h.T] at hbs
    dsimp only at hbs hbm hnw
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hmap i (by omega))
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hx, Option.getD_some]
    rw [hsame _ (by rw [toNat_add_of_lt (by omega)]; unfold growFrame memBytes at *; omega), hx]
  · by_cases hb' : b ∈ h0.block 8
    · exact .inr (.inl hb')
    · exact .inl ⟨hb, hb'⟩
  · rcases hb with ⟨hb, -⟩ | hb | hb
    · exact hb
    · exact (h.live b hb).1
    · simp at hb

/-- The table's header is data memory: the run holds its words. -/
theorem Carry.hdr_mapped {n : Nat} {σ : RtState} {hv : VecHdr} {ps : List (BitVec 64)} {d : MachineData}
    (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {q : BitVec 64} (hq : InRange (reg m0 .rdi) 24 q) :
    (d.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ : ∃ i < 24, q = reg m0 .rdi + BitVec.ofNat 64 i := ⟨(q - reg m0 .rdi).toNat, hq, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  have e : ∀ o ≤ i, reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o) = reg m0 .rdi + BitVec.ofNat 64 i :=
    fun o h ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h]
  rcases Nat.lt_or_ge i 8 with h1 | h1
  · exact c.hdr.1.1 i h1
  rcases Nat.lt_or_ge i 16 with h2 | h2
  · rw [← e 8 h1]; exact c.hdr.2.1 (i - 8) (by omega)
  · rw [← e 16 h2]; exact c.lenW.1 (i - 16) (by omega)

/-- **The return**: a run state whose pages reach `pagesTo`, with the callee-saved registers back,
meets the postcondition. -/
theorem post_of_carry (h : GrowPre rt S σ0 h0 len0 m0) {n : Nat} {σ : RtState} {hv : VecHdr}
    {ps : List (BitVec 64)} {d : MachineData} (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    (hn : ps.length = n) (hL : len0 + n = pagesTo len0 (reg m0 .rsi).toNat)
    (hsv : ∀ r, calleeSaved r = true → d.regs.get64 r = m0.regs.get64 r) (hdf : d.df = false) :
    GrowPost rt S σ0 h0 len0 m0 d := by
  obtain ⟨hk, hinv, hla, hso, hown, hgs⟩ := c.fr
  refine ⟨σ, hv, ps, ⟨⟨hsv, fun p hn hm ↦ ?_⟩, hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩,
    ?_, c.hdr, by rw [← hL]; exact c.lenW, by rw [← hL]; exact c.le, c.cap, c.live,
    by rw [hn, ← hL]; omega, c.old, fun i hi ↦ ⟨c.ents i hi (by omega), c.pages i hi⟩, c.liveIff,
    c.fresh, c.memOwn, c.memLive, hdf, c.nodup, fun p hp ↦ ?_, fun q ⟨b, hb, hq⟩ ↦ ?_,
    c.form⟩
  · by_cases hh : InRange (reg m0 .rdi) 24 p
    · exact c.hdr_mapped hh
    · refine hk p ?_ hm
      rintro (h' | h' | h' | h' | h')
      · exact hn (.inl h')
      · exact hh (Nat.lt_of_lt_of_le h' (by decide))
      · exact hn (.inr h')
      · exact hn (.inl h')
      · exact not_isNone_of_isSome hm h'
  · rcases h' with h' | (h' | h' | h' | h' | h' | h' | h') | (h' | h' | h' | h') | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (.inl h')))
    · exact .inr (.inr (.inl (.inr (.inl h'))))
    · exact .inr (.inr (.inl (.inl (Nat.lt_of_lt_of_le h' (by decide)))))
    · exact .inr (.inr (.inl (.inr (.inr h'))))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl (.inl (Nat.lt_of_lt_of_le h' (by decide)))))
    · exact .inr (.inr (.inl (.inr (.inr h'))))
    · exact .inl h'
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inr h'))
  · rcases hown p hp with h' | h' | h' | h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl (Nat.lt_of_lt_of_le h' (by decide))))
    · exact .inr (.inr (.inr (.inr h')))
    · exact .inl h'
    · exact .inr (.inl h')
  · have := c.used
    rwa [toNat_add_of_lt (by have := h.idx; omega)] at this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact c.pageNe i hi
  · rcases List.mem_append.1 hb with hb | hb
    · exact c.blk q ⟨b, hb, hq⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have := c.pagesFresh i hi _ hq
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- **The entry**: the walk to the loop's head, or the return when the table covers `idx`. -/
theorem entry_step (hp : Placed code k) (h : GrowPre rt S σ0 h0 len0 m0) :
    Eventually (step1 Host.exe) (fun st ↦ Done rt S σ0 h0 len0 m0 st ∨
      Head k rt S σ0 h0 len0 m0 0 σ0 h0 [] st) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hwf := h.wf
  obtain ⟨hgw, -, -, -, -⟩ := h.callocGot
  have hlen := lt_of_wordAt8 h.lenW
  have hP : (reg m0 .rsi).toNat / 65536 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (reg m0 .rsi).isLt
  have hcond := le_eval (env := entEnv m0) (a := .load 1 16 8)
    (b := .bin .shr .W64 (.reg .rsi) (.lit 16)) hlen hP (load_word h.lenW) (shr16_eval _)
  have hm0 : Match (entEnv m0) entS m0 :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m0 := m0) (m := m0) growFrame 0).trans (BitVec.add_zero _)).symm,
        (add_ofInt_zero' _).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  refine walk_then hp wEnt hwf ⟨trivial, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, trivial⟩
  · rintro st ⟨hm, ⟨hc, -⟩, hpc⟩
    have hc : decide (len0 ≤ (reg m0 .rsi).toNat / 65536) = true := hcond ▸ hc
    obtain ⟨hrsp, hr14, hr12, hr13, hrbx, hrbp, -⟩ := ent_regs
    refine .done _ (.inr ⟨hpc, ?_, ?_, ?_, ?_, ?_, hm.regs .rbp _ hrbp, hm.df.trans h.df.df, rfl,
      by simpa using hc, carry_entry h hm rfl⟩)
    · exact (hm.regs .rsp _ hrsp).trans
        (congrArg (stackBelow m0 growFrame + ·) (by decide : BitVec.ofInt 64 8 = 8#64))
    · exact (hm.regs .r14 _ hr14).trans (add_ofInt_zero' _)
    · exact (hm.regs .r12 _ hr12).trans (load_word h.lenW)
    · refine (hm.regs .rbx _ hrbx).trans ?_
      simp only [Sym.eval]
      rw [shr16_eval, add64_eval, BitVec.ofNat_add]
      rfl
    · refine (hm.regs .r13 _ hr13).trans ?_
      show (entEnv m0).load 2 0 8 = _
      rw [load_word (v := (Kraken.label! "calloc").toBitVec.toNat)
        (by rw [add_ofNat_zero']; exact hgw), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rintro st ⟨hm, ⟨hc, -⟩, hpc⟩
    have hc : decide (len0 ≤ (reg m0 .rsi).toNat / 65536) = false := hcond ▸ hc
    obtain ⟨hret, hrsp⟩ := ret_done (F := growFrame) (ProverX64V3Clmul.Runtime.StackOk.mono h.rt.1 (by unfold growFrame; omega))
      hm ent_regs.2.2.2.2.2.2 hpc
    have hsv := (saved_ro hm0 hm hwf rfl ent_keeps).1
    refine .done _ (.inl ⟨hret, hrsp, post_of_carry h (carry_entry h hm ent_mem.2) rfl ?_ hsv
      (hm.df.trans h.df.df)⟩)
    simp only [decide_eq_false_iff_not] at hc
    simp only [pagesTo, hc, ↓reduceIte, Nat.add_zero]

/-! ## The calls' stack -/

/-- The entry's stack is data memory. -/
theorem GrowPre.stack_mapped (h : GrowPre rt S σ0 h0 len0 m0) {p : BitVec 64}
    (hp : scratchRet m0 (S + growFrame) p) : (m0.dmem.get? p).isSome := by
  unfold scratchRet InRange at hp
  have := h.rt.1.2.2 _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-- What the run gave the runtime is off the entry's stack. -/
theorem GrowPre.gg_off (h : GrowPre rt S σ0 h0 len0 m0) {p : BitVec 64} (hg : Gg σ0 h0 m0 p) :
    ¬ scratchRet m0 (S + growFrame) p := fun hp ↦ by
  have hT := h.T
  have htop := h.top
  rcases hg with hg | ⟨b, hb, hg⟩ | hg | hg
  · have hms := h.memStack
    have hmnw := h.memNoWrap
    unfold Apart at hms
    unfold NoWrap at hmnw
    rw [KeccakGkr.toNat_sub_of_le hT] at hms
    rw [inRange_iff (by unfold memBytes at hmnw; omega)] at hg
    rw [scratchRet_iff hT htop] at hp
    unfold memBytes at *
    omega
  · have hbs := h.blockStack b hb
    have hnw := (h.live b hb).2.2
    unfold Apart at hbs
    unfold NoWrap at hnw
    rw [KeccakGkr.toNat_sub_of_le hT] at hbs
    rw [inRange_iff hnw] at hg
    rw [scratchRet_iff hT htop] at hp
    omega
  · exact h.rt.2.2.2.1 p hp hg
  · exact not_isNone_of_isSome (h.stack_mapped hp) hg

/-- The calls' stack, `S` bytes below the frame and the return slot, is in the entry's. -/
theorem GrowPre.scratchRet_sub (h : GrowPre rt S σ0 h0 len0 m0) {d : MachineData}
    (hr : rspOf d = stackBelow m0 growFrame) {p : BitVec 64} (hp : scratchRet d S p) :
    scratchRet m0 (S + growFrame) p := by
  have hT := h.T'
  have htop := h.top
  have hfr := h.frame
  rw [← hr] at hfr
  rw [scratchRet_iff (by omega) (by omega)] at hp
  rw [scratchRet_iff h.T htop]
  unfold growFrame
  omega

/-- **The runtime's precondition at a call**, RSP at the frame's base, after a run that gave the
runtime only `Gg`. -/
theorem GrowPre.rtPre (h : GrowPre rt S σ0 h0 len0 m0) {σ : RtState} {W : BitVec 64 → Prop}
    {d : MachineData} (hf : Frame rt σ0 σ W (Gg σ0 h0 m0) m0 d)
    (hr : rspOf d = stackBelow m0 growFrame) : RtPre rt S σ d := by
  have hT := h.T'
  have htop := h.top
  have hfr := h.frame
  have hr' : (rspOf d).toNat = (rspOf m0).toNat - 48 := by rw [hr, hfr]
  refine ⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, hf.2.1, hf.2.2.1, fun p hp ho ↦ ?_,
    hf.2.2.2.2.2.1, fun l hl i hi hp ↦ h.rt.2.2.2.2.2 l hl i hi (h.scratchRet_sub hr hp)⟩
  · have hs := h.scratchRet_sub hr (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)
    exact hf.kept_at (h.stack_mapped hs) (h.rt.2.2.2.1 _ hs) fun hg ↦ h.gg_off hg hs
  · have hp0 := h.scratchRet_sub hr hp
    rcases hf.2.2.2.2.1 p ho with h' | h' | h'
    · exact h.rt.2.2.2.1 p hp0 h'
    · exact not_isNone_of_isSome (h.stack_mapped hp0) h'
    · exact h.gg_off h' hp0

/-! ## Memory the run keeps -/

omit [Host] in
/-- A byte of a table's block. -/
theorem inBlock {hv : VecHdr} (hc : hv.cap ≠ 0) (hcap : 8 * hv.cap.toNat < 2 ^ 63) {j : Nat}
    (hj : j < 8 * hv.cap.toNat) : InRegions (hv.block 8) (hv.ptr + BitVec.ofNat 64 j) :=
  ⟨(hv.ptr, 8 * hv.cap.toNat), by simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton],
    ProverX64V3Clmul.Runtime.inRange_add (n := 8 * hv.cap.toNat) (by omega) hj⟩

/-- **The run's state, memory changed only off what it tracks**: the live blocks kept, and pages
added at the end of `ps`, each live and zeroed; what the run's state says of the live blocks given
for the new runtime state. -/
theorem Carry.extend (h : GrowPre rt S σ0 h0 len0 m0) {n : Nat} {σ σ' : RtState} {hv : VecHdr}
    {ps ps' : List (BitVec 64)} {d1 d2 : MachineData} (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d1)
    (fr : Frame rt σ0 σ' (Ww S σ0 h0 m0) (Gg σ0 h0 m0) m0 d2)
    (hag : ∀ q, Tracked m0 hv ps q → d2.dmem.get? q = d1.dmem.get? q)
    (hps : ∀ i (hi : i < ps.length), ∃ hi' : i < ps'.length, ps'[i] = ps[i])
    (hlen : ps.length ≤ ps'.length)
    (hnew : ∀ i (hi : i < ps'.length), ps.length ≤ i →
      (ps'[i], pageBytes) ∈ σ'.live ∧ BytesAt d2.dmem ps'[i] (List.replicate pageBytes 0))
    (hlive : ∀ b ∈ σ.live, b ∈ σ'.live)
    (hliveIff : ∀ b, b ∈ σ'.live ↔
      (b ∈ σ0.live ∧ b ∉ h0.block 8) ∨ b ∈ hv.block 8 ∨ b ∈ ps'.map (·, pageBytes))
    (hfresh : ∀ b ∈ σ'.live, b ∉ σ0.live → ∀ i < b.2, FreshB σ0 h0 m0 (b.1 + BitVec.ofNat 64 i))
    (hpf : ∀ i (hi : i < ps'.length), ps.length ≤ i → ∀ j < pageBytes,
      FreshB σ0 h0 m0 (ps'[i] + BitVec.ofNat 64 j))
    (hpne : ∀ i (hi : i < ps'.length), ps.length ≤ i → (ps'[i], pageBytes) ∉ hv.block 8)
    (hown : NotOwned σ' [(reg m0 .rdi, memBytes)])
    (hmemLive : ∀ b ∈ σ'.live, 0 < b.2 → Apart b.1 b.2 (reg m0 .rdi) memBytes) (hnd : ps'.Nodup) :
    Carry rt S σ0 h0 len0 m0 n σ' hv ps' d2 := by
  have hT := h.T'
  have htop := h.top
  have hmnw := h.memNoWrap
  unfold NoWrap memBytes at hmnw
  have hag' : ∀ a (len : Nat) (v : Nat), (∀ i < len, Tracked m0 hv ps (a + BitVec.ofNat 64 i)) →
      WordAt d1.dmem a len v → WordAt d2.dmem a len v := fun a len v ht hw ↦
    WordAt.of_agree hw fun i hi ↦ hag _ (ht i hi)
  have hmem : ∀ o, o + 8 ≤ 24 → ∀ i < 8, Tracked m0 hv ps (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi ↦ .inr (.inl (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverX64V3Clmul.Runtime.inRange_add (by omega) (by omega)))
  refine
    { fr := fr
      saves := fun x hx ↦ hag' _ _ _ (fun i hi ↦ .inl ?_) (c.saves x hx)
      ret := fun j hj ↦ (hag _ (.inl ?_)).trans (c.ret j hj)
      used := hag' _ _ _ (fun i hi ↦ .inr (.inr (.inl
        (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)))) c.used
      hdr := ⟨hag' _ _ _ (fun i hi ↦ .inr (.inl
          (ProverX64V3Clmul.Runtime.inRange_add (by omega) (by omega)))) c.hdr.1,
        hag' _ _ _ (hmem 8 (by decide)) c.hdr.2⟩
      lenW := hag' _ _ _ (hmem 16 (by decide)) c.lenW
      le := c.le
      cap := c.cap
      live := fun b hb ↦ ⟨hlive b (c.live b hb).1, fun i hi ↦ by
        rw [hag _ (.inr (.inr (.inr (.inl ⟨b, hb, ProverX64V3Clmul.Runtime.inRange_add
          (by have := (c.fr.2.2.1.2.2 b (c.live b hb).1).2.2.2.2.2; omega) hi⟩))))]
        exact (c.live b hb).2.1 i hi, (c.live b hb).2.2⟩
      old := fun i hi ↦ ?_
      nle := le_trans c.nle hlen
      ents := fun i hi' hn ↦ ?_
      pages := fun i hi' ↦ ?_
      liveIff := hliveIff
      fresh := hfresh
      pagesFresh := fun i hi' j hj ↦ ?_
      memOwn := hown
      memLive := hmemLive
      blockStack := c.blockStack
      blk := c.blk
      pageNe := fun i hi' ↦ ?_
      nodup := hnd
      form := c.form }
  · have hfr := h.frame
    simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega), KeccakGkr.toNat_sub_of_le (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_of_lt (by rw [hfr]; rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega),
      hfr]
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  · rw [inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega), KeccakGkr.toNat_sub_of_le (by omega),
      toNat_add_of_lt (by omega)]
    omega
  · simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    have hc : hv.cap ≠ 0 := fun hc ↦ by have := c.le; rw [hc] at this; simp at this; omega
    rw [hag _ (.inr (.inr (.inr (.inl (inBlock hc c.cap (by have := c.le; omega))))))]
    exact c.old i (by simpa [NativeRustcX64.bytesOf] using hi)
  · have hn' : n ≤ ps.length := c.nle
    obtain ⟨hi, he⟩ : ∃ hi : i < ps.length, ps'[i] = ps[i] := by
      obtain ⟨hi'', he⟩ := hps i (by omega)
      exact ⟨by omega, he⟩
    rw [he]
    refine hag' _ _ _ (fun j hj ↦ .inr (.inr (.inr (.inl ?_)))) (c.ents i hi hn)
    have hc : hv.cap ≠ 0 := fun hc ↦ by have := c.le; rw [hc] at this; simp at this; omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inBlock hc c.cap (by have := c.le; omega)
  · by_cases hi : i < ps.length
    · obtain ⟨hi'', he⟩ := hps i hi
      rw [he]
      exact ⟨hlive _ (c.pages i hi).1, fun j hj ↦
        (hag _ (.inr (.inr (.inr (.inr ⟨i, hi, ProverX64V3Clmul.Runtime.inRange_add (by
          unfold pageBytes; omega) (by simpa using hj)⟩))))).trans ((c.pages i hi).2 j hj)⟩
    · exact hnew i hi' (by omega)
  · by_cases hi : i < ps.length
    · obtain ⟨hi'', he⟩ := hps i hi
      rw [he]
      exact c.pagesFresh i hi j hj
    · exact hpf i hi' (by omega) j hj
  · by_cases hi : i < ps.length
    · obtain ⟨hi'', he⟩ := hps i hi
      rw [he]
      exact c.pageNe i hi
    · exact hpne i hi' (by omega)

/-- A byte of a block handed out during the run is off the entry's stack. -/
theorem GrowPre.fresh_off (h : GrowPre rt S σ0 h0 len0 m0) {q : BitVec 64}
    (hq : FreshB σ0 h0 m0 q) : ¬ scratchRet m0 (S + growFrame) q :=
  h.gg_off (hq.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h)))
    fun h ↦ .inr (.inl h))

/-- **The `Mem`'s bytes are data memory** in the run's state. -/
theorem Carry.mem_mapped (h : GrowPre rt S σ0 h0 len0 m0) {n : Nat} {σ : RtState} {hv : VecHdr}
    {ps : List (BitVec 64)} {d : MachineData} (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {q : BitVec 64}
    (hq : InRange (reg m0 .rdi) memBytes q) : (d.dmem.get? q).isSome := by
  by_cases hh : InRange (reg m0 .rdi) 24 q
  · exact c.hdr_mapped hh
  have hm : (m0.dmem.get? q).isSome := by
    have hq' := hq
    unfold InRange at hq'
    have := h.mem _ hq'
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  have ho := h.memOwn q ⟨_, List.mem_singleton_self _, hq⟩
  refine c.fr.kept_at hm ho ?_
  rintro (h' | ⟨b, hb, h'⟩ | h' | h')
  · exact hh (Nat.lt_of_lt_of_le h' (by decide))
  · have hap := h.memLive b (h.live b hb).1 (pos_of_inRange h')
    rw [inRange_iff (h.live b hb).2.2] at h'
    rw [inRange_iff h.memNoWrap] at hq
    unfold Apart at hap
    omega
  · exact ho h'
  · exact not_isNone_of_isSome hm h'

/-- The entry's stack is data memory in the run's state, and the runtime does not own it. -/
theorem Carry.stack_ok (h : GrowPre rt S σ0 h0 len0 m0) {n : Nat} {σ : RtState} {hv : VecHdr}
    {ps : List (BitVec 64)} {d : MachineData} (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) {q : BitVec 64}
    (hq : scratchRet m0 (S + growFrame) q) : ¬ σ.own q ∧ (d.dmem.get? q).isSome := by
  refine ⟨fun ho ↦ ?_, c.fr.kept_at (h.stack_mapped hq) (h.rt.2.2.2.1 q hq) fun hg ↦ h.gg_off hg hq⟩
  rcases c.fr.2.2.2.2.1 q ho with h' | h' | h'
  · exact h.rt.2.2.2.1 q hq h'
  · exact not_isNone_of_isSome (h.stack_mapped hq) h'
  · exact h.gg_off h' hq

/-- **The function's stack and the `Mem` are data memory**: what the walks need of their environments. -/
@[expose] def Locals (S : Nat) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ q, InRange (reg m0 .rdi) memBytes q ∨ scratchRet m0 (S + growFrame) q → (d.get? q).isSome

theorem Carry.locals (h : GrowPre rt S σ0 h0 len0 m0) {n : Nat} {σ : RtState} {hv : VecHdr}
    {ps : List (BitVec 64)} {d : MachineData} (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d) :
    Locals S m0 d.dmem := fun _ hq ↦ hq.elim (c.mem_mapped h) fun hq ↦ (c.stack_ok h hq).2

/-- **A tracked byte at a call**, RSP at the frame's base: the runtime does not own it, it is data
memory, and it is off the call's stack. -/
theorem Carry.tracked_off (h : GrowPre rt S σ0 h0 len0 m0) {n : Nat} {σ : RtState} {hv : VecHdr}
    {ps : List (BitVec 64)} {d : MachineData} (c : Carry rt S σ0 h0 len0 m0 n σ hv ps d)
    {d1 : MachineData} (hr : rspOf d1 = stackBelow m0 growFrame) {q : BitVec 64}
    (hq : Tracked m0 hv ps q) :
    ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧ ¬ scratchRet d1 S q := by
  have hT := h.T'
  have htop := h.top
  have hfr := h.frame
  have hr' : (rspOf d1).toNat = (rspOf m0).toNat - 48 := by rw [hr, hfr]
  have hmnw := h.memNoWrap
  have hms := h.memStack
  unfold NoWrap memBytes at hmnw
  unfold Apart at hms
  rw [KeccakGkr.toNat_sub_of_le h.T] at hms
  -- Off the calls' stack: a byte of the entry's stack above the frame's base, or off the entry's.
  have hoff : ∀ q, (¬ scratchRet m0 (S + growFrame) q ∨ (rspOf m0).toNat - 40 ≤ q.toNat) →
      ¬ scratchRet d1 S q := fun q hq hs ↦ by
    have h0 := h.scratchRet_sub hr hs
    rw [scratchRet_iff (by omega) (by omega), hr'] at hs
    rcases hq with hq | hq
    · exact hq h0
    · omega
  have hmem : ∀ q, InRange (reg m0 .rdi) memBytes q → ¬ σ.own q ∧ (d.dmem.get? q).isSome ∧
      ¬ scratchRet d1 S q := fun q hq ↦ by
    refine ⟨c.memOwn q ⟨_, List.mem_singleton_self _, hq⟩, c.mem_mapped h hq, hoff q (.inl fun hs ↦ ?_)⟩
    · rw [scratchRet_iff h.T htop] at hs
      rw [inRange_iff (by unfold memBytes; omega)] at hq
      unfold memBytes growFrame at *
      omega
  have hlive : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ σ.own q ∧ (d.dmem.get? q).isSome := by
    intro b hb q hq
    have hq' := hq
    unfold InRange at hq'
    have hm := (c.fr.2.2.1.2.2 b hb).1 _ hq'
    have ho := c.fr.2.2.1.1 b hb _ hq'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hm ho
    exact ⟨ho, hm⟩
  rcases hq with hq | hq | hq | ⟨b, hb, hq⟩ | ⟨i, hi, hq⟩
  · -- The pushes and the return address.
    have hin : scratchRet m0 (S + growFrame) q := by
      rw [inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega), KeccakGkr.toNat_sub_of_le (by omega)] at hq
      rw [scratchRet_iff h.T htop]
      unfold growFrame
      omega
    refine ⟨(c.stack_ok h hin).1, (c.stack_ok h hin).2, hoff q (.inr ?_)⟩
    · rw [inRange_iff (by rw [KeccakGkr.toNat_sub_of_le (by omega)]; omega), KeccakGkr.toNat_sub_of_le (by omega)] at hq
      omega
  · exact hmem q (by
      rw [inRange_iff (by omega)] at hq
      rw [inRange_iff (by unfold memBytes; omega)]
      unfold memBytes
      omega)
  · exact hmem q (by
      rw [inRange_iff (by rw [show (736#64 : BitVec 64) = BitVec.ofNat 64 736 from rfl,
        toNat_add_of_lt (by omega)]; omega), show (736#64 : BitVec 64) = BitVec.ofNat 64 736 from rfl,
        toNat_add_of_lt (by omega)] at hq
      rw [inRange_iff (by unfold memBytes; omega)]
      unfold memBytes
      omega)
  · obtain ⟨ho, hm⟩ := hlive b (c.live b hb).1 q hq
    refine ⟨ho, hm, hoff q (.inl fun hs ↦ ?_)⟩
    have hbs := c.blockStack b hb
    have hnw := (c.live b hb).2.2
    unfold Apart at hbs
    unfold NoWrap at hnw
    rw [KeccakGkr.toNat_sub_of_le h.T] at hbs
    rw [inRange_iff hnw] at hq
    rw [scratchRet_iff h.T htop] at hs
    omega
  · obtain ⟨ho, hm⟩ := hlive _ (c.pages i hi).1 q hq
    refine ⟨ho, hm, hoff q (.inl ?_)⟩
    have hq' := hq
    unfold InRange at hq'
    have := c.pagesFresh i hi _ hq'
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    exact h.fresh_off this

end

end ProverX64V3Clmul.Execute.Grow
