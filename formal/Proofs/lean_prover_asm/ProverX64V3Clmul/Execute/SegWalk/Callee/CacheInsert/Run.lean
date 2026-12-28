module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Write
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RunIn

/-!
# The cache's insert (x86-64): the state along the run

`Sta`: the runtime and the block (`Mid`) and the table (`Tbl`) at a state. `Frm`: the frame's saved words and
return address. `Regs`: the body's registers. `PoolOk`: what the entry gives of a constant pool.

- `Sta.frame`: writes in the frame keep them; `Sta.regs`: what the table reads is off the frame and the header.
- `Sta.put`: the exponent's write.
- `PoolOk.get`, `PoolOk.off`: a pool's bytes kept, off the block.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hash (blkOf BlkN blkN_of block_ne enc16)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.Links (setVal)

@[expose] public section

/-- The frame of a call entered at `m0`. -/
def frm (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 48

/-- **The runtime, the block and the table at `m`**, entered at `m0` with `S` bytes for the callee. -/
structure Sta [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (ctrl0 : BitVec 64) (mask0 : Nat)
    (m0 : MachineData) (key : UInt64) (mp : UInt64 → Option UInt32) (σ : RtState) (ctrl : BitVec 64) (g : CT)
    (gm : UInt64 → Option (Vector UInt8 8)) (m : MachineData) : Prop where
  mid : Mid rt (S + 48) σ0 ctrl0 mask0 m0 σ ctrl g.mask m
  tbl : Tbl (reg m0 .rdi) ctrl key mp g gm m.dmem

/-- **The frame**: the saved registers' words, the entry's return address. -/
def Frm (m0 : MachineData) (d : DataMem) : Prop :=
  (∀ q ∈ saves, WordAt d (frm m0 + BitVec.ofNat 64 q.1) 8 (reg m0 q.2).toNat) ∧
    ∀ i < 8, d.get? (frm m0 + BitVec.ofNat 64 (48 + i)) = m0.dmem.get? (frm m0 + BitVec.ofNat 64 (48 + i))

/-- **The body's registers.** -/
structure Regs (m0 : MachineData) (key : UInt64) (m : MachineData) : Prop where
  rsp : rspOf m = frm m0 + 8#64
  rdi : reg m .rdi = reg m0 .rdi
  rbx : reg m .rbx = UnOp.apply .trunc .W32 (reg m0 .rdx)
  r12 : (reg m .r12).toNat = ProverX64V3Clmul.Hash.hash64 key
  r14 : reg m .r14 = key.toBitVec
  rbp : reg m .rbp = reg m0 .rbp
  df : m.df = false

/-- **A constant pool at the entry**: its 16 bytes, off the header, the stack, the table and the runtime. -/
structure PoolOk (n : Nat) (σ0 : RtState) (ctrl0 : BitVec 64) (mask0 : Nat) (m0 : MachineData) (b : BitVec 64)
    (bs : List UInt8) : Prop where
  len : bs.length = 16
  bytes : BytesAt m0.dmem b bs
  align : b.toNat % 16 = 0
  nw : NoWrap b 16
  hdr : Apart (reg m0 .rdi) 32 b 16
  stk : Apart (stackRegion m0 n).1 (stackRegion m0 n).2 b 16
  blk : ∀ r ∈ regions 16 ctrl0 mask0, Apart r.1 r.2 b 16
  own : ∀ i < 16, ¬σ0.own (b + BitVec.ofNat 64 i)

end

public section

variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64} {mask0 : Nat}
  {m0 m m' : MachineData} {key : UInt64} {mp : UInt64 → Option UInt32} {g : CT}
  {gm : UInt64 → Option (Vector UInt8 8)}

/-! ## The frame -/

/-- The frame's numbers. -/
theorem Amb.nums (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) : (frm m0).toNat + 48 = (rspOf m0).toNat ∧
    S ≤ (frm m0).toNat ∧ (frm m0).toNat + 56 ≤ 2 ^ 64 ∧
    (rspOf m0 - BitVec.ofNat 64 (S + 48)).toNat + (S + 48) = (rspOf m0).toNat := by
  obtain ⟨h1, h2, -⟩ := A.rt0.1
  have e := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have e' := ProverAsm.Runtime.X64.FinishGrow.rsp_sub (x := rspOf m0) h1
  unfold frm
  omega

/-- The frame's bytes are the call's stack; those below the return address its scratch. -/
theorem Amb.frame_ret (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) {p : BitVec 64} (h : InRange (frm m0) 56 p) :
    scratchRet m0 (S + 48) p := by
  obtain ⟨h1, h2, h3, h4⟩ := A.nums
  unfold scratchRet
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

theorem Amb.frame_scr (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) {p : BitVec 64} (h : InRange (frm m0) 48 p) :
    scratch m0 (S + 48) p := by
  obtain ⟨h1, h2, h3, h4⟩ := A.nums
  unfold scratch
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- The frame and the header, regions of the walks. -/
theorem Amb.base (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) (hk : Kept m0.dmem m.dmem) :
    CBase (frm m0) (reg m0 .rdi) m.dmem := by
  have hin : ∀ i < 56, InRange (frm m0) 56 (frm m0 + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Hints.inRange_off0 hi
  have hn := (disj_facts A.disj).1
  exact ⟨fun i hi ↦ hk _ (A.stk (A.frame_ret (hin i hi))).1, A.nums.2.2.1, fun i hi ↦ hk _ (A.hdr i hi), hn,
    ProverX64V3Clmul.Shim.Callees.apart_of_disj hn (by decide) (by decide) fun i hi ↦
      (A.stk (A.frame_ret (hin i hi))).2.2.1⟩

omit [Host] in
/-- A frame kept by writes off it. -/
theorem Frm.frame {d d' : DataMem} (h : Frm m0 d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ i, 8 ≤ i → i < 56 → ¬W (frm m0 + BitVec.ofNat 64 i)) : Frm m0 d' := by
  refine ⟨fun q hq ↦ (h.1 q hq).of_agree fun i hi ↦ ?_, fun i hi ↦ (hs _ (hW _ (by omega) (by omega))).trans (h.2 i hi)⟩
  have hq8 : 8 ≤ q.1 ∧ q.1 ≤ 40 := by
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
  rw [addr_add]
  exact hs _ (hW _ (by omega) (by omega))

/-! ## The table -/

theorem Sta.maskLt (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m) : g.mask < 2 ^ 64 := h.tbl.maskLt

/-- **What the table reads is off the frame and the header.** -/
theorem Sta.regs (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m) :
    ∀ r ∈ regions 16 ctrl g.mask, COff (frm m0) (reg m0 .rdi) m.dmem r.1 r.2 := fun r hr ↦ by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := disj_facts h.mid.disj
  obtain ⟨h1, h2, h3, h4⟩ := A.nums
  refine ⟨?_, d3 r hr, ?_, d5 r hr⟩
  · by_cases h0 : g.mask = 0
    · unfold regions at hr
      rw [ite_eq_left h0] at hr
      obtain rfl := List.mem_singleton.1 hr
      intro i hi
      have hi' : i < 16 := hi
      rw [h.tbl.tab.ctrlBytes i (by show i < g.mask + 16; omega)]
      rfl
    · unfold regions at hr
      rw [ite_eq_right h0] at hr
      exact (h.mid.blk r hr).2.1
  · have := d6 r hr
    simp only [stackRegion] at this
    unfold Apart at this ⊢
    omega

theorem Sta.blkN (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m) (h0 : g.mask ≠ 0) : BlkN 16 ctrl g.mask := by
  have := (disj_facts h.mid.disj).2.2.1 (blkOf 16 ctrl g.mask) (by rw [regions_ne h0]; exact List.mem_singleton_self _)
  exact blkN_of (by decide) this

/-- The bytes the table reads are in its regions. -/
theorem Sta.ctrl_in (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m) {j : Nat} (hj : j < g.mask + 16) :
    InRegions (regions 16 ctrl g.mask) (ctrl + BitVec.ofNat 64 j) := by
  by_cases h0 : g.mask = 0
  · refine ⟨(ctrl, 16), by unfold regions; rw [ite_eq_left h0]; exact List.mem_singleton_self _, ?_⟩
    exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
  · exact ⟨_, by rw [regions_ne h0]; exact List.mem_singleton_self _, (h.blkN h0).in_ctrl (by omega)⟩

theorem Sta.full_ne (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m) {i : Nat} (hi : i ≤ g.mask)
    (hf : g.Full i) : g.mask ≠ 0 := fun h0 ↦ by
  have := (h.tbl.rep.empty h0).2.2 i (by omega)
  unfold RawTable.Full at hf
  rw [this] at hf
  exact absurd hf (by decide)

/-- **Writes in the frame keep the state.** -/
theorem Sta.frame (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m)
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem (InRange (frm m0) 48)) :
    Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m' := by
  have hb := A.base (m := m0) fun _ h ↦ h
  have hf : ∀ {p}, InRange (frm m0) 48 p → InRange (frm m0) 56 p := fun h ↦ Nat.lt_of_lt_of_le h (by decide)
  have hh : ∀ i < 32, m'.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs _ fun h' ↦ not_inRange_of_apart' hb.frameNw hb.hdrNw hb.apart (hf h')
      (ProverX64V3Clmul.Hints.inRange_off0 hi)
  have hr : ∀ {p}, InRegions (regions 16 ctrl g.mask) p → m'.dmem.get? p = m.dmem.get? p := fun ⟨r, hr, hp⟩ ↦
    hs _ fun h' ↦ not_inRange_of_apart' hb.frameNw (h.regs A r hr).2.1 (h.regs A r hr).2.2.1 (hf h') hp
  have hw : ∀ {o n v}, o + n ≤ 32 → WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 o) n v →
      WordAt m'.dmem (reg m0 .rdi + BitVec.ofNat 64 o) n v := fun ho hw ↦
    hw.of_agree fun i hi ↦ by rw [addr_add]; exact hh _ (by omega)
  have T := h.tbl.tab
  refine ⟨h.mid.write A hk hs fun p hp ↦ .inl (A.frame_scr hp), ⟨⟨?_, hw (o := 8) (by decide) T.mask,
    hw (o := 16) (by decide) T.growth, hw (o := 24) (by decide) T.items, T.align,
    fun j hj ↦ (hr (h.ctrl_in hj)).trans (T.ctrlBytes j hj), fun i hi hfi j hj ↦ ?_⟩, h.tbl.rep, h.tbl.rel⟩⟩
  · have := T.ptr
    rw [← BitVec.add_zero (reg m0 .rdi)] at this ⊢
    exact hw (o := 0) (by decide) this
  · have h0 := h.full_ne hi hfi
    rw [hr ⟨_, by rw [regions_ne h0]; exact List.mem_singleton_self _,
      (h.blkN h0).in_bk hi (by rw [enc16_len] at hj; exact hj)⟩]
    exact T.elems i hi hfi j hj

/-- The block is off the frame. -/
theorem Sta.blk_off (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m)
    (h0 : g.mask ≠ 0) {p : BitVec 64} (hp : InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 p) :
    ¬InRange (frm m0) 56 p ∧ ¬InRange (reg m0 .rdi) 32 p := by
  have hc := h.regs A (blkOf 16 ctrl g.mask) (by rw [regions_ne h0]; exact List.mem_singleton_self _)
  have hb := A.base (m := m0) fun _ h ↦ h
  exact ⟨fun h' ↦ not_inRange_of_apart' hb.frameNw hc.2.1 hc.2.2.1 h' hp,
    fun h' ↦ not_inRange_of_apart' hb.hdrNw hc.2.1 hc.2.2.2 h' hp⟩

/-- **The state after the slot's writes.** -/
theorem Sta.wrote (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) (h : Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m)
    (h0 : g.mask ≠ 0) {I : Nat} (w : Wrote (reg m0 .rdi) ctrl g key I m.dmem m'.dmem) (hno : gm key = none)
    (hs : g.findInsertSlot (ProverX64V3Clmul.Hash.hash64 key) = some I) (hgr : 0 < g.growth) (hF : Frm m0 m.dmem) :
    (∃ g' gm', Sta rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g' gm' m' ∧ g'.mask = g.mask ∧ g'.Full I ∧ g'.key I = key) ∧
      Frm m0 m'.dmem := by
  obtain ⟨hI, hnf, -⟩ := h.tbl.rep.findInsertSlot_spec hs
  have hN := h.blkN h0
  obtain ⟨hM1, hM2⟩ := ProverX64V3Clmul.Execute.SegWalk.Callee.Over.mirror_le g I
  have hb := A.base (m := m0) fun _ h ↦ h
  let W : BitVec 64 → Prop := fun p ↦ InRange (reg m0 .rdi) 32 p ∨
    InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 p
  have hso : SameOutside m.dmem m'.dmem W := fun p hp ↦ by
    simp only [W, not_or] at hp
    refine w.other p (fun h' ↦ hp.1 (ProverX64V3Clmul.Execute.SegWalk.Callee.Over.inRange_part (o := 16) hb.hdrNw
      (by decide) h')) (fun h' ↦ ?_) (fun h' ↦ hp.2 (h' ▸ hN.in_ctrl (by omega)))
      (fun h' ↦ hp.2 (h' ▸ hN.in_ctrl (by omega)))
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off h'
    exact hp.2 (hN.in_bk hI hi)
  refine ⟨⟨g.setSlot I key (last8 m'.dmem ctrl I) (h2 (ProverX64V3Clmul.Hash.hash64 key)),
    fun k ↦ if k = key then some (last8 m'.dmem ctrl I) else gm k, ⟨h.mid.write A w.kept hso fun p hp ↦ ?_, w.tbl h.tbl hno hs hgr hN hb.hdrNw fun p hp hp' ↦
    (h.blk_off A h0 hp').2 hp⟩, rfl, ?_, ?_⟩, hF.frame hso fun i h8 hi hp ↦ ?_⟩
  · rcases hp with hp | hp
    · exact .inr (.inl hp)
    · exact .inr (.inr ⟨_, by
        show _ ∈ block 16 ctrl g.mask
        rw [block_ne (by decide) h0]; exact List.mem_singleton_self _, hp⟩)
  · show (if I = I ∨ _ then _ else _ : UInt8).toNat < 0x80
    rw [ite_eq_left (.inl rfl)]
    exact ProverAsm.Runtime.HashTable.RawTable.h2_lt (ProverX64V3Clmul.Hash.hash64_lt _)
  · show (if I = I then key else _) = key
    rw [ite_eq_left rfl]
  · have hin : InRange (frm m0) 56 (frm m0 + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off0 hi
    rcases hp with hp | hp
    · exact not_inRange_of_apart' hb.frameNw hb.hdrNw hb.apart hin hp
    · exact (h.blk_off A h0 hp).1 hin

/-- **The state after the exponent's write**, at the key's bucket `I`, to `TablePost`. -/
theorem Sta.put {t0 : RawTable UInt64 UInt32} {v : UInt32} (A : Amb rt (S + 48) σ0 ctrl0 t0.mask m0)
    (h : Sta rt S σ0 ctrl0 t0.mask m0 key mp σ ctrl g gm m) {I : Nat} (hI : I ≤ g.mask) (hf : g.Full I)
    (hkI : g.key I = key) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 4))
    (hv : ∀ j < 4, m'.dmem.get? (bucketAt ctrl 16 I + BitVec.ofNat 64 (8 + j)) = some (UInt8.ofNat (v.toNat / 256 ^ j)))
    (hdf : m'.df = false) (hsv : ∀ r, calleeSaved r = true → reg m' r = reg m0 r) :
    TablePost 16 (bytesE enc64) foldHash64 0 rt (S + 48) σ0 ctrl0 t0 (fun k ↦ if k = key then some v else mp k) m0 m' ∧
      HoleKept m0 m' := by
  have h0 := h.full_ne hI hf
  have hN := h.blkN h0
  have hs8 : SameOutside m.dmem m'.dmem (InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 8) := fun p hp ↦
    hs p fun h' ↦ hp (Nat.lt_of_lt_of_le h' (by decide))
  have hin : ∀ {p}, InRange (bucketAt ctrl 16 I + BitVec.ofNat 64 8) 8 p →
      InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 p := fun {p} hp ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Hash.inRange_off hp
    rw [addr_add]
    exact hN.in_bk hI (by omega)
  obtain ⟨hT, hR⟩ := h.tbl.put hN hI hf hkI (fun i hi h' ↦ (h.blk_off A h0 (hin h')).2
    (ProverX64V3Clmul.Hints.inRange_off0 hi)) hs8 hk
  have hx : lo (last8 m'.dmem ctrl I) = v := lo_eq fun j hj ↦ by
    rw [last8_get _ ctrl I (by omega), hv j hj, Option.getD_some]
  obtain ⟨hT', hR'⟩ := entries_to (mp' := fun k ↦ if k = key then some v else mp k) hT hR fun k ↦ by
    by_cases hkk : k = key
    · simp only [hkk, ↓reduceIte, Option.map_some, hx]
    · simp only [hkk, ↓reduceIte]
      exact h.tbl.rel k hkk
  have hM : Mid rt (S + 48) σ0 ctrl0 t0.mask m0 σ ctrl g.mask m' := h.mid.write A hk hs8 fun p hp ↦
    .inr (.inr ⟨_, by rw [block_ne (by decide) h0]; exact List.mem_singleton_self _, hin hp⟩)
  exact Mid.post (t' := ProverX64V3Clmul.Execute.Links.withVal (setVal g I (last8 m'.dmem ctrl I)) fun i ↦
    lo ((setVal g I (last8 m'.dmem ctrl I)).val i)) hM hsv hdf hT' hR'

/-! ## The run's bytes -/

/-- **The frame and the header are the run's.** -/
theorem Amb.use {E : RunCfg} (hE : E.Ok) (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0) {mask : Nat}
    (hU : TableIn E σ0 (S + 48) 16 cachePools ctrl0 mask m0) : Frd E (frm m0) (reg m0 .rdi) :=
  fun d ↦ ⟨fun q hq ↦ hE.stk d q (hU.stk q (A.frame_ret hq)), fun q hq ↦ hU.hdr d q hq⟩

/-- **The table's block is the run's**: live, and nothing that the call may write is frozen. -/
theorem Mid.blkAcc {E : RunCfg} (hE : E.Ok) {n mask : Nat} (hT : Thaw E σ0 n m0 fun q ↦ InRange (reg m0 .rdi) 32 q ∨ InRegions (block 16 ctrl0 mask0) q)
    (M : Mid E.rt n σ0 ctrl0 mask0 m0 σ ctrl mask m) {q : BitVec 64} (hq : InRegions (block 16 ctrl mask) q) : E.Rd m.dmem q ∧ E.Wr m.dmem q := by
  obtain ⟨b, hb, hin⟩ := hq
  refine (hE.live σ m.dmem M.inv M.la q ⟨b, (M.blk b hb).1, hin⟩).imp_right fun h ↦ h (hT _ M.out q ?_)
  rcases M.src ⟨b, hb, hin⟩ with h | h | h
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl (.inr h)))

/-- **The table's block is the run's**, live. -/
theorem Sta.blkAcc {E : RunCfg} (hE : E.Ok) (hT : TableIn E σ0 (S + 48) 16 cachePools ctrl0 mask0 m0)
    (h : Sta E.rt S σ0 ctrl0 mask0 m0 key mp σ ctrl g gm m) (h0 : g.mask ≠ 0) {q : BitVec 64} (hq : InRange (blkOf 16 ctrl g.mask).1 (blkOf 16 ctrl g.mask).2 q) : E.Rd m.dmem q ∧ E.Wr m.dmem q :=
  h.mid.blkAcc hE hT.thaw ⟨_, by rw [block_ne (by decide) h0]; exact List.mem_singleton_self _, hq⟩

/-! ## The pools -/

variable {b : BitVec 64} {bs : List UInt8} {mask : Nat} {n : Nat}

omit [Host] in
theorem PoolOk.mapped (P : PoolOk n σ0 ctrl0 mask0 m0 b bs) : Mapped m0.dmem b 16 := fun i hi ↦ by
  rw [P.bytes i (by rw [P.len]; exact hi)]; rfl

/-- A pool's byte is off the old block. -/
theorem PoolOk.off0 (P : PoolOk n σ0 ctrl0 mask0 m0 b bs) (A : Amb rt n σ0 ctrl0 mask0 m0) {i : Nat} (hi : i < 16) :
    ¬InRegions (block 16 ctrl0 mask0) (b + BitVec.ofNat 64 i) := fun ⟨r, hr, h⟩ ↦
  not_inRange_of_apart' ((disj_facts A.disj).2.2.1 r (block_regions hr)) P.nw (P.blk r (block_regions hr)) h
    (ProverX64V3Clmul.Hints.inRange_off0 hi)

/-- **A pool's bytes are the entry's.** -/
theorem PoolOk.get (P : PoolOk n σ0 ctrl0 mask0 m0 b bs) (A : Amb rt n σ0 ctrl0 mask0 m0)
    (M : Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m) {i : Nat} (hi : i < 16) :
    m.dmem.get? (b + BitVec.ofNat 64 i) = m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  have hp : InRange b 16 (b + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off0 hi
  obtain ⟨d1, d2, -⟩ := disj_facts A.disj
  refine M.out _ ?_
  rintro (h | h | (h | h) | h)
  · exact P.own i hi h
  · exact not_inRange_of_apart' d2 P.nw P.stk (scr_ret h) hp
  · exact not_inRange_of_apart' d1 P.nw P.hdr h hp
  · exact P.off0 A hi h
  · have := P.mapped i hi
    rw [Option.isNone_iff_eq_none.1 h] at this
    cases this

theorem PoolOk.bytes' (P : PoolOk n σ0 ctrl0 mask0 m0 b bs) (A : Amb rt n σ0 ctrl0 mask0 m0)
    (M : Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m) : BytesAt m.dmem b bs := fun i hi ↦
  (P.get A M (P.len ▸ hi)).trans (P.bytes i hi)

/-- **A pool is off the block.** -/
theorem PoolOk.off (P : PoolOk n σ0 ctrl0 mask0 m0 b bs) (A : Amb rt n σ0 ctrl0 mask0 m0)
    (M : Mid rt n σ0 ctrl0 mask0 m0 σ ctrl mask m) (h0 : mask ≠ 0) :
    Apart b 16 (blkOf 16 ctrl mask).1 (blkOf 16 ctrl mask).2 := by
  have hbn := (disj_facts M.disj).2.2.1 (blkOf 16 ctrl mask) (by rw [regions_ne h0]; exact List.mem_singleton_self _)
  exact ProverX64V3Clmul.Shim.Callees.apart_of_disj hbn (by decide) (by unfold blkOf; simp only; omega) fun i hi h ↦
    M.off (P.mapped i hi) (P.own i hi) (P.off0 A hi)
      ⟨_, by rw [block_ne (by decide) h0]; exact List.mem_singleton_self _, h⟩

/-- A pool as a region of the walks. -/
theorem PoolOk.coff (P : PoolOk (S + 48) σ0 ctrl0 mask0 m0 b bs) (A : Amb rt (S + 48) σ0 ctrl0 mask0 m0)
    (hk : Kept m0.dmem m.dmem) : COff (frm m0) (reg m0 .rdi) m.dmem b 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := A.nums
  refine ⟨fun i hi ↦ hk _ (P.mapped i hi), P.nw, ?_, P.hdr⟩
  have := P.stk
  simp only [stackRegion] at this
  unfold Apart at this ⊢
  omega

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
