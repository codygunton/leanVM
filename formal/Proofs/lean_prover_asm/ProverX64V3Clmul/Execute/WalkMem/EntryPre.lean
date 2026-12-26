module

public import ProverX64V3Clmul.Execute.WalkMem.Head
public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt

/-!
# `walk::<Mem>`'s prologue: the loop's state from the precondition (x86-64)

The prologue (`wEntry`, `EntryWalks.lean`) writes only the frame and the `Run`. From
`WalkMemPre` and the words it writes there, the loop's state at its head:

- `entryCtx`, `entryLS`: the call and the loop's state at the entry;
- the entry's stack (`StackOk` for `S + walkFrame` bytes): the frame and the callees' stack lie in
  it (`frame_scratch`, `callee_scratch`, `apart_frame`, `apart_callee`);
- `EOff`: neither the entry's stack nor the `Run`; what the loop reads besides them is `EOff`
  (`WalkMemPre.reads_off`, `table_off`, `ro_off`, `const_off`, `vtable_off`, `mem_off`, `la_off`,
  `bl_off`);
- `held_entry`, `on_entry`, `acc_entry`: `Held`, `On`, `Acc` at a machine whose memory differs
  from the entry's only in the frame and the `Run`, given the frame's new words (`fp`,
  `next_free`, the `RowSet` copied to `R + 1488`) and the `Run`'s placeholders.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Run Plan)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (RunAt runBytes walkResBytes linkBucket)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff)

@[expose] public section

/-- **The call at the entry `m`**, the plan's layout `ph`. -/
def entryCtx (K : MemWalkKit) (rt : Runtime) (S : Nat) (m : MachineData) (plan : Plan)
    (prog : LeanIsaProgram) (ph : PlanHdr) (stop : ProverAsm.Model.Execute.Stop) : Ctx :=
  ⟨K, rt, S, m, plan, prog, ph, stop, none⟩

/-- **The loop's state at the entry**: the runtime's, the model's and the objects' headers
(`ObjsAt`'s). -/
def entryLS (σ : RtState) (x : Mem GPow × Run × Array LeanVM.Semantics.KeccakState)
    (es : List ProverAsm.Model.Trace.Emit) (tb : Option GPowHdr) (hm : MemHdrs) (hs : VecHdr)
    (ent : Nat → BitVec 64 × Nat) (hc : VecHdr) (pcs : Nat) (rh : List RowsHdr) (hk : VecHdr) :
    LS :=
  ⟨σ, x.1, x.2.1, x.2.2, es, hm, tb, hs, ent, hc, pcs, rh, hk⟩

/-- The regions the walk writes, at its entry `m` (`WalkW`'s). -/
abbrev wRegs (m : MachineData) (bl : List Region) : List Region :=
  [(reg m .rdi, walkResBytes), (reg m .rdx, memBytes), (reg m .rcx, runBytes), (reg m .r8, 24)] ++ bl

/-- **Off the entry's stack and the `Run`**: what the prologue does not write. -/
def EOff (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  ¬ scratchRet m (S + walkFrame) p ∧ ¬ InRange (reg m .rcx) runBytes p

end

/-! ## Ranges -/

public section

theorem frame_nat {r q S : Nat} (h0 : S + 2688 ≤ r) (h1 : r - 2688 ≤ q) (h2 : q < r - 2688 + 2696) :
    r - (S + 2688) ≤ q ∧ q < r + 8 := by omega

theorem apart_in {a b b' : BitVec 64} {n k k' : Nat} (h : Apart a n b k)
    (h1 : b.toNat ≤ b'.toNat) (h2 : b'.toNat + k' ≤ b.toNat + k) : Apart a n b' k' := by
  unfold Apart at *; omega

/-- **Two ranges whose bytes are told apart by `A` are apart.** -/
theorem apart_of_sep {a b : BitVec 64} {n k : Nat} {A : BitVec 64 → Prop} (ha : NoWrap a n)
    (hb : NoWrap b k) (hn : 0 < n) (hk : 0 < k) (hA : ∀ q, InRange a n q → A q)
    (hB : ∀ q, InRange b k q → ¬ A q) : Apart a n b k :=
  apart_of_forall ha hb hn hk fun _ hj hin ↦ hB _ hin (hA _ (inRange_off0 hj))

end

/-! ## The entry's stack -/

public section
variable [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} {σ : RtState} {plan : Plan}
  {prog : LeanIsaProgram} {x : Mem GPow × Run × Array LeanVM.Semantics.KeccakState}
  {es : List ProverAsm.Model.Trace.Emit} {stop : ProverAsm.Model.Execute.Stop} {bl : List Region} {tb : Option GPowHdr}
  {m : MachineData} {ph : PlanHdr}

local notation "cE" => entryCtx K rt S m plan prog ph stop

omit [Host] in
theorem wRegs_res : (reg m .rdi, walkResBytes) ∈ wRegs m bl :=
  List.mem_append_left _ List.mem_cons_self

omit [Host] in
theorem wRegs_mem : (reg m .rdx, memBytes) ∈ wRegs m bl :=
  List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

omit [Host] in
theorem wRegs_run : (reg m .rcx, runBytes) ∈ wRegs m bl :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

omit [Host] in
theorem wRegs_la : (reg m .r8, 24) ∈ wRegs m bl :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

omit [Host] in
theorem run_walkW {p : BitVec 64} (hp : InRange (reg m .rcx) runBytes p) : WalkW m bl p :=
  ⟨_, wRegs_run, hp⟩

namespace WalkMemPre

variable (P : WalkMemPre K rt S σ plan prog x es stop bl tb m)
include P

theorem stackN : S + 2688 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 :=
  ⟨P.rt.1.1, P.rt.1.2.1⟩

theorem R_toNat : (cE).R.toNat = (rspOf m).toNat - 2680 := by
  show (rspOf m - BitVec.ofNat 64 2680).toNat = _
  exact toNat_sub_of_le (by have := P.stackN; omega)

theorem frame_toNat : ((cE).R - 8#64).toNat = (rspOf m).toNat - 2688 := by
  have := P.stackN
  rw [toNat_sub_of_le (S := 8) (by rw [P.R_toNat]; omega), P.R_toNat]
  omega

theorem callee_toNat : ((cE).R - BitVec.ofNat 64 (S + 8)).toNat = (rspOf m).toNat - 2688 - S := by
  have := P.stackN
  rw [toNat_sub_of_le (by rw [P.R_toNat]; omega), P.R_toNat]
  omega

theorem stack_toNat : (rspOf m - BitVec.ofNat 64 (S + walkFrame)).toNat =
    (rspOf m).toNat - (S + 2688) :=
  toNat_sub_of_le P.stackN.1

theorem frame_noWrap : NoWrap ((cE).R - 8#64) frameBytes := by
  unfold NoWrap; rw [P.frame_toNat]; have := P.stackN; simp only [frameBytes, walkFrame]; omega

theorem stack_noWrap : NoWrap (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) := by
  unfold NoWrap; rw [P.stack_toNat]; have := P.stackN; simp only [walkFrame]; omega

theorem callee_noWrap : NoWrap ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 16) := by
  unfold NoWrap; rw [P.callee_toNat]; have := P.stackN; omega

/-- A frame byte is on the entry's stack. -/
theorem frame_scratch {p : BitVec 64} (hp : InRange ((cE).R - 8#64) frameBytes p) :
    scratchRet m (S + walkFrame) p := by
  have := P.stackN
  rw [inRange_iff P.frame_noWrap, P.frame_toNat] at hp
  have hF : frameBytes = 2696 := rfl
  have hW : walkFrame = 2688 := rfl
  rw [hF] at hp
  rw [scratchRet_iff (S := S + walkFrame) (by rw [hW]; omega) this.2, hW]
  exact frame_nat this.1 hp.1 hp.2

/-- A byte of the callees' stack below the frame, or of its return slot, is on the entry's
stack. -/
theorem callee_scratch {p : BitVec 64}
    (hp : InRange ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 16) p) :
    scratchRet m (S + walkFrame) p := by
  have := P.stackN
  rw [inRange_iff (by rw [P.callee_toNat]; omega), P.callee_toNat] at hp
  rw [scratchRet_iff (by simp only [walkFrame]; omega) this.2]
  simp only [walkFrame]
  omega

/-- What is apart from the entry's stack is apart from the frame. -/
theorem apart_frame {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8)) :
    Apart a n ((cE).R - 8#64) frameBytes := by
  have := P.stackN
  refine apart_in h ?_ ?_ <;> rw [P.stack_toNat, P.frame_toNat] <;>
    (try simp only [frameBytes, walkFrame]) <;> omega

/-- What is apart from the entry's stack is apart from the callees' stack and its return slot. -/
theorem apart_callee {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8)) :
    Apart a n ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 16) := by
  have := P.stackN
  refine apart_in h ?_ ?_ <;> rw [P.stack_toNat, P.callee_toNat] <;> (try simp only [walkFrame]) <;>
    omega

/-- A byte of a range apart from the entry's stack is not on it. -/
theorem not_scratch {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8))
    (hnw : NoWrap a n) {p : BitVec 64} (hp : InRange a n p) : ¬ scratchRet m (S + walkFrame) p :=
  not_inRange_of_apart h hnw P.stack_noWrap hp

/-- The frame is data memory. -/
theorem frame_mapped : Mapped m.dmem ((cE).R - 8#64) frameBytes := fun i hi ↦ by
  have hp := P.frame_scratch (inRange_off0 (b := (cE).R - 8#64) hi)
  unfold scratchRet InRange at hp
  have := P.rt.1.2.2 _ hp
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

/-! ## What the prologue does not write -/

theorem wRegs_noWrap {r : Region} (hr : r ∈ wRegs m bl) : NoWrap r.1 r.2 := P.disj.1 r hr

theorem wRegs_pos {r : Region} (hr : r ∈ wRegs m bl) : 0 < r.2 := by
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
  · exact P.pos r hr

/-- The `Run` apart from the walk's other objects. -/
theorem lit_apart : Apart (reg m .rdi) walkResBytes (reg m .rcx) runBytes ∧
    Apart (reg m .rdx) memBytes (reg m .rcx) runBytes ∧ Apart (reg m .rcx) runBytes (reg m .r8) 24 := by
  have h := (List.pairwise_append.mp P.disj.2).1
  exact ⟨List.rel_of_pairwise_cons h (List.mem_cons_of_mem _ List.mem_cons_self),
    List.rel_of_pairwise_cons h.of_cons List.mem_cons_self,
    List.rel_of_pairwise_cons h.of_cons.of_cons List.mem_cons_self⟩

/-- The walk's objects apart from the blocks. -/
theorem lit_bl_apart {r : Region} (hr : r ∈ [(reg m .rdi, walkResBytes), (reg m .rdx, memBytes),
    (reg m .rcx, runBytes), (reg m .r8, 24)]) {b : Region} (hb : b ∈ bl) : Apart r.1 r.2 b.1 b.2 :=
  (List.pairwise_append.mp P.disj.2).2.2 r hr b hb

theorem run_noWrap : NoWrap (reg m .rcx) runBytes := P.wRegs_noWrap (r := (reg m .rcx, runBytes)) wRegs_run

/-- A byte of a written region apart from the `Run` is off the stack and the `Run`. -/
theorem wRegs_off {r : Region} (hr : r ∈ wRegs m bl) (hap : Apart r.1 r.2 (reg m .rcx) runBytes)
    {p : BitVec 64} (hp : InRange r.1 r.2 p) : EOff m S p :=
  ⟨(P.wOk p ⟨r, hr, hp⟩).2.1, not_inRange_of_apart hap (P.wRegs_noWrap hr) P.run_noWrap hp⟩

theorem res_off {p : BitVec 64} (hp : InRange (reg m .rdi) walkResBytes p) : EOff m S p :=
  P.wRegs_off wRegs_res P.lit_apart.1 hp

theorem mem_off {p : BitVec 64} (hp : InRange (reg m .rdx) memBytes p) : EOff m S p :=
  P.wRegs_off wRegs_mem P.lit_apart.2.1 hp

theorem la_off {p : BitVec 64} (hp : InRange (reg m .r8) 24 p) : EOff m S p :=
  P.wRegs_off wRegs_la (Or.symm P.lit_apart.2.2) hp

theorem bl_off {p : BitVec 64} (hp : InRegions bl p) : EOff m S p := by
  obtain ⟨r, hr, hin⟩ := hp
  exact P.wRegs_off (List.mem_append_right _ hr)
    (Or.symm (P.lit_bl_apart (r := (reg m .rcx, runBytes))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hr)) hin

theorem reads_off {p : BitVec 64} (hp : K.reads p) : EOff m S p :=
  ⟨(P.readsOk p hp).2.2.1, fun hr ↦ (P.wOk p (run_walkW hr)).2.2.1 hp⟩

theorem table_off {p : BitVec 64} (hp : TableMem tb p) : EOff m S p := by
  refine ⟨fun hs ↦ ?_, fun hr ↦ (P.wOk p (run_walkW hr)).2.2.2.2.1 hp⟩
  have ht := P.table.1
  rcases hp with hp | ⟨hb, htb, hin⟩
  · exact P.not_scratch P.table.2.1 ht.2.1 hp hs
  · obtain ⟨b, hb', hin⟩ := hin
    have hap := P.table.2.2 hb htb b hb'
    unfold DlogTableAt at ht
    rw [htb] at ht
    exact P.not_scratch hap (ht.2.2.2.2.2.2.2.1 b hb').2.2 hin hs

theorem ro_off {p : BitVec 64} (hp : ∃ q ∈ roData, InRange q.1 q.2 p) : EOff m S p := by
  obtain ⟨q, hq, hin⟩ := hp
  exact ⟨P.not_scratch (P.ro q hq).2.2.1 (P.ro q hq).2.1 hin,
    fun hr ↦ (P.wOk p (run_walkW hr)).2.2.2.2.2.1 q hq hin⟩

theorem err_off {p : BitVec 64} (hp : InRegions errConstRegions p) : EOff m S p := by
  obtain ⟨q, hq, hin⟩ := hp
  obtain ⟨hnw, hap, -⟩ := P.errConsts.1.2 q hq
  exact ⟨P.not_scratch hap hnw hin, fun hr ↦ (P.errConsts.2.2 p ⟨q, hq, hin⟩).1 (run_walkW hr)⟩

theorem const_off {p : BitVec 64} (hp : ConstByte p) : EOff m S p := by
  have hc := P.consts.1
  rcases hp with ⟨l, hl, hin⟩ | hin
  · obtain ⟨-, -, hnw, hap, -⟩ := hc.1 l hl
    exact ⟨P.not_scratch hap hnw hin, fun hr ↦ (P.wOk p (run_walkW hr)).2.2.2.2.2.2.1 l hl hin⟩
  · obtain ⟨hnw, hap, -⟩ := hc.2.2
    exact ⟨P.not_scratch hap hnw hin, fun hr ↦ (P.wOk p (run_walkW hr)).2.2.2.2.2.2.2.1 hin⟩

theorem vtable_off {p : BitVec 64} (hp : InRange (addrOf vtableLabel + 32#64) 8 p) :
    EOff m S p := by
  obtain ⟨hnw, hap, -⟩ := P.consts.2.2.1
  exact ⟨P.not_scratch hap hnw hp, fun hr ↦ (P.wOk p (run_walkW hr)).2.2.2.2.2.2.2.2 hp⟩

/-- The links' control pointer and mask in the entry's memory, the mask `0`: the static empty
group, off the stack and the `Run`. -/
theorem empty_off {hm : MemHdrs} {y : Mem GPow} (hM : MemFullAt m.dmem (reg m .rdx) hm y)
    (hm0 : hm.t.mask = 0) :
    NoWrap hm.ctrl 16 ∧ BytesAt m.dmem hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ GotApart hm.ctrl 16 ∧
      (∀ r ∈ wRegs m bl, Apart hm.ctrl 16 r.1 r.2) ∧
      Apart hm.ctrl 16 (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) ∧
      OffTable tb [(hm.ctrl, 16)] ∧ (∀ p, InRange hm.ctrl 16 p → EOff m S p) := by
  have e : reg m .rdx + 696#64 + 8#64 = reg m .rdx + 704#64 := by
    rw [BitVec.add_assoc]; rfl
  have hmask := hM.mem.links.hdr.mask
  rw [e, hm0] at hmask
  obtain ⟨hnw, hbt, hown, hgot, hap⟩ := P.empty.1 hm.ctrl hM.mem.links.hdr.ptr hmask
  have hapW : ∀ r ∈ wRegs m bl, Apart hm.ctrl 16 r.1 r.2 := fun r hr ↦ hap r (by
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl | rfl <;> simp
    · exact List.mem_append_right _ hr)
  have hapS : Apart hm.ctrl 16 (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) :=
    hap (rspOf m - BitVec.ofNat 64 (S + walkFrame), S + walkFrame + 8) (by simp)
  refine ⟨hnw, hbt, hown, hgot, hapW, hapS, P.empty.2 hm.ctrl hM.mem.links.hdr.ptr hmask,
    fun p hp ↦ ⟨P.not_scratch hapS hnw hp, ?_⟩⟩
  exact not_inRange_of_apart (hapW _ wRegs_run) hnw P.run_noWrap hp

/-- The empty table's one bucket is `EMPTY`, not full. -/
theorem empty_not_full {hm : MemHdrs} {y : Mem GPow} (hM : MemFullAt m.dmem (reg m .rdx) hm y)
    (hm0 : hm.t.mask = 0) {i : Nat} (hi : i ≤ hm.t.mask) : ¬ (hm.t.ctrl i).toNat < 0x80 := by
  obtain ⟨-, hbt, -⟩ := P.empty_off hM hm0
  have hc := hM.mem.links.hdr.ctrlBytes 0 (by omega)
  have hb := hbt 0 (by simp)
  rw [hb] at hc
  obtain rfl : i = 0 := by omega
  rw [← Option.some_inj.mp hc]
  decide

/-- **What `MemFullAt` reads is off the stack and the `Run`**: the `Mem`, its blocks, the links'
control bytes and full buckets. -/
theorem memRead_off {hm : MemHdrs} {y : Mem GPow} (hM : MemFullAt m.dmem (reg m .rdx) hm y)
    (hbl : ∀ r ∈ hm.blocks y, r ∈ bl) {p : BitVec 64}
    (hp : MemRead (reg m .rdx) p ∨ InRegions (hm.blocks y) p ∨
      InRange hm.ctrl (hm.t.mask + 16) p ∨
      (∃ i ≤ hm.t.mask, (hm.t.ctrl i).toNat < 0x80 ∧ InRange (linkBucket hm.ctrl i) 32 p)) :
    EOff m S p := by
  have hlinks : hm.t.mask ≠ 0 →
      (InRange hm.ctrl (hm.t.mask + 16) p ∨ ∃ i ≤ hm.t.mask, InRange (linkBucket hm.ctrl i) 32 p) →
      EOff m S p := fun h0 hq ↦ by
    have hin : ∀ r ∈ HashTable.block 32 hm.ctrl hm.t.mask, r ∈ bl := fun r hr ↦
      hbl r (by simp only [MemHdrs.blocks, List.mem_append]; exact .inl (.inl (.inl (.inr hr))))
    exact P.bl_off (inRegions_mono hin (links_inBlock h0
      (fun r hr ↦ P.wRegs_noWrap (List.mem_append_right _ (hin r hr))) hq))
  rcases hp with hp | hp | hp | ⟨i, hi, hf, hp⟩
  · refine P.mem_off ?_
    rcases hp with hp | hp
    · exact inRange_mono (by decide : 744 ≤ memBytes) hp
    · exact inRange_sub (o := 760) (N := 4) (M := memBytes) (by decide) hp
  · exact P.bl_off (inRegions_mono hbl hp)
  · by_cases h0 : hm.t.mask = 0
    · rw [h0, Nat.zero_add] at hp
      exact (P.empty_off hM h0).2.2.2.2.2.2.2 p hp
    · exact hlinks h0 (.inl hp)
  · by_cases h0 : hm.t.mask = 0
    · exact absurd hf (P.empty_not_full hM h0 hi)
    · exact hlinks h0 (.inr ⟨i, hi, hp⟩)

end WalkMemPre

/-! ## A `RowSet` moved -/

omit [Host] in
/-- **A `Rows<_>` moved**: its 32 bytes copied, its chunks' `Vec`'s block kept. -/
theorem rowsAt_move {d d' : DataMem} {a a' : BitVec 64} {h : RowsHdr} {n : Nat} (H : RowsAt d a h n)
    (hc : ∀ i < 32, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (h.outer.block 24) p → d'.get? p = d.get? p) : RowsAt d' a' h n := by
  obtain ⟨⟨h0, h8, h16, hle⟩, hn, hl, hch⟩ := H
  have wc : ∀ {o k v : Nat}, o + k ≤ 32 → WordAt d (a + BitVec.ofNat 64 o) k v →
      WordAt d' (a' + BitVec.ofNat 64 o) k v := fun hk hw ↦
    wordAt_copy (fun i hi ↦ hc _ (by omega)) hw
  have e0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have h0' := wc (o := 0) (k := 8) (by decide) (by rw [e0]; exact h0)
  rw [e0] at h0'
  refine ⟨⟨h0', wc (o := 8) (k := 8) (by decide) h8, wc (o := 16) (k := 8) (by decide) h16, hle⟩,
    wc (o := 24) (k := 8) (by decide) hn, hl, fun i hi ↦ ⟨(hch i hi).1,
      VecHdrAt.of_agree (hch i hi).2 fun p hp ↦ hb p (VecHdr.inBlock_of ?_ hp)⟩⟩
  omega

omit [Host] in
/-- **A `RowSet` moved**: its 192 bytes copied, its blocks kept. -/
theorem rowSetAt_move {d d' : DataMem} {a a' : BitVec 64} {rh : List RowsHdr} (H : RowSetAt d a rh)
    (hc : ∀ i < 192, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ p, InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p) : RowSetAt d' a' rh := by
  obtain ⟨hlen, hr⟩ := H
  refine ⟨hlen, fun j hj ↦ ?_⟩
  obtain ⟨n, hn⟩ := hr j hj
  refine ⟨n, rowsAt_move hn (fun i hi ↦ ?_) fun p hp ↦ hb p (inRegions_mono (fun r hr ↦ ?_) hp)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc _ (by omega)
  · have hz : j < (rh.zip rowBytes).length := by simp [hlen, rowBytes]; omega
    have hm := List.getElem_mem hz
    rw [List.getElem_zip] at hm
    exact List.mem_flatMap.mpr ⟨_, hm, List.mem_append_left _ hr⟩

/-! ## The loop's state at the head -/

/-- **The objects at the entry, as `ObjsAt` gives them.** -/
structure EntryObjs (K : MemWalkKit) (m : MachineData) (s : LS) : Prop where
  mem : MemFullAt m.dmem (reg m .rdx) s.hm s.mem
  run : RunAt m.dmem (reg m .rcx) s.hs s.ent s.hc s.pcs s.r
  entries : ∀ i (hi : i < s.r.streams.size), K.Entries m.dmem (s.ent i) s.r.streams[i] ∧
    SegWalk.StreamNameIn K.reads m.dmem (s.hs.ptr + BitVec.ofNat 64 (40 * i))
  rows : RowSetAt m.dmem (reg m .rcx + 48#64) s.rh
  lanes : VecHdrAt m.dmem (reg m .r8) s.hk s.ks.size
  prof : WordAt m.dmem (reg m .rcx + 240#64) 8 (2 ^ 64 - 1)
  held : K.Held m.dmem (reg m .rcx + 48#64) (reg m .r8) s.es s.ks
    (rowSetBlocks s.rh ++ s.hk.block lanesBytes)

namespace WalkMemPre

variable (P : WalkMemPre K rt S σ plan prog x es stop bl tb m)
include P

omit [Host] P in
/-- The loop's regions at the entry: the frame, then the walk's written regions. -/
theorem regions_eq {s : LS} (hbl : bl = s.blocks) : s.regions cE = (cE).frameReg :: wRegs m bl := by
  rw [hbl]; rfl

/-- The frame is apart from each written region. -/
theorem frame_apart {r : Region} (hr : r ∈ wRegs m bl) :
    Apart ((cE).R - 8#64) frameBytes r.1 r.2 :=
  apart_of_sep P.frame_noWrap (P.wRegs_noWrap hr) (by decide) (P.wRegs_pos hr)
    (A := scratchRet m (S + walkFrame)) (fun _ hq ↦ P.frame_scratch hq)
    fun q hq ↦ (P.wOk q ⟨_, hr, hq⟩).2.1

/-- **`Held` at the head**, at a machine whose memory differs from the entry's only in the frame
and the `Run`, holding `fp`, `next_free` and the `RowSet` copied in the frame and the `Run`'s
placeholders. -/
theorem held_entry (hbaby : BabyBlocksPos) {s : LS} (hσ : s.σ = σ) (htb : s.tb = tb) (hbl : bl = s.blocks)
    (O : EntryObjs K m s) (hsh : K.Shared m.dmem (reg m .rsi) plan prog ph)
    (hprog : WordAt m.dmem (reg m .rdx + 728#64) 8 ph.program.toNat) {d : DataMem}
    (hk : Kept m.dmem d) (hag : ∀ p, EOff m S p → d.get? p = m.dmem.get? p)
    (hfp : WordAt d ((cE).slot 92) 4 s.r.fp) (hnf : WordAt d ((cE).slot 956) 4 s.r.nextFree)
    (hrows : ∀ i < 192,
      d.get? ((cE).rows + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rcx + 48#64 + BitVec.ofNat 64 i))
    (hplaces : RunTaken d (reg m .rcx)) : Held cE s d := by
  subst hσ htb
  have hreg := regions_eq (m := m) (S := S) (K := K) (rt := rt) (plan := plan) (prog := prog) (stop := stop) (ph := ph) hbl
  have hsb : ∀ r, r ∈ s.blocks → r ∈ bl := fun r hr ↦ hbl ▸ hr
  have hblk : ∀ {l : List Region}, (∀ r ∈ l, r ∈ s.blocks) → ∀ p, InRegions l p → EOff m S p :=
    fun hl p hp ↦ P.bl_off (inRegions_mono (fun r hr ↦ hsb r (hl r hr)) hp)
  -- The `Mem` and its blocks.
  have hM : MemFullAt d (reg m .rdx) s.hm s.mem := memFullAt_of_agree O.mem fun p hp ↦
    hag p (P.memRead_off O.mem (fun r hr ↦ hsb r (LS.mem_blocks.1 hr)) hp)
  -- The taken streams and counts.
  have htaken0 : TakenAt cE s m.dmem := by
    obtain ⟨n, hn, hle⟩ := P.countsLen
    have e : reg m .rcx + 24#64 + 16#64 = reg m .rcx + 40#64 := by rw [BitVec.add_assoc]; rfl
    have hpcs := O.run.counts.2.2.1
    rw [e] at hpcs
    refine ⟨O.run.streams.2.2.2, fun i hi ↦ ⟨O.run.stream i hi, O.entries i hi⟩,
      O.run.counts.2.2.2, ?_, O.run.count⟩
    rw [wordAt_unique hpcs hn]; exact hle
  have htaken : TakenAt cE s d := takenAt_of_agree htaken0 fun p hp ↦ by
    rcases hp with hp | hp | hp
    · exact hag p (hblk (fun r hr ↦ LS.mem_blocks.2.1 hr) p hp)
    · exact hag p (hblk (fun r hr ↦ LS.mem_blocks.2.2.1 hr) p hp)
    · exact hag p (P.reads_off hp)
  have hrb : ∀ p, InRegions (rowSetBlocks s.rh) p → d.get? p = m.dmem.get? p := fun p hp ↦
    hag p (hblk (fun r hr ↦ LS.mem_blocks.2.2.2.1 hr) p hp)
  have hla : ∀ p, InRange (reg m .r8) 24 p → d.get? p = m.dmem.get? p := fun p hp ↦
    hag p (P.la_off hp)
  have hro : ∀ p, (∃ q ∈ roData, InRange q.1 q.2 p) → d.get? p = m.dmem.get? p := fun p hp ↦
    hag p (P.ro_off hp)
  have hfr : ∀ r ∈ wRegs m bl, Apart ((cE).R - 8#64) frameBytes r.1 r.2 := fun r hr ↦ P.frame_apart hr
  -- The bytes of a region of the loop.
  have hcases : ∀ {Q : BitVec 64 → Prop}, (∀ p, InRange ((cE).R - 8#64) frameBytes p → Q p) →
      (∀ p, WalkW m bl p → Q p) → ∀ p, InRegions (s.regions cE) p → Q p := by
    intro Q h1 h2 p ⟨r, hr, hin⟩
    rw [hreg] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1 p hin
    · exact h2 p (⟨_, hr, hin⟩)
  have hcasesR : ∀ {Q : Region → Prop}, Q (cE).frameReg → (∀ r ∈ wRegs m bl, Q r) →
      ∀ r ∈ s.regions cE, Q r := by
    intro Q h1 h2 r hr
    rw [hreg] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1
    · exact h2 r hr
  -- A range apart from the stack and from the written regions' bytes is apart from the loop's.
  have hsep : ∀ {a : BitVec 64} {n : Nat} {A : BitVec 64 → Prop}, NoWrap a n → 0 < n →
      (∀ q, InRange a n q → A q) → (∀ q, WalkW m bl q → ¬ A q) →
      Apart a n (rspOf m - BitVec.ofNat 64 (S + walkFrame)) (S + walkFrame + 8) →
      ∀ r ∈ s.regions cE, Apart r.1 r.2 a n := by
    intro a n A hnw hn hA hB hst
    exact hcasesR (Or.symm (P.apart_frame hst)) fun r hr ↦
      apart_of_sep (P.wRegs_noWrap hr) hnw (P.wRegs_pos hr) hn
        (fun q hq ↦ ⟨_, hr, hq⟩) fun q hq hw ↦ hB q hw (hA q hq)
  have hT := P.table
  have hTn : NoWrap (addrOf tableLabel) tableBytes := hT.1.2.1
  refine
    { mem := hM
      fp := hfp
      nextFree := hnf
      taken := htaken
      rows := rowSetAt_move O.rows hrows hrb
      lanes := VecHdrAt.of_agree O.lanes hla
      held := K.held_move _ _ _ _ _ _ _ _ O.held hrows fun p hp ↦ hp.elim (hla p) fun hp ↦ ?_
      places := hplaces
      shared := K.shared_frame _ _ _ _ _ _ hsh fun p hp ↦ hag p (P.reads_off hp)
      prog := wordAt_of_agree0 hprog (le_refl _) fun p hp ↦ hag p (P.mem_off
        (inRange_sub (o := 728) (N := 8) (M := memBytes) (by decide) hp))
      pcAt := fun _ h ↦ absurd h (by simp [entryCtx])
      table := DlogTableAt.of_agree hT.1 hk fun p hp ↦ hag p (P.table_off hp)
      live := fun b hb ↦ ⟨(P.live b (hsb b hb)).1, fun i hi ↦ hk _ ((P.live b (hsb b hb)).2.1 i hi),
        (P.live b (hsb b hb)).2.2⟩
      mapped := ?_
      disj := ?_
      notOwned := hcases (fun p hp ↦ P.rt.2.2.2.1 p (P.frame_scratch hp)) fun p hp ↦ (P.wOk p hp).1
      got := hcasesR (fun l hl i hi hin ↦ P.rt.2.2.2.2.2 l hl i hi (P.frame_scratch hin))
        fun r hr l hl i hi hin ↦ P.wGot l hl i hi (⟨_, hr, hin⟩)
      offTable := fun r hr ↦ ⟨hsep (A := TableMem s.tb) hTn (by decide) (fun q hq ↦ .inl hq)
          (fun q hw ↦ (P.wOk q hw).2.2.2.2.1) hT.2.1 r hr, fun hb htb b hb' ↦ ?_⟩
      consts := fun r hr ↦ ⟨fun l hl ↦ ?_, ?_⟩
      vtable := fun r hr ↦ Or.symm (hsep (A := InRange (addrOf vtableLabel + 32#64) 8)
        P.consts.2.1.2 (by decide) (fun q hq ↦ hq)
        (fun q hw ↦ (P.wOk q hw).2.2.2.2.2.2.2.2) P.consts.2.2.1.2.1 r hr)
      ro := fun r hr q hq ↦ hsep (A := InRange q.1 q.2) (P.ro q hq).2.1 ?_ (fun p hp ↦ hp)
        (fun p hw ↦ (P.wOk p hw).2.2.2.2.2.1 q hq) (P.ro q hq).2.2.1 r hr
      reads := hcases (fun p hp hr ↦ (P.readsOk p hr).2.2.1 (P.frame_scratch hp))
        fun p hp ↦ (P.wOk p hp).2.2.1
      readsOk := fun p hp ↦ ⟨(P.readsOk p hp).2.1, hk _ (P.readsOk p hp).1, (P.readsOk p hp).2.2.2,
        fun hin ↦ (P.readsOk p hp).2.2.1 (P.callee_scratch hin)⟩
      jt := fun k hp ↦ jtAt_of_agree (P.jt k hp) hk hro
      wconsts := walkConsts_of_agree P.wconsts hro
      roTable := P.roTable
      constsTable := P.constsTable
      memLiveOff := ?_
      roOk := fun q hq ↦ ⟨fun i hi ↦ hk _ ((P.ro q hq).1 i hi), (P.ro q hq).2.1, (P.ro q hq).2.2.2⟩
      pos := fun b hb ↦ P.pos b (hsb b hb)
      empty := ?_
      stack := ?_
      errConsts := ⟨errBytesAt_of_agree P.errConsts.1.1 fun p hp ↦ hag p (P.err_off hp),
        fun q hq ↦ ⟨(P.errConsts.1.2 q hq).1, (P.errConsts.1.2 q hq).2.2,
          fun r hr ↦ hsep (A := InRange q.1 q.2) (P.errConsts.1.2 q hq).1 (errConstRegions_pos q hq)
            (fun p hp ↦ hp) (fun p hw hin ↦ (P.errConsts.2.2 p ⟨q, hq, hin⟩).1 hw)
            (P.errConsts.1.2 q hq).2.1 r hr,
          fun r hr ↦ P.errConsts.2.1 r (List.mem_singleton.1 hr ▸ hq),
          show Apart _ _ ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 8) from
            apart_in (P.apart_callee (P.errConsts.1.2 q hq).2.1) (le_refl _) (by omega)⟩⟩ }
  · exact hag p (hblk (fun r hr ↦ (List.mem_append.mp hr).elim (fun h ↦ LS.mem_blocks.2.2.2.1 h)
      (fun h ↦ LS.mem_blocks.2.2.2.2 h)) p hp)
  · intro r hr i hi
    simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hk _ (P.frame_mapped i hi)
    · exact hk _ (P.res i hi)
    · exact hk _ (P.objsMapped.1 i hi)
    · exact hk _ (P.objsMapped.2.1 i hi)
    · exact hk _ (P.objsMapped.2.2 i hi)
  · rw [hreg]
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ hfr r hr, P.disj.2⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact P.frame_noWrap
    · exact P.wRegs_noWrap hr
  · -- the table's blocks
    have ht := hT.1
    unfold DlogTableAt at ht
    rw [htb] at ht
    exact hsep (A := TableMem s.tb) (ht.2.2.2.2.2.2.2.1 b hb').2.2 (hbaby hb ht.2.2.2.2.2.1.2.1 b hb')
      (fun q hq ↦ .inr ⟨hb, htb, b, hb', hq⟩)
      (fun q hw ↦ (P.wOk q hw).2.2.2.2.1) (hT.2.2 hb htb b hb') r hr
  · obtain ⟨-, -, hnw, hap, -⟩ := P.consts.1.1 l hl
    exact Or.symm (hsep (A := InRange (addrOf l) 16) hnw (by decide) (fun q hq ↦ hq)
      (fun q hw ↦ (P.wOk q hw).2.2.2.2.2.2.1 l hl) hap r hr)
  · obtain ⟨hnw, hap, -⟩ := P.consts.1.2.2
    exact Or.symm (hsep (A := InRange (addrOf Field.Inv.frobLabel) 6144) hnw (by decide)
      (fun q hq ↦ hq) (fun q hw ↦ (P.wOk q hw).2.2.2.2.2.2.2.1) hap r hr)
  · exact roData_pos q hq
  · -- `memLiveOff`
    intro b hb p hp hpM
    by_cases hbl' : b ∈ bl
    · exact not_inRange_of_apart (Or.symm (P.lit_bl_apart (r := (reg m .rdx, memBytes))
        (List.mem_cons_of_mem _ List.mem_cons_self) hbl')) (P.wRegs_noWrap (List.mem_append_right _ hbl'))
        (P.wRegs_noWrap wRegs_mem) hp hpM
    · exact (P.wOk p ⟨_, wRegs_mem, hpM⟩).2.2.2.1 b hb hbl' hp
  · -- `empty`
    refine ⟨fun ctrl h1 h2 ↦ ?_, fun h0 ↦ ?_⟩
    · have hc : ctrl = s.hm.ctrl := BitVec.eq_of_toNat_eq (wordAt_unique h1 hM.mem.links.hdr.ptr)
      have e : reg m .rdx + 696#64 + 8#64 = reg m .rdx + 704#64 := by rw [BitVec.add_assoc]; rfl
      have hmask := hM.mem.links.hdr.mask
      rw [e] at hmask
      have hm0 : s.hm.t.mask = 0 := (wordAt_unique h2 hmask).symm
      subst hc
      obtain ⟨hnw, hbt, hown, hgot, hapW, hapS, -, hoff⟩ := P.empty_off O.mem hm0
      refine ⟨hnw, BytesAt.of_agree hbt fun i hi ↦ hag _ (hoff _ (inRange_off0 (by simpa using hi))),
        hown, hgot, fun r hr ↦ ?_⟩
      rw [hreg] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact P.apart_frame hapS
      · exact hapW r hr
    · exact (P.empty_off O.mem h0).2.2.2.2.2.2.1
  · -- `stack`
    change (∀ r ∈ s.blocks ++ (cE).fixedRegs.tail,
        Apart r.1 r.2 ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 8)) ∧
      (s.hm.t.mask = 0 → Apart s.hm.ctrl 16 ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 8)) ∧
      ∀ q ∈ roData, Apart q.1 q.2 ((cE).R - BitVec.ofNat 64 (S + 8)) (S + 8)
    refine ⟨fun r hr ↦ ?_, fun h0 ↦ ?_, fun q hq ↦ ?_⟩
    · have hr' : r ∈ wRegs m bl := by
        rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_right _ (hsb r hr)
        · simp only [Ctx.fixedRegs, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact wRegs_res
          · exact wRegs_mem
          · exact wRegs_run
          · exact wRegs_la
      exact apart_of_sep (A := WalkW m bl) (P.wRegs_noWrap hr')
        (by have := P.callee_noWrap (ph := ph); unfold NoWrap at this ⊢; omega) (P.wRegs_pos hr')
        (by omega) (fun q hq ↦ ⟨_, hr', hq⟩) fun q hq hw ↦ (P.wOk q hw).2.1
          (P.callee_scratch (inRange_mono (by omega) hq))
    · exact apart_in (P.apart_callee (P.empty_off O.mem h0).2.2.2.2.2.1) (le_refl _) (by omega)
    · exact apart_in (P.apart_callee (P.ro q hq).2.2.1) (le_refl _) (by omega)

end WalkMemPre

end

/-- **`Pieces.entry`**: the prologue, from `WalkMemPre` to the loop's head. -/
@[expose] public def EntryOk [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) (k : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb m, WalkMemPre K rt S σ plan prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ ∃ (c : Ctx) (L : Nat),
      c.K = K ∧ c.rt = rt ∧ c.S = S ∧ c.m0 = m ∧ c.plan = plan ∧ c.prog = prog ∧ c.stop = stop ∧
      HeadSt k c ⟨σ, x, es, bl, tb⟩ L x.2.1.steps st) ⟨m, Host.addrOf k⟩

end ProverX64V3Clmul.Execute.WalkMem
