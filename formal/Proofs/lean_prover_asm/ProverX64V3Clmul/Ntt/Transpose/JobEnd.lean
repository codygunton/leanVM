module

public import ProverX64V3Clmul.Ntt.Transpose.JobAsk
public import ProverX64V3Clmul.Ntt.Transpose.JobEntry
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: the segments that end a growth, and the tile

- `grow_ok`, `grow_seg`: from the return of `posix_memalign`. Without a block the run stops at `handle_error`, and the
stop names this call (`ClaimNull (growCalls kf)`). With a block it copies the old lines and ends at `free`, or ends at once for the old capacity 0.
- `end_seg`: from there to the return of `do_reserve_and_handle`, then to the tile's end. The scratch is borrowed at
  that return, so the closure's call starts in the memory with the borrow flag 0 (`unflag`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverX64V3Clmul.Ntt.GatheredRun (Bare scratchF_congr)

set_option Elab.async false

@[expose] public section

/-- The memory with the cell's borrow flag 0. -/
def unflag (d : DataMem) (cell : BitVec 64) : DataMem := writeBytes d cell (fun _ => 0) 8

end

public section

section
variable {d : DataMem} {cell : BitVec 64}

theorem unflag_off {q : BitVec 64} (hq : ¬ InRange cell 8 q) : (unflag d cell).get? q = d.get? q := by
  show (writeBytes _ _ _ 8).get? q = _
  rw [get?_writeBytes _ _ _ _ _ (by decide)]
  exact ite_eq_right hq

theorem unflag_in {q : BitVec 64} (hq : InRange cell 8 q) : (unflag d cell).get? q = some 0 := by
  show (writeBytes _ _ _ 8).get? q = _
  rw [get?_writeBytes _ _ _ _ _ (by decide)]
  exact ite_eq_left (show (q - cell).toNat < 8 from hq)

theorem unflag_kept : Kept d (unflag d cell) := kept_writeBytes _ _ _ _

/-- The flag's word. -/
theorem unflag_word : WordAt (unflag d cell) cell 8 0 := by
  have h : ReservePcsSeg.W8 (unflag d cell) cell 0#64 := fun i hi => by
    rw [unflag_in (inRange_self hi)]
    simp [NativeRustcX64.Sym.byteOf]
  exact h.wordAt

/-- The flag is in the cell. -/
theorem flag_cell {q : BitVec 64} (hq : InRange cell 8 q) : InRange cell scratchCellBytes q :=
  Nat.lt_of_lt_of_le hq (by decide)

/-- The block of `n` lines, `n` not 0. -/
theorem lineTok_block {q : BitVec 64} {n : Nat} (hn : 0 < n) : lineTok (q, n) = [(q, 64 * n)] := by
  unfold lineTok
  rw [ite_eq_left hn]
  rfl

end

section
variable [Host] {k ka kf : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {u : Nat}
  {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64} {nc q : BitVec 64} {st : MachineState}

omit [Host] in
/-- The return address's bytes are the claim's stack. -/
theorem ret_stk {N : Nat} (h0 : StackOk m0 N) (hN : 304 ≤ N) {i : Nat} (hi : i < 8) :
    scratchRet m0 N (rspOf m0 + BitVec.ofNat 64 i) := by
  have e := frame_stk h0 (by omega) (i := 176 + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, show rspOf m0 - 176#64 + BitVec.ofNat 64 176 = rspOf m0 from
    BitVec.sub_add_cancel _ _] at e

/-- **The copy of the old lines and the call of `free`**, for an old capacity that is not 0. -/
theorem copy_seg (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (w : Here D c γ st.data.dmem) {A : Prop} (hA0 : ¬ A) {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    {n : Claim → Nat} {i : Nat} {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hn : i + 1 ≠ n c) (hB : ∀ tk s, Bd3 k ka kf D t c m0 u tk s → B c m0 (i + 1) tk s)
    (S : Still D t c m0 u st.data.dmem) (hcl : Caller k D t c m0 u len sv st.data.dmem)
    (hrsp : rspOf st.data = gb m0 + 8#64) (hF : ScratchF st.data.dmem (cellAt D c) line (2 ^ 64 - 1) len)
    (hN : Nums t line len nc) (hne : line.2 ≠ 0) (hpc : st.pc = Host.addrOf (kf + 66))
    (hM : ReservePcsSeg.Mid (resOf k m0 (cellAt D c) line sv) ka nc 64#64 64#64 st.data)
    (hcap : ReservePcsSeg.W8 st.data.dmem (gb m0 + 24#64) (BitVec.ofNat 64 line.2))
    (ht : γ.tok c.worker = (q, 64 * nc.toNat) :: lineTok line) (hax : (reg st.data .rax).setWidth 32 = 0#32)
    (htmp : ReservePcsSeg.W8 st.data.dmem (gb m0 + 16#64) q) (hal : q.toNat % 64 = 0) :
    Eventually (jConf D t c m0 γ).tr (fun s =>
      FreeIn (D.rt.at γ.rt) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ) (jWr D True t.ClaimW c m0 γ) s
        (SegPost D True A t.ClaimW Q n B c m0 i γ st)) st := by
  have hroom := h.room
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hbase := gb_toNat h0 (by omega)
  have h01 := h0.1
  have hfew := hN.few
  have hen := hN.enough
  have hsm := hN.small
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local S.stk w.claim hq
  have hff := fun q (hq : jWr D True t.ClaimW c m0 γ q) => w.foot h S.stk hq
  have hcn : NoWrap (cellAt D c) scratchCellBytes := hF.2.2.2.2.2.2.2.2.2
  have hR : ReservePcsSeg.Room (resOf k m0 (cellAt D c) line sv) st.data.dmem :=
    w.room h h0 S.stk (fun _ h => h) (fun _ _ => rfl) hcn
  -- the two blocks in the worker's hands
  have ht2 : γ.tok c.worker = [(q, 64 * nc.toNat), (line.1, 64 * line.2)] := by
    rw [ht]
    exact congrArg (List.cons _) (lineTok_block (q := line.1) (Nat.pos_of_ne_zero hne))
  have hbq : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by rw [ht2]; exact List.mem_cons_self
  have hbl : (line.1, 64 * line.2) ∈ γ.tok c.worker := by
    rw [ht2]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have lq := w.ghost.2.1 _ w.claim.2.2 _ hbq
  have ll := w.ghost.2.1 _ w.claim.2.2 _ hbl
  obtain ⟨q1, q2, q3, -⟩ := w.ghost.1.2.1.2.2 _ lq
  obtain ⟨l1, l2, -⟩ := w.ghost.1.2.1.2.2 _ ll
  have q2 : q.toNat + 64 * nc.toNat ≤ 2 ^ 64 := q2
  have l2 : line.1.toNat + 64 * line.2 ≤ 2 ^ 64 := l2
  have hdiff : (q, 64 * nc.toNat) ≠ (line.1, 64 * line.2) := fun e => by
    have e2 := congrArg Prod.snd e
    simp only at e2
    omega
  -- the blocks' bytes: the footprint, off the claims' stacks, cells and rows
  have wq : ∀ a, InRange q (64 * line.2) a → InWords (γ.tok c.worker) a := fun a ha =>
    ⟨_, hbq, show (a - q).toNat < 64 * nc.toNat by
      have : (a - q).toNat < 64 * line.2 := ha
      omega⟩
  have wl : ∀ a, InRange line.1 (64 * line.2) a → InWords (γ.tok c.worker) a := fun a ha => ⟨_, hbl, ha⟩
  have hjw : ∀ a, InWords (γ.tok c.worker) a → jWr D True t.ClaimW c m0 γ a := fun a ⟨b, hb, ha⟩ =>
    .inr (.inr (.inr ⟨b, hb, .inl trivial, ha⟩))
  have woff : ∀ a, InWords (γ.tok c.worker) a → ¬ scratchRet m0 D.S a := fun a ha hs =>
    h.ok.loc_src (loc hs) (src_iff.2 (w.hands a ha))
  have old : (resOf k m0 (cellAt D c) line sv).old = 64 * line.2 := by
    show 64 * (BitVec.ofNat 64 line.2).toNat = _
    rw [reg_small (by omega)]
  -- the callee's stack
  have hlow : ∀ (m : Nat) (a : BitVec 64), m ≤ D.rt.budget + 312 →
      InRange (gb m0 - BitVec.ofNat 64 D.rt.budget) m a → scratchRet m0 D.S a := fun m a hm ha => by
    rw [← BarFix.at_off (gb m0 - BitVec.ofNat 64 D.rt.budget) a]
    exact low_stk h0 hroom (Nat.lt_of_lt_of_le ha hm)
  have hcopy : ReservePcsSeg.Copy (jConf D t c m0 γ) (resOf k m0 (cellAt D c) line sv) D.rt.budget q
      st.data.dmem := by
    refine ⟨?_, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩ <;>
      try rw [old]
    · show D.rt.budget ≤ (gb m0).toNat
      omega
    · exact (hff _ (.inr (.inl (hlow _ _ (by omega) (inRange_self hi))))).2.1
    · omega
    · exact fun i hi => q1 i (show i < 64 * nc.toNat by omega)
    · show q.toNat + 64 * line.2 ≤ 2 ^ 64
      omega
    · exact l1
    · exact l2
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by omega) fun i hi hin => ?_
      refine live_not_both w.ghost.1.2.1 lq ll hdiff (q := line.1 + BitVec.ofNat 64 i) ?_ (inRange_self hi)
      show ((line.1 + BitVec.ofNat 64 i) - q).toNat < 64 * nc.toNat
      have : ((line.1 + BitVec.ofNat 64 i) - q).toNat < 64 * line.2 := hin
      omega
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by omega) fun i hi hin => ?_
      exact woff _ (wq _ hin) (low_stk h0 hroom (by omega))
    · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by omega) (by decide) fun i hi hin => ?_
      exact woff _ (wl _ hin) (gb_stk h0 (by omega) (by omega))
    · rw [old] at ha
      exact (hff a (ha.elim (fun ha => hjw a (wq a ha)) fun ha => .inr (.inl (hlow _ _ (by omega) ha)))).2.2.2
    · rw [old] at ha
      exact jConf_rd (jConf_wr (ha.elim (fun ha => hjw a (wl a ha)) fun ha => .inr (.inl (hlow _ _ (by omega) ha))))
    · rw [old] at ha
      exact jConf_wr (ha.elim (fun ha => hjw a (wq a ha)) fun ha => .inr (.inl (hlow _ _ (by omega) ha)))
  refine (ReservePcsSeg.regrow (C := jConf D t c m0 γ) hkf (memcpyR_claim (Nat.le_refl _)) hpc hrsp hM hcap htmp hax q3
    hcopy hR (acc_of h h0 S.pre.2.2.2.2.1)).monoR fun s F => ?_
  have hsame : SameOutside st.data.dmem s.data.dmem fun a =>
      InRange (gb m0 - BitVec.ofNat 64 D.rt.budget) (D.rt.budget + 8) a ∨ InRange q (64 * line.2) a := by
    have e := F.same
    rw [old] at e
    exact e
  have hr : rspOf s.data = gb m0 := F.rsp
  have hc : SegCall D True t.ClaimW c m0 γ st.data.dmem D.rt.budget s.data :=
    SegCall.of h.ok (h.foot w.claim w.hands) w.claim S.stk h0 w.ghost w.solid F.kept (hsame.mono fun a ha =>
      ha.elim (fun ha => .inr (.inl (hlow _ _ (by omega) ha))) fun ha => hjw a (wq a ha)) F.mid.df (j := 304) hr
      (by omega)
  have hdi : reg s.data .rdi = line.1 := F.rdi
  -- the bytes off the callee's stack and the new block are as before the copy
  have hkeep : ∀ a, InRange (cellAt D c) scratchCellBytes a ∨ Shared t D.job.data a ∨ t.ClaimW c a →
      s.data.dmem.get? a = st.data.dmem.get? a := fun a ha => by
    have hl : ¬ D.Local a := by
      rcases ha with ha | ha | ha
      · exact h.ok.cell_loc w.claim.2.2 ha
      · exact (h.bytes a (.inl ha)).1
      · exact (h.bytes a (.inr (h.out w.claim ha))).1
    exact hsame a fun h' => h'.elim (fun h' => hl (loc (hlow _ _ (by omega) h'))) fun h' =>
      (own_good h w.claim (.inr ha)).2 (w.hands a (wq a h'))
  have hframe : ∀ o, 8 ≤ o → o < 312 →
      s.data.dmem.get? (gb m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (gb m0 + BitVec.ofNat 64 o) := fun o h8 ho =>
    hsame _ fun h' => by
      rcases h' with h' | h'
      · refine gb_off_ret h0 hroom hr h8 ho ?_
        unfold scratchRet
        rw [hr]
        exact h'
      · exact woff _ (wq _ h') (gb_stk h0 (by omega) ho)
  refine hc.free h.ok (h.foot w.claim w.hands) w.claim S.stk trivial hA0 hn (Nat.le_refl _)
    (.of_sub S.pre.2.2.2.2.1 hr (by decide) F.mid.df) F.pc (N := 64 * line.2)
    (by rw [hdi]; exact hbl) fun σ' s' hp _ hpc' hsp' hdf' => ?_
  rw [hdi] at hp ⊢
  obtain ⟨k1, k2⟩ := call_same h w.claim S.stk h0 w.solid hroom hc hp hr fun a ha => .inr (w.hands a (wl a ha))
  have hfilter : ((γ.tok c.worker).filter fun b => decide (b ≠ (line.1, 64 * line.2))) = [(q, 64 * nc.toNat)] := by
    rw [ht2, List.filter_cons_of_pos (p := fun b => decide (b ≠ (line.1, 64 * line.2))) (decide_eq_true hdiff),
      List.filter_cons_of_neg (p := fun b => decide (b ≠ (line.1, 64 * line.2))) (by simp), List.filter_nil]
  refine hB _ _ (.inr ⟨S.move (fun a ha => (k2 a (.inr (.inl ha))).trans (hkeep a (.inr (.inl ha))))
      fun a ha => (k2 a (.inr (.inr ha))).trans (hkeep a (.inr (.inr ha))), line, len, sv, nc, q,
    hcl.move (own_from (fun o h1 h2 => (k1 o (by omega) h2 (by omega)).trans (hframe o (by omega) h2))
      fun a ha => (k2 a (.inr (.inl ha))).trans (hkeep a (.inr (.inl ha)))), hfilter,
    by rw [hsp', hr], (Bare.of_scratchF hF).congr fun a ha => (k2 a (.inl ha)).trans (hkeep a (.inl ha)), hN, hal,
    .inl ⟨hpc'.trans F.ret, F.mid.move hp.1.1 hdf' fun o h1 h2 => k1 o (by omega) (by omega) (by omega)⟩⟩)

/-- **The segment from the return of `posix_memalign` with a block**, or from the tile's end: no stop. -/
theorem grow_ok (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (w : Here D c γ st.data.dmem) (b : Bd2Ok k ka kf D t c m0 u (γ.tok c.worker) st) {A : Prop} (hA0 : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : i + 1 ≠ n c)
    (hB : ∀ tk s, Bd3 k ka kf D t c m0 u tk s → B c m0 (i + 1) tk s) :
    Eventually (jConf D t c m0 γ).tr (fun s =>
      SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) s ∨
      FreeIn (D.rt.at γ.rt) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ) (jWr D True t.ClaimW c m0 γ) s
        (SegPost D True A t.ClaimW Q n B c m0 i γ st)) st := by
  have here : rspOf m0 = D.stk c.worker → Bd3 k ka kf D t c m0 u (γ.tok c.worker) st →
      SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) st := fun hstk hb =>
    seg_end h w hstk hA0 (fun _ h => h) (fun _ _ => rfl) (hB _ _ hb) fun he => absurd he hn
  rcases b with b | ⟨S, line, len, sv, nc, hcl, a, q, ht, hax, htmp, hal⟩
  · exact .done _ (.inl (here b.1.stk (.inl b)))
  rcases a.place with ⟨hz, hpc, hM⟩ | ⟨hne, hpc, hM, hcap⟩
  · -- the old capacity 0: the new block is alone
    refine .done _ (.inl (here S.stk (.inr ⟨S, line, len, sv, nc, q, hcl, ?_, a.rsp,
      Bare.of_scratchF a.scr, a.nums, hal, .inr ⟨hpc, hM, htmp, hax⟩⟩)))
    rw [ht]
    refine congrArg (List.cons _) ?_
    unfold lineTok
    exact ite_eq_right (by omega)
  · exact (copy_seg hkf h w hA0 hn hB S hcl a.rsp a.scr a.nums hne hpc hM hcap ht hax htmp hal).monoR
      fun _ hs => .inr hs

/-- **The segment from the return of `posix_memalign`.** -/
theorem grow_seg (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (hnull : ∀ st, ClaimNull (ReservePcsSeg.growCalls kf) st → D.stop st)
    (w : Here D c γ st.data.dmem) (b : Bd2 k ka kf D t c m0 u (γ.tok c.worker) st) {A : Prop} (hA0 : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop} (hn : i + 1 ≠ n c)
    (hB : ∀ tk s, Bd3 k ka kf D t c m0 u tk s → B c m0 (i + 1) tk s) :
    Eventually (jConf D t c m0 γ).tr (fun s => D.stop s ∨
      SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) s ∨
      FreeIn (D.rt.at γ.rt) (jRd D True (fun _ => Shared t D.job.data) t.ClaimW c m0 γ) (jWr D True t.ClaimW c m0 γ) s
        (SegPost D True A t.ClaimW Q n B c m0 i γ st)) st := by
  by_cases hax : (reg st.data .rax).setWidth 32 = 0
  · exact (grow_ok hkf h w (b.ok hax) hA0 hn hB).monoR fun _ hs => .inr hs
  rcases b with b | ⟨S, line, len, sv, nc, hcl, a, hno⟩
  · exact (grow_ok hkf h w (.inl b) hA0 hn hB).monoR fun _ hs => .inr hs
  have href : Host.refuses := (hno.resolve_right fun ⟨_, _, h, _⟩ => hax h).2.2
  -- no block: `handle_error`
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hR : ReservePcsSeg.Room (resOf k m0 (cellAt D c) line sv) st.data.dmem :=
    w.room h h0 S.stk (fun _ h => h) (fun _ _ => rfl) a.scr.2.2.2.2.2.2.2.2.2
  rcases a.place with ⟨-, hpc, hM⟩ | ⟨-, hpc, hM, hcap⟩
  · exact (ReservePcsSeg.null_new (C := jConf D t c m0 γ) hka hkf hpc a.rsp hM hax hR (acc_of h h0 S.pre.2.2.2.2.1) href).monoR
      fun s hs => .inl (hnull s hs)
  · exact (ReservePcsSeg.null_old (C := jConf D t c m0 γ) hka hkf hpc a.rsp hM hcap hax hR (acc_of h h0 S.pre.2.2.2.2.1) href).monoR
      fun s hs => .inl (hnull s hs)

/-- **At the return of `do_reserve_and_handle`**, reached from the memory `d`: the borrowed scratch has the new lines
`(q, nc)`, and the code wrote the claim's stack and its worker's cell. -/
structure Back379 [Host] (k : Nat) (D : Disp) (c : Claim) (m0 : MachineData) (len : Nat)
    (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (d : DataMem) (s : MachineState) : Prop where
  pc : s.pc = Host.addrOf (k + 379)
  rsp : rspOf s.data = rspOf m0 - 176#64 + 8#64
  regs : ∀ r, calleeSaved r = true → s.data.regs.get64 r = sv r
  df : s.data.df = false
  scr : ScratchF s.data.dmem (cellAt D c) (q, nc.toNat) (2 ^ 64 - 1) len
  kept : Kept d s.data.dmem
  low : ∀ o, 128 ≤ o → o < 312 →
    s.data.dmem.get? (gb m0 + BitVec.ofNat 64 o) = d.get? (gb m0 + BitVec.ofNat 64 o)
  same : SameOutside d s.data.dmem fun a => scratchRet m0 D.S a ∨ InRange (cellAt D c) scratchCellBytes a

/-- **The rest of `do_reserve_and_handle`.** -/
theorem back_run (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (w : Here D c γ st.data.dmem) (S : Still D t c m0 u st.data.dmem) (ht : γ.tok c.worker = [(q, 64 * nc.toNat)])
    (G : Grown k ka kf t m0 (cellAt D c) line len sv nc q st) :
    Eventually (jConf D t c m0 γ).tr (Back379 k D c m0 len sv nc q st.data.dmem) st := by
  have hroom := h.room
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local S.stk w.claim hq
  have hcn : NoWrap (cellAt D c) scratchCellBytes := G.bare.2.2.2.2
  have hap : ∀ q, InRange (cellAt D c) scratchCellBytes q → ¬ scratchRet m0 D.S q := fun q hq hq' =>
    h.ok.cell_loc w.claim.2.2 hq (loc hq')
  have hR : ReservePcsSeg.Room (resOf k m0 (cellAt D c) line sv) st.data.dmem :=
    w.room h h0 S.stk (fun _ h => h) (fun _ _ => rfl) hcn
  have hb : (q, 64 * nc.toNat) ∈ γ.tok c.worker := by
    rw [ht]
    exact List.mem_singleton_self _
  obtain ⟨b1, b2, b3, -⟩ := w.ghost.1.2.1.2.2 _ (w.ghost.2.1 _ w.claim.2.2 _ hb)
  have run : Eventually (jConf D t c m0 γ).tr
      (ReservePcsSeg.Done (resOf k m0 (cellAt D c) line sv) nc q st.data.dmem) st := by
    rcases G.place with ⟨hpc, hM⟩ | ⟨hpc, hM, htmp, hax⟩
    · exact ReservePcsSeg.finish_old hka hkf hpc G.rsp hM hR (acc_of h h0 S.pre.2.2.2.2.1)
    · exact ReservePcsSeg.finish_new hka hkf hpc G.rsp hM htmp hax b3 hR (acc_of h h0 S.pre.2.2.2.2.1)
  refine run.monoR fun s R => ?_
  have hsame : SameOutside st.data.dmem s.data.dmem fun a =>
      ReservePcsSeg.Span (gb m0) 88 112 a ∨ ReservePcsSeg.Span (cellAt D c + 8#64) 0 16 a := R.same
  have s1 : ∀ a, ReservePcsSeg.Span (gb m0) 88 112 a → scratchRet m0 D.S a := by
    rintro a ⟨o, -, h2, rfl⟩
    exact gb_stk h0 (by omega) (by omega)
  have s2 : ∀ a, ReservePcsSeg.Span (cellAt D c + 8#64) 0 16 a → InRange (cellAt D c) scratchCellBytes a := by
    rintro a ⟨o, -, h2, rfl⟩
    exact LocalJob.inRange_add (k := 8) (by unfold scratchCellBytes; omega) (by decide)
  have hle := G.nums.le
  have hfew := G.nums.few
  have hen := G.nums.enough
  have hscr : ScratchF s.data.dmem (cellAt D c) (q, nc.toNat) (2 ^ 64 - 1) len := by
    refine G.bare.fill R.kept (fun o ho h' => hsame _ fun h2 => ?_) R.cap.wordAt ?_ (by simp only; omega) G.align b2
      fun i hi => R.kept _ (b1 i hi)
    · rcases h2 with h2 | h2
      · exact hap _ (inRange_self ho) (s1 _ h2)
      · obtain ⟨o', -, h3, e⟩ := h2
        rw [ProverAsm.Runtime.add_ofNat_add] at e
        have := ReservePcsSeg.off_inj (by unfold scratchCellBytes at ho; omega) (by omega) e
        omega
    · have e := R.ptr.wordAt
      have e8 : (resOf k m0 (cellAt D c) line sv).cell + 8#64 = cellAt D c + 16#64 := by
        show cellAt D c + 8#64 + 8#64 = _
        rw [BitVec.add_assoc]
        rfl
      rwa [e8] at e
  refine ⟨R.pc.trans (Int64.ofBitVec_toBitVec _), R.rsp.trans (gb_fr m0 8), R.sv, R.df, hscr, R.kept,
    fun o h1 h2 => hsame _ fun h' => ?_, hsame.mono fun a ha => ha.imp (s1 a) (s2 a)⟩
  rcases h' with h' | h'
  · exact ReservePcsSeg.not_span (.inr (by omega)) (by omega) (by decide) h'
  · exact hap _ (s2 _ h') (gb_stk h0 (by omega) h2)

/-- **The closure's call from the memory with the borrow flag 0**, at the return of `do_reserve_and_handle`. -/
theorem unflag_rest (h : Site D t) (w : Here D c γ st.data.dmem) (S : Still D t c m0 u st.data.dmem)
    (ht : γ.tok c.worker = [(q, 64 * nc.toNat)]) (hpos : 0 < nc.toNat) {s : MachineState}
    (R : Back379 k D c m0 len sv nc q st.data.dmem s) :
    Rest D t c m0 γ (q, nc.toNat) (unflag s.data.dmem (cellAt D c)) := by
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local S.stk w.claim hq
  have hk : Kept st.data.dmem (unflag s.data.dmem (cellAt D c)) := fun p hp => unflag_kept p (R.kept p hp)
  have hs : SameOutside st.data.dmem (unflag s.data.dmem (cellAt D c)) (jWr D True t.ClaimW c m0 γ) := fun p hp =>
    (unflag_off fun h' => hp (.inr (.inr (.inl ⟨trivial, flag_cell h'⟩)))).trans
      (R.same p fun h' => hp (h'.elim (fun h' => .inr (.inl h')) fun h' => .inr (.inr (.inl ⟨trivial, h'⟩))))
  have hff := fun q (hq : jWr D True t.ClaimW c m0 γ q) => w.foot h S.stk hq
  refine ⟨w.claim, S.pre, S.stk, LocalJob.ghostOk_congr w.ghost (fun q hq => hs q fun h => (hff q h).2.2.1 hq) hk
    fun l hl i hi => hs _ fun h => (hff _ h).2.2.2 l hl i hi (BarFix.self _), fun p h1 h2 => ?_, w.hands, w.fresh,
    fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨p1, p2, p3⟩ := w.solid p h1 h2
    exact ⟨hk p p1, p2, p3⟩
  · obtain ⟨b1, -, -, -, b5⟩ := h.bytes p (.inl hp)
    have hc : ¬ InRange (cellAt D c) scratchCellBytes p := b5 _ w.claim.2.2
    exact (unflag_off fun h' => hc (flag_cell h')).trans
      ((R.same p fun h' => h'.elim (fun h' => b1 (loc h')) hc).trans (S.mem p hp))
  · refine (R.scr.setFlag unflag_kept (R := InRange (cellAt D c) 8) (fun p hp => unflag_off hp) (fun i h8 hi hin => ?_)
      unflag_word).scratchAt
    unfold InRange at hin
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at hin
    unfold scratchCellBytes at hi
    omega
  · rw [ht, lineTok_block hpos]

/-- **The cut after `do_reserve_and_handle` as a cut of that call.** -/
theorem c379_at2 (h : Site D t) (w : Here D c γ st.data.dmem) (S : Still D t c m0 u st.data.dmem)
    (hcl : Caller k D t c m0 u len sv st.data.dmem) (hN : Nums t line len nc)
    {s : MachineState} (R : Back379 k D c m0 len sv nc q st.data.dmem s)
    (r : Rest D t c m0 γ (q, nc.toNat) (unflag s.data.dmem (cellAt D c))) {x : Ctx}
    (hxe : x = jctx D t c m0 γ.rt (q, nc.toNat) u (unflag s.data.dmem (cellAt D c))) :
    NativeRustcX64.word (unflag s.data.dmem (cellAt D c)) (rspOf m0) = r16 m0 ∧
      ∃ g, At2 k x.m0 176 x.Out (Hh x) c379 (PG x 69 (q, nc.toNat)) g s (rtRel x.Rel) := by
  subst hxe
  have hx := jctx_ok h r u
  have hroom := h.room
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local S.stk w.claim hq
  have hcn : NoWrap (cellAt D c) scratchCellBytes := R.scr.2.2.2.2.2.2.2.2.2
  have hcm : Mapped s.data.dmem (cellAt D c) scratchCellBytes := R.scr.2.2.2.2.2.2.2.2.1
  have hsh : ∀ p, Shared t D.job.data p ∨ InRange t.out (8 * t.outLen) p →
      s.data.dmem.get? p = st.data.dmem.get? p ∧
      (unflag s.data.dmem (cellAt D c)).get? p = s.data.dmem.get? p := fun p hp => by
    obtain ⟨b1, -, -, -, b5⟩ := h.bytes p hp
    have hc : ¬ InRange (cellAt D c) scratchCellBytes p := b5 _ w.claim.2.2
    exact ⟨R.same p fun h' => h'.elim (fun h' => b1 (loc h')) hc, unflag_off fun h' => hc (flag_cell h')⟩
  have hsf : SameOutside (unflag s.data.dmem (cellAt D c)) s.data.dmem (InRange (cellAt D c) 8) := fun p hp =>
    (unflag_off hp).symm
  have hkf : Kept (unflag s.data.dmem (cellAt D c)) s.data.dmem := fun p hp => by
    by_cases hin : InRange (cellAt D c) 8 p
    · exact LocalJob.mapped_at hcm (flag_cell hin)
    · rwa [unflag_off hin] at hp
  obtain ⟨g, hG, hV, h69, h70, hret⟩ := hcl
  have ha : Anch k m0 (r16 m0) c379 g s := by
    have e : s = ⟨s.data, Host.addrOf (k + 379)⟩ := by
      show (⟨s.data, s.pc⟩ : MachineState) = _
      rw [R.pc]
    rw [e]
    exact hret s.data R.regs R.rsp (own_from R.low fun p hp => (hsh p (.inl hp)).1) hcm
  -- the return address is off the cell
  have hw : NativeRustcX64.word (unflag s.data.dmem (cellAt D c)) (rspOf m0) = r16 m0 := by
    have hoff : ∀ i < 8, (unflag s.data.dmem (cellAt D c)).get? (rspOf m0 + BitVec.ofNat 64 i) =
        s.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) := fun i hi => unflag_off fun h' => by
      exact h.ok.cell_loc w.claim.2.2 (flag_cell h') (loc (ret_stk h0 (by omega) hi))
    have hmap : Mapped s.data.dmem (rspOf m0) 8 := fun i hi =>
      R.kept _ (w.foot h S.stk (.inr (.inl (ret_stk h0 (by omega) hi)))).2.1
    have e := ReservePcsSeg.W8.of_ret (m := { m0 with dmem := s.data.dmem }) hmap
    rw [retOf_eq_word, Int64.toBitVec_ofBitVec] at e
    exact (word_of_w8 (e.move hoff)).trans (ha.word movable_c379)
  refine ⟨hw, g, ?_⟩
  have hlen : (g 69).toNat = len := by
    rw [h69]
    exact reg_small (by have := hN.short; have := h.chunk_le w.claim; omega)
  have e30 : (g 30).toNat = u := hG.2.2.2.2.2.2
  have esi : (reg m0 .rsi).toNat = c.start := r.pre.2.1
  have edx : (reg m0 .rdx).toNat = c.stop := r.pre.2.2.1
  -- the runtime, the scratch borrowed
  have hnow : RtNow (jctx D t c m0 γ.rt (q, nc.toNat) u (unflag s.data.dmem (cellAt D c)))
      { s.data with dmem := unflag s.data.dmem (cellAt D c) } :=
    hx.rtNow (kept0 hx) (Kept.toRel fun _ h => h) (R := fun _ => False) (fun _ _ => rfl) fun _ h => h.elim
  obtain ⟨l, len', hIn⟩ := (rtNow_iff hx).mp hnow
  obtain ⟨_, _, hF, _⟩ := id hIn
  obtain rfl : l = (q, nc.toNat) := line_eq r.cellAt hF fun _ _ => rfl
  have hIn1 := RtIn.frame' (d' := s.data) hx hIn hkf hsf (fun p hp => .inr (.inr (flag_cell hp))) R.scr
  have hb8 : (c379.envAt k g s.data).regions[8]? = some (cellAt D c, 40) := by
    show some (g 29, 40) = _
    rw [show g 29 = cellAt D c from hG.2.2.2.2.1]
  refine ha.cut movable_c379 rfl hx rfl (j := 14) rfl (by decide) (fun _ => hG) (fun _ => hV) hkf hsf hw
    (fun a ha => ⟨(8, 0, 40), by simp [c379, base], cellAt D c, 40, hb8, ?_⟩)
    ⟨⟨hG, hV, ?_, ?_, ?_, fun p hp a ha _ => ?_, R.df⟩, ?_, ?_, ?_, hN.enough⟩
  · have hcn' : (cellAt D c).toNat + 40 ≤ 2 ^ 64 := hcn
    have ha8 : InRange (cellAt D c) 8 a := ha
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at ha8
    show (cellAt D c).toNat + 0 ≤ a.toNat ∧ a.toNat < (cellAt D c).toNat + 40
    omega
  · show (reg m0 .rsi).toNat ≤ (g 30).toNat
    rw [esi, e30]
    exact S.lo
  · show (g 30).toNat < (reg m0 .rdx).toNat
    rw [edx, e30]
    exact S.hi
  · intro i h1 h2 j hj
    have h1 : c.start ≤ i := by rw [← esi]; exact h1
    have h2 : i < u := by rw [← e30]; exact h2
    have hj : j < t.chunk := hj
    show BytesAt s.data.dmem (t.outAddr i j) (t.tileBytes (unflag s.data.dmem (cellAt D c)) i j)
    rw [tile_same (d := D.mem) h.geom (fun p hp => r.mem p (.inl ⟨_, List.mem_cons_self, hp⟩))
      (Nat.lt_of_lt_of_le (Nat.lt_trans h2 S.hi) (Nat.le_trans w.claim.2.1 h.tasks)) hj]
    intro b hb
    have hb8 : b < 8 := by rwa [TCapture.length_tileBytes] at hb
    exact (hsh _ (.inr (h.out w.claim ⟨i, h1, Nat.lt_trans h2 S.hi, TCapture.word_tile hj hb8⟩))).1.trans
      (S.done i h1 h2 j hj b hb)
  · have hq : Shared t D.job.data a :=
      ro_shared (c := c) (σ := γ.rt) (line := (q, nc.toNat)) (u := u) (d := unflag s.data.dmem (cellAt D c)) r.pre.1
        ⟨p, hp, ha⟩
    exact (hsh a (.inl hq)).2.symm
  · show (g 69).toNat * 8 < t.chunk
    rw [hlen]
    exact hN.short
  · rw [hlen]
    exact h70
  · rw [hlen]
    exact hIn1

/-- **The segment from the new block alone in the worker's hands** to the tile's end: the next tile's head, or the
claim's return. -/
theorem end_seg (hp : NativeRustcX64.Placed code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (h : Site D t)
    (w : Here D c γ st.data.dmem) (b : Bd3 k ka kf D t c m0 u (γ.tok c.worker) st) {A : Prop} (hA0 : ¬ A)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {n : Claim → Nat} {i : Nat}
    {B : Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hB : ∀ tk s, Nx k D t c m0 (u + 1) tk s → B c m0 (i + 1) tk s)
    (hQ : ∀ s, Nx k D t c m0 (u + 1) (γ.tok c.worker) s → i + 1 = n c → Q c [] s.data.dmem) :
    Eventually (jConf D t c m0 γ).tr (fun s => SegPost D True A t.ClaimW Q n B c m0 i γ st (fun _ => False) s) st := by
  rcases b with b | ⟨S, line, len, sv, nc, q, hcl, ht, G⟩
  · exact .done _ (seg_end h w b.1.stk hA0 (fun _ h => h) (fun _ _ => rfl) (hB _ _ b) (hQ _ b))
  have hpos : 0 < nc.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_le G.nums.few G.nums.enough)
  refine (back_run hka hkf h w S ht G).bindR fun s R => ?_
  have r := unflag_rest h w S ht hpos R
  obtain ⟨hw, g, hA⟩ := c379_at2 h w S hcl G.nums R r rfl
  have hjw : ∀ a, scratchRet m0 D.S a ∨ InRange (cellAt D c) scratchCellBytes a → jWr D True t.ClaimW c m0 γ a :=
    fun a ha => ha.elim (fun ha => .inr (.inl ha)) fun ha => .inr (.inr (.inl ⟨trivial, ha⟩))
  -- the claim at the start of that call
  have b0 : Base D t c m0 u (γ.tok c.worker) ⟨{ s.data with dmem := unflag s.data.dmem (cellAt D c) }, s.pc⟩ := by
    refine Still.base (S.move (fun p hp => (r.mem p hp).trans (S.mem p hp).symm) fun p hp => ?_) R.df
      ⟨_, r.cellAt, r.tok⟩
    obtain ⟨b1, -, -, -, b5⟩ := h.bytes p (.inr (h.out w.claim hp))
    have hc : ¬ InRange (cellAt D c) scratchCellBytes p := b5 _ w.claim.2.2
    exact (unflag_off fun h' => hc (flag_cell h')).trans (R.same p fun h' => h'.elim (fun h' =>
      b1 (LocalJob.scratch_local S.stk w.claim h')) hc)
  have run := run_writes (rt := D.rt.loose) (reserved_out hp h r S.lo S.hi rfl hA)
  refine Eventually.monoR run fun s' ⟨ho, hs⟩ => ?_
  have hs0 : SameOutside (unflag s.data.dmem (cellAt D c)) s'.data.dmem (jWr D True t.ClaimW c m0 γ) := fun p hp =>
    (hs p hp).trans (unflag_off fun h' => hp (hjw p (.inr (flag_cell h')))).symm
  obtain ⟨hx1, hk⟩ := tile_next b0 h r S.hi hw ho hs0
  exact seg_end h w S.stk hA0 (fun p hp => hk p (unflag_kept p (R.kept p hp)))
    (fun p hp => (hs p hp).trans (R.same p fun h' => hp (hjw p h'))) (hB _ _ hx1) (hQ _ hx1)

end

end

#guard_axioms grow_ok
#guard_axioms grow_seg
#guard_axioms end_seg

end ProverX64V3Clmul.Ntt.Transpose
