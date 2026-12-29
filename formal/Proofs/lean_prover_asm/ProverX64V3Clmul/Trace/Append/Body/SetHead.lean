module

public import ProverX64V3Clmul.Trace.Append.Body.SetPool
public import ProverX64V3Clmul.Trace.Append.Body.SetPub

/-!
# The `SET` table's pooled head: what its lock, guard and window take, from the call's state (x86-64)

`SetPool.lean`'s instances (`set_lock`, `set_guard`) and the window's head (`set_open`) take the walks' environments' validity,
`POOL`'s word, the task count at `F + 24` and the window's `WinPre` as hypotheses. Here they are derived from what the call carries at
the `SET` table's `POOL` test: `AppendCallSite` at the entry `m`, and `PoolWayNew rt C m σ l d` at the memory `d` there. Nothing is
assumed of the frame, the `Pool` or the count but what these give.

- The `Pool`'s 640 bytes are mapped at `d` (`pool_mapped`): mapped at the entry (`EntryOk.poolBytes_mapped`), not `Loose` there
  (`EntryOk.shared`: not the runtime's, in no scratch and no region of the call), so kept (`PoolWayNew.since.kept`).
- `POOL`'s 12 bytes are the entry's at `d` (`PoolWayNew.stat`, `Statics`), mapped there (`AppendCallPre.fixed`), its word the pool
  (`PoolAt` at the entry): `poolStatic`, and `lock_hL0`.
- The frame `[F - 8, F + 168)` is mapped at `d` (`frame_mapped`): the call's stack (`AppendCallPre.low_scr`), kept since the entry
  (`stack_since`).
- `GLOBAL_PANIC_COUNT` is the entry's at `d`, mapped and `0` (`gpc_mapped`, `gpc_zero`).
- The count: the word at `F + 24` is carried to the window through the lock's and the guard's writes, which are the lock's word and
  the 8 bytes at `F + 160` (`count_win`).
- The environments' validity: `lock_wf` (at `d`), `guard_wf` and `win_wf` (at any memory that keeps `d` mapped), and the window's
  `WinPre C 160` from the guard's end (`set_winPre`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat}
  {d : DataMem}

/-- A byte the entry has mapped, not the runtime's there and in no scratch's region nor the call's, is mapped where `PoolWayNew`
holds. -/
theorem way_mapped (w : PoolWayNew rt C m σ l d) {q : BitVec 64} (hm : (m.dmem.get? q).isSome) (ho : ¬ C.σ.own q)
    (hn : ¬ InRegions ((⟨C.tbs, C.off, C.lines⟩ : ProverAsm.Statement.Commit.X64.Scratches).regions C.T ++ C.regs) q) :
    (d.get? q).isSome := by
  refine w.since.kept q ?_ hm
  rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨r, hr, hin⟩)
  · exact ho h1
  · exact isSome_not_isNone hm h1
  · exact hn ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
  · exact hn ⟨r, List.mem_append_right _ hr, hin⟩

/-- **The `Pool` mapped** where `PoolWayNew` holds. -/
theorem pool_mapped (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) :
    Mapped d C.p ProverAsm.Runtime.poolBytes := fun i hi ↦ by
  have hq : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem (C.p + BitVec.ofNat 64 i) :=
    Or.inl (Or.inl ⟨hT, .inl (inRange_off0 hi (by decide))⟩)
  have h' := (h.entry hT .xor).shared.2.2.2.1 _ hq
  exact way_mapped w ((h.entry hT .xor).poolBytes_mapped hT hq) h'.2.1 h'.2.2.2

/-- A static (`Statics`) byte: the entry's where `PoolWayNew` holds, mapped, off the call's stack. -/
theorem static_at (h : AppendCallSite rt S Sw Sd C m) (w : PoolWayNew rt C m σ l d) {q : BitVec 64} (hq : Statics q) :
    d.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ scratchRet m (S + 224) q := by
  have hF : (∃ t : Tbl, InRange (t.vt + BitVec.ofNat 64 vtableCall) 8 q) ∨ Statics q ∨ InRange C.it 1 q ∨
      InRange C.cell 8 q ∨ InRange (addrOf inTaskTlsld) 16 q := .inr (.inl hq)
  obtain ⟨h1, -, -, h4, -⟩ := h.fixed q (.inl (CallG.fixed_of hF))
  exact ⟨w.stat q (.inr (.inl hq)), h1, h4⟩

/-- **`POOL`'s 12 bytes** where `PoolWayNew` holds: mapped, the entry's; its word the pool. -/
theorem poolStatic (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) :
    Mapped d (addrOf poolLabel) poolStaticBytes ∧ WordAt d (addrOf poolLabel) 8 C.p.toNat := by
  have st : ∀ i < poolStaticBytes, d.get? (addrOf poolLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i) ∧ (m.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i)).isSome :=
    fun i hi ↦ have k := static_at h w (.inr (.inl (inRange_off0 hi (by decide)))); ⟨k.1, k.2.1⟩
  refine ⟨fun i hi ↦ by rw [(st i hi).1]; exact (st i hi).2, ?_⟩
  exact (h.pool hT).pool.1.of_agree fun i hi ↦ (st i (by unfold poolStaticBytes; omega)).1

/-- **The frame `[F - 8, F + 168)` mapped** where `PoolWayNew` holds: the call's stack, kept since the entry. -/
theorem frame_mapped (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) :
    Mapped d (C.F - 8#64) 176 := fun _ hi ↦
  (stack_since (md := { m with dmem := d }) (h.entry hT .xor) w.since
    (h.low_scr (frame_low h.frameFit hi))).1

/-- **`GLOBAL_PANIC_COUNT`** where `PoolWayNew` holds: the entry's, mapped. -/
theorem gpc_mapped (h : AppendCallSite rt S Sw Sd C m) (w : PoolWayNew rt C m σ l d) :
    Mapped d (addrOf globalPanicCountLabel) 8 := fun i hi ↦ by
  have k := static_at h w (.inr (.inr (inRange_off0 hi (by decide))))
  rw [k.1]; exact k.2.1

/-- The `Pool`'s bytes are off the frame; `GLOBAL_PANIC_COUNT`'s too. -/
theorem pool_notLow (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {q : BitVec 64}
    (hq : InRange C.p ProverAsm.Runtime.poolBytes q) : ¬ low C.F S q := fun hl ↦
  ((h.entry hT .xor).shared.2.2.2.1 q (Or.inl (Or.inl ⟨hT, .inl hq⟩))).1 (h.low_scr hl)

theorem gpc_notLow (h : AppendCallSite rt S Sw Sd C m) (w : PoolWayNew rt C m σ l d) {i : Nat} (hi : i < 8) :
    ¬ low C.F S (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun hl ↦
  (static_at h w (.inr (.inr (inRange_off0 hi (by decide))))).2.2 (h.low_scr hl)

/-! ## The environments -/

/-- **The attempt's environment is valid** at any machine whose memory is `d`. -/
theorem lock_wf (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) {ms : MachineData}
    (hd : ms.dmem = d) : (lockEnv C ms).WFRo := by
  subst hd
  obtain ⟨hmS, -⟩ := poolStatic h hT w
  have hnwP : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  have hap : Apart C.p ProverAsm.Runtime.poolBytes (addrOf poolLabel) poolStaticBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      ((h.pool hT).statics _ ⟨hT, .inl hin⟩).1 (.inr (.inl (inRange_ofLt hi)))
  refine Env.wf_of_ro (env := lockEnv C ms) ⟨⟨hmS, h.pub.poolNw⟩, ⟨pool_mapped h hT w, hnwP⟩, trivial⟩ ?_
  intro r' r'' b b' m' m'' hr hne h1 h2
  have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' : r'' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hr1 : r' = 1 := by
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
    · exact absurd (List.mem_singleton_self 0) hr
    · rfl
  subst hr1
  obtain rfl : r'' = 0 := by omega
  cases h1
  cases h2
  exact hap

/-- **`POOL`'s word in the attempt's environment** (`set_lock`'s `hL0`). -/
theorem lock_hL0 (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) {ms : MachineData}
    (hd : ms.dmem = d) : (lockEnv C ms).load 0 0 8 = C.p := by
  subst hd
  have hpw := (poolStatic h hT w).2
  have : (lockEnv C ms).load 0 0 8 = BitVec.ofNat 64 C.p.toNat :=
    eval_load (by show WordAt ms.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 C.p.toNat
                  rw [add_ofNat_zero]; exact hpw)
  rw [this, ofNat_toNat']

/-- **The guard's environment is valid** at any machine whose memory keeps `d`'s mapped bytes. -/
theorem guard_wf (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) {ms : MachineData}
    (hk : Kept d ms.dmem) : (guardEnv C ms).WFRo := by
  have hF : FrameFit S C.F := h.frameFit
  have hnwP : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  refine Env.wf_of_ro (env := guardEnv C ms)
    ⟨⟨fun i hi ↦ hk _ (frame_mapped h hT w i hi), hF.noWrap⟩, ⟨fun i hi ↦ hk _ (gpc_mapped h w i hi), h.pub.panicNw⟩,
      ⟨fun i hi ↦ hk _ (pool_mapped h hT w i hi), hnwP⟩, trivial⟩ ?_
  intro r' r'' b b' m' m'' hr hne h1 h2
  have hr3 : r' < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr3' : r'' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hr0 : r' = 0 := by
    rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with h0 | h0 | h0
    · exact h0
    · subst h0; exact absurd (List.mem_cons_self) hr
    · subst h0; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
  subst hr0
  cases h1
  rcases (show r'' = 1 ∨ r'' = 2 by omega) with rfl | rfl <;> cases h2
  · exact frame_apart hF (by decide) fun i hi ↦ gpc_notLow h w hi
  · exact frame_apart hF (by decide) fun i hi ↦ pool_notLow h hT (inRange_ofLt hi)

/-- **The `SET` window's environment is valid** (the frame read only) at any machine whose memory keeps `d`'s mapped bytes. -/
theorem win_wf (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) {ms : MachineData}
    (hk : Kept d ms.dmem) : (setWinEnv C ms).WFRo := by
  have hF : FrameFit S C.F := h.frameFit
  have hnwP : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  refine Env.wf_of_ro (env := setWinEnv C ms)
    ⟨⟨fun i hi ↦ hk _ (pool_mapped h hT w i hi), hnwP⟩, ⟨fun i hi ↦ hk _ (frame_mapped h hT w i hi), hF.noWrap⟩, trivial⟩ ?_
  intro r' r'' b b' m' m'' hr hne h1 h2
  have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h1).1
  have hr2' : r'' < 2 := (List.getElem?_eq_some_iff.mp h2).1
  have hr0 : r' = 0 := by
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
    · rfl
    · exact absurd (List.mem_singleton_self 1) hr
  subst hr0
  obtain rfl : r'' = 1 := by omega
  cases h1
  cases h2
  exact apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ pool_notLow h hT hin (frame_low hF hi)

/-- **`GLOBAL_PANIC_COUNT` is `0`** where `PoolWayNew` holds: the entry's (`NoPanic`), a static. -/
theorem gpc_zero (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) :
    WordAt d (addrOf globalPanicCountLabel) 8 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnp⟩ := (h.pool hT).pool
  exact (hnp : WordAt m.dmem (addrOf globalPanicCountLabel) 8 0).of_agree fun i hi ↦
    (static_at h w (.inr (.inr (inRange_off0 hi (by decide))))).1

/-! ## The count and the window's start -/

/-- **The count at the window**: the lock's and the guard's writes (`GuardedG C 160`: the lock's word and `F + 160`) leave the
word at `F + 24`. -/
theorem count_win (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {mL ms : MachineData} (g : GuardedG C 160 mL ms)
    {n : Nat} (hn : WordAt mL.dmem (slot C.F 24) 8 n) : WordAt ms.dmem (slot C.F 24) 8 n := by
  have hF : FrameFit S C.F := h.frameFit
  refine hn.of_agree fun i hi ↦ g.same _ ?_
  have hlow : low C.F S (slot C.F 24 + BitVec.ofNat 64 i) := slot_range_low hF (o := 24) (n := 8) (by omega)
    (inRange_off0 hi (by decide))
  rintro (hl | hs)
  · exact pool_notLow h hT (BarFix.sub hl (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)) hlow
  · have := hF.hi
    unfold InRange slot at hs
    bv_omega

/-- **The `SET` window's start** (`WinPre C 160`) at the guard's end `ms`, from the lock's machine `mL` (its memory `d`, RSP the
frame): the `Pool` mapped, its generation and workers' count (`PoolWayNew.len`) as at the lock but for the lock's word. -/
theorem set_winPre (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (w : PoolWayNew rt C m σ l d) {mL ms : MachineData}
    (hd : mL.dmem = d) (hspL : reg mL .rsp = C.F) (g : GuardedG C 160 mL ms) : WinPre C 160 mL ms := by
  have hF : FrameFit S C.F := h.frameFit
  have hpa := (h.pool hT).pool
  have hmapP := pool_mapped h hT w
  -- A `Pool` byte off the lock's word is as at the lock.
  have poolKeep : ∀ {o k i : Nat}, o + k ≤ 640 → o + k ≤ 536 ∨ 540 ≤ o → i < k →
      ms.dmem.get? (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = mL.dmem.get? (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun {o k i} ho hl hi ↦ g.same _ fun hw ↦ by
      have hin : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
        unfold InRange ProverAsm.Runtime.poolBytes; bv_omega
      rcases hw with hw | hw
      · unfold InRange poolDispatchLock at hw; bv_omega
      · exact pool_notLow h hT hin (slot_range_low hF (by omega) hw)
  have hlen : WordAt ms.dmem (C.p + BitVec.ofNat 64 poolWorkersLen) 8 C.T :=
    (hd ▸ w.len).of_agree fun i hi ↦ poolKeep (o := poolWorkersLen) (by decide) (by decide) hi
  have hgen : WordAt ms.dmem C.p 8 (wordOf mL.dmem C.p 8) := by
    have h0 : WordAt mL.dmem (C.p + BitVec.ofNat 64 0) 8 (wordOf mL.dmem C.p 8) := by
      rw [add_ofNat_zero]
      exact ⟨fun i hi ↦ by rw [hd]; exact hmapP i (by unfold ProverAsm.Runtime.poolBytes; omega), rfl⟩
    have := h0.of_agree fun i hi ↦ poolKeep (o := 0) (k := 8) (by decide) (by decide) hi
    rwa [add_ofNat_zero] at this
  have h24 : 24 * C.T < 2 ^ 64 := mul24_lt (by
    have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have winOff : ∀ q, WinW C.p q → ¬ InRange (slot C.F 160) 8 q := fun q hw hs ↦
    pool_notLow h hT hw.pool.1 (slot_range_low hF (by omega) hs)
  exact winPre_of g hspL (fun i hi ↦ g.kept _ (by rw [hd]; exact hmapP i hi)) hpa.2.2.2.1 hgen hlen h24 winOff

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.pool_mapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.poolStatic
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.frame_mapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.gpc_mapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.lock_wf
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.lock_hL0
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.guard_wf
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.win_wf
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.gpc_zero
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.count_win
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_winPre
