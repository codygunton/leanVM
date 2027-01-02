module

public import ProverAsm.Whir.Rec.Kit.Callee
public import ProverAsm.Runtime.X64.DispSite.Rt
import ProverAsm.Heavy

/-!
# A dispatch inlined in a function's body: its start, at a cut

The state `m` at a cut is the one of `CallKept`, RSP `F` below the entry's. Before the publication the code sets `IN_TASK` and may call, so the memory `s` at the publication differs from `m` in `IN_TASK`'s byte and
below RSP (`Begun`).

- `TaskOff`: where `IN_TASK` is, besides what `Home` says.
- `opens_off`: the bytes that may differ are none of the runtime's, the pool's or the threads'.
- `begun_pt`: `s` is a state before a dispatch (`Pt`), for the machine `atTop m0 m`: the memory at the cut, RSP just below the entry's return address, so that the whole frame is in its stack.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where `IN_TASK` is**, besides what `Home` says: no dispatch reads its byte as the pool's or a static, no GOT slot has it, and no word that only the threads read. And the panic counter does not wrap around. -/
structure TaskOff [Kraken.Labels] (T : Nat) (pool wp tb cell : BitVec 64) (m0 : MachineData) : Prop where
  reads : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel)
  got : GotApart (tb + addrOf inTaskDtpoffLabel) 1
  ro : 2 ≤ T → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)
  count : NoWrap (addrOf globalPanicCountLabel) 8

/-- The bytes that the code writes before the publication, or its callee: `IN_TASK`'s, and the `Sr` bytes of stack below the frame, `F` bytes. -/
def Opens [Kraken.Labels] (Sr F : Nat) (tb : BitVec 64) (m0 : MachineData) (q : BitVec 64) : Prop :=
  q = tb + addrOf inTaskDtpoffLabel ∨ ((rspOf m0).toNat - F - Sr ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - F)

/-- **From the cut `m` to the start `s` of the dispatch.** -/
structure Begun [Kraken.Labels] (Sr F : Nat) (tb : BitVec 64) (m0 m s : MachineData) : Prop where
  kept : Kept m.dmem s.dmem
  same : SameOutside m.dmem s.dmem (Opens Sr F tb m0)

/-- The machine at the cut `m` with RSP just below the entry's return address. -/
def atTop (m0 m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m0 - 8#64) }

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr Sd F : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m s : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {q : BitVec 64} {ts : List (BitVec 64 × Nat)}

local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0
local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc

theorem gotApart_of (h : ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) : GotApart q 1 := fun l hl i hi hin ↦ h l hl i hi (BarFix.one hin).symm

/-- **The bytes that may differ** are data memory at the cut, none of the runtime's, none of the pool's or its threads', and in no GOT slot. -/
theorem opens_off (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (hq : Opens Sr F tb m0 q) :
    (m.dmem.get? q).isSome ∧ ¬ RtMem σ' T lines' m.dmem q ∧ ¬ PoolByte σ T pool wp cell sc m0 q ∧ GotApart q 1 ∧ (2 ≤ T → ¬ ThreadRo q) := by
  rcases hq with rfl | hq
  · refine ⟨by simpa using h.inTask.1 0 (by decide), fun hx ↦ (h.back hx).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_cons_of_mem _ hr, hin⟩, ?_, t.got, t.ro⟩
    rintro (hx | hx | ⟨i, hi, hx⟩)
    · exact t.reads hx
    · exact H.task_shared t.reads (.inr hx)
    · obtain ⟨r, hr, hin⟩ := cell_region hi hx
      exact H.taskOff.2 ⟨r, List.mem_append_left _ hr, hin⟩
  · have hq : scratchRet m0 S q := H.stkR.mpr (by omega)
    exact ⟨h.stk_map H hq, h.stk_rt H hq, fun hx ↦ (H.poolByte hx).1 hq, gotApart_of fun l hl i hi e ↦ H.rt.2.2.2.2.2 l hl i hi (e ▸ hq), fun h2 hx ↦ (H.threadRo h2 q hx).1 hq⟩

/-- The runtime's memory is the same at the start. -/
theorem begun_rt (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (b : Begun Sr F tb m0 m s) : RtMem σ' T lines' s.dmem q ↔ RtMem σ' T lines' m.dmem q := by
  have e : (s.dmem.get? q).isNone ↔ (m.dmem.get? q).isNone := by
    by_cases ho : Opens Sr F tb m0 q
    · have h1 := (opens_off H h t hSr ho).1
      exact iff_of_false (not_none_of_some (b.kept q h1)) (not_none_of_some h1)
    · rw [b.same q ho]
  unfold RtMem
  rw [e]

theorem inRange_byte {q : BitVec 64} : InRange q 1 q := by unfold InRange; rw [BitVec.sub_self]; decide

/-- A byte that the pool reads is the same at the start. -/
theorem begun_pool (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (b : Begun Sr F tb m0 m s)
    (hq : PoolReads pool wp T cell sc.tbs sc.off m.dmem q ∨ IdMem T sc.tbs q ∨ 2 ≤ T ∧ LateMem σ' T sc.tbs q) : s.dmem.get? q = m.dmem.get? q :=
  b.same q fun ho ↦ (opens_off H h t hSr ho).2.2.1 (h.pool_back hq)

/-- The pool's memory is the same at the start. -/
theorem begun_poolMem (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (b : Begun Sr F tb m0 m s) : PoolMem pool wp T s.dmem q ↔ PoolMem pool wp T m.dmem q :=
  ProverX64V3Clmul.Runtime.poolMem_congr_of (fun h2 _ hq ↦ begun_pool H h t hSr b (.inl (.inl (.inl ⟨h2, .inr (.inl hq)⟩)))) q

/-- **The runtime and the pool at the start.** -/
theorem begun_ready (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (b : Begun Sr F tb m0 m s) :
    _root_.ProverAsm.Runtime.RtAt rt σ' s.dmem ∧ PoolReady σ' T pool wp cell { sc with lines := lines' } s.dmem := by
  obtain ⟨freed, hf, hD, hK⟩ := h.run
  have hk := hD.keep b.kept b.same (fun q ho ↦ ⟨fun hx ↦ (opens_off H h t hSr ho).2.1 (.inl hx), fun hx ↦ (opens_off H h t hSr ho).2.2.1 (h.pool_back (.inl hx))⟩)
    (fun l hl i hi ho ↦ (opens_off H h t hSr ho).2.2.2.1 l hl i hi inRange_byte) fun q hq ho ↦ (opens_off H h t hSr ho).2.2.1 (h.pool_back (.inr (.inl hq)))
  exact ⟨hk.1, hk.2.2.1⟩

/-- The cut, as one whose RSP is just below the entry's return address. -/
theorem atTop_kept (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (hS : 48 ≤ S) : Kept' 8 blocks ps m0 σ' lines' own (atTop m0 m) :=
  h.walk H hS (W := fun _ ↦ False) (by simp [rspOf, atTop, get64_set64_self]) rfl (fun _ hq ↦ hq) (fun _ _ ↦ rfl) fun _ hq ↦ hq.elim

/-- **The machine at the top of the frame is an entry** for the pool's lemmas. -/
theorem atTop_entry (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (hS : 48 ≤ S) (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) {vt : BitVec 64} (hvt : (vt, vtableCall + 8) ∈ ts) :
    EntryOk rt (S - 8) σ' T pool wp cell { sc with lines := lines' } [] vt (atTop m0 m) := by
  have h8 := atTop_kept H h hS
  have hL : Lent S (S - 8) ps own m0 (atTop m0 m) [] := fun _ hr ↦ absurd hr List.not_mem_nil
  refine ⟨h8.rtPre H (Nat.le_refl _) (by omega), h.ready, hL.sharedApart H h8 hS (Nat.le_refl _) (by omega) (ts := []) (R.sub fun _ hr ↦ absurd hr List.not_mem_nil),
    fun q hq ↦ h8.scr_stack H (Nat.le_refl _) (by omega) hq, fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil, fun q hq ↦ ?_⟩
  obtain ⟨-, n2, n3, n4, -, n6⟩ := R.now H h ⟨_, hvt, BarFix.sub hq (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩
  exact ⟨n2, n3, fun hx ↦ n6 (stk_ret H (h8.callee_ret H (Nat.le_refl _) (by omega) hx)), fun ⟨r, hr, hin⟩ ↦ n4 ⟨r, by rwa [List.append_nil] at hr, hin⟩⟩

/-- The stack that the machine at the top of the frame has. -/
theorem atTop_stk (H : Home') (hS : 48 ≤ S) : scratchRet (atTop m0 m) (S - 8) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  have h1 := H.rsp
  have e : rspOf (atTop m0 m) = rspOf m0 - BitVec.ofNat 64 8 := by simp [rspOf, atTop, get64_set64_self]
  have e1 := H.sub (n := 8) (by omega)
  have e2 : (rspOf (atTop m0 m) - BitVec.ofNat 64 (S - 8)).toNat = (rspOf m0).toNat - S := by
    rw [e, toNat_sub_of_le _ _ (by rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  unfold scratchRet
  rw [inRange_iff (by rw [e2]; omega), e2]
  omega

/-- **The start of a dispatch is a state before the publication.** -/
theorem begun_pt {C : SiteC} (H : Home') (h : Kept' F blocks ps m0 σ' lines' own m) (t : TaskOff T pool wp tb cell m0) (hSr : Sr + F ≤ S) (b : Begun Sr F tb m0 m s) (hT : 2 ≤ T) (hF : F % 16 = 8) (hN : C.N ≤ F)
    (hSd : Sd + drainFrame + 8 + F ≤ S) (hkn : C.kn = []) (R : RoAt S σ T pool wp tb cell sc blocks ps m0 ts) (hvt : (addrOf C.vt, vtableCall + 8) ∈ ts) :
    Pt C rt (S - 8) σ' T pool wp cell { sc with lines := lines' } (atTop m0 m) (rspOf m0 - BitVec.ofNat 64 F) Sd lines' σ' s := by
  have hdr : drainFrame = 128 := rfl
  have h1 := H.rsp
  have eF := H.sub (n := F) (by omega)
  have hS : 48 ≤ S := by omega
  obtain ⟨hrt, hP⟩ := begun_ready H h t hSr b
  have hW := (hP.1.2.1 hT).pool
  have hnw := hW.2.2.2.2.2.2.2.2.2.2.1
  have same := fun {q} hq ↦ begun_pool (q := q) H h t hSr b hq
  refine ⟨hT, ⟨rt, atTop_entry H h hS R hvt⟩, by omega, by omega, ?_, fun q h1 h2 ↦ (atTop_stk H hS).mpr (by omega), ?_, fun _ hb _ _ ↦ hb, hrt, hP.1.2.2.2.1, PoolIdle.of_pre (hP.1.2.1 hT), fun q hq ↦ ?_, fun q hq ↦ ?_,
    ?_, fun x hx ↦ absurd (hkn ▸ hx) List.not_mem_nil⟩
  · have := H.align
    omega
  · refine CallSince.write b.kept hnw (fun q hq ↦ same (.inl (.inl (.inl ⟨hT, hq.elim (fun hq ↦ .inl (BarFix.sub hq (by decide) (by decide))) fun hq ↦ .inr (.inl hq)⟩)))) fun q ⟨i, h0, hi, hq⟩ ↦ ?_
    exact same (.inr (.inl ⟨i, h0, hi, by rwa [← (hP.1.2.2.2.1 i hi).2.2.2.2.1]⟩))
  · rcases hq with hq | hq | hq | hq
    · exact same (.inl (.inl (.inr (by rcases hq with hq | hq | hq; exacts [.inl hq, .inr (.inl hq), .inr (.inr (.inl hq))]))))
    · exact b.same q fun ho ↦ (opens_off H h t hSr ho).2.2.2.2 hT hq
    · refine b.same q fun ho ↦ ?_
      obtain ⟨-, -, -, -, -, n6⟩ := R.now H h ⟨_, hvt, BarFix.sub hq (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩
      exact ho.elim (R.free q ⟨_, hvt, BarFix.sub hq (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩).2.2.2 fun ho ↦ n6 (H.stkR.mpr (by omega))
    · exact same (.inl (.inl (.inr (.inr (.inr (.inr hq))))))
  · exact (R.now H h ⟨_, hvt, BarFix.sub hq (Nat.le_refl _) (show vtableCall + 8 ≤ 2 ^ 32 by decide)⟩).2.2.2.2.1
  · exact t.count

end

#guard_axioms begun_pt

end ProverAsm.Bus.X64.Balance.Leaves
