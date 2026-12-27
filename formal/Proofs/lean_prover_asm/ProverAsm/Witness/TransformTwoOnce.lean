module

public import ProverAsm.Witness.TransformTwo
public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverX64V3Clmul.Ntt.Transform.Whole
import ProverAsm.Heavy

/-!
# All premises of `transform_once` on the call's state hold together

`transform_preOnce_two` is `TransformPreOnce InHole` in the state of `TransformTwo.lean`: the trusted precondition, the
sink's code between the threads, the job's bytes off what the pool uses (`JobOff`, `InTaskOff`), and the caller's
memory (`CallerMem`). `transform_sink_two` has the premises of `TransformSpecOnce` beside it.

`transform_premises_two` joins them at the commitment's stack for `transform`. The sink's `ret` is one of `transform`'s
own code, so each host with that code has it.

The host stays a variable. `HostFacts` and `ThreadFacts` speak of its layout. The runtime's contracts are premises of
`transform_once` on the host, not on the state, and this file says nothing of them.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.RetSink
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit

public section

theorem inTask_index : inTaskTlsIndexLabel ∈ proveImage.tls := by decide +kernel

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {e : Int64} {S : Nat}

/-- The dispatcher's `IN_TASK` byte. -/
abbrev itT : BitVec 64 := tbE 0 + addrOf inTaskDtpoffLabel

omit [End] in
theorem it_at (hT : ThreadFacts C) : 0x30000000 ≤ itT.toNat ∧ itT.toNat < 0x30000098 := by
  have := task_at hT
  unfold itT
  omega

/-- It is `0`. -/
theorem it_clear (hF : HostFacts G C) (hT : ThreadFacts C) : (dT G C (esT e)).get? itT = some 0 := by
  have hi := it_at hT
  rw [dT_off (data_two e) (by unfold Area; omega) (by omega) (by omega)]
  have h : ProverAsm.Runtime.WordAt (dW G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 := (ready hF hT).inTask
  rw [tb_eq] at h
  obtain ⟨hm, hw⟩ := h
  have hm := hm 0 (by decide)
  have e0 : tbE 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = itT := BitVec.add_zero _
  rw [e0] at hm
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm
  rw [hb]
  have hw : (((dW G C).get? (tbE 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0)).getD 0).toNat * 256 ^ 0 + 0 = 0 :=
    hw
  rw [e0, hb] at hw
  have hw : b.toNat = 0 := by simpa using hw
  exact congrArg some (UInt8.toNat_inj.mp hw)

/-! ## Bytes that the call does not write -/

/-- A byte of the image that is of no static of the pool. -/
theorem image_caller (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {l : Label}
    (hl : ∀ s ∈ busyStatics, s.1 ≠ l) {q : BitVec 64} (h : Win l q) :
    CallerByte S sT 2 pE wE cellW (scW C) (aT e) (mT G C e) q ∧ q ≠ itT := by
  have hs : StackAt (mT G C e) S 0x200F0008 0x20100008 := stack_two hS
  have hq := win_low hF h
  have hb : ¬ Busy q := busy_win hl h hq.2
  refine ⟨⟨dT_some (data_two e) (by omega), fun ho => ?_, got_byte hF (by omega), fun h => ?_,
    fun h => hb (scratch_busy hT h), fun h => ?_, fun h => ?_, fun h => hb (busy_at hF hT (data_two e) h)⟩, fun h => ?_⟩
  · have := own_at ho
    omega
  · have := hs.inside h
    omega
  · have := rgN (A := 0x20002000) (n := 32) h (by decide)
    omega
  · have := win_rg h
    omega
  · have := it_at hT
    rw [← h] at this
    omega

/-- The stack argument's bytes. -/
theorem arg_caller (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {q : BitVec 64}
    (h : InRange (off (rspOf (mT G C e)) 8) 8 q) : CallerByte S sT 2 pE wE cellW (scW C) (aT e) (mT G C e) q := by
  have hs : StackAt (mT G C e) S 0x200F0008 0x20100008 := stack_two hS
  have hq := rgN (A := 0x20100010) (n := 8) h (by decide)
  have ha : Area q := by unfold Area; omega
  have hb : ¬ Busy q := fun h => busy_area (fun _ h => (win_low hF h).2) h ha
  refine ⟨dT_some (data_two e) (by omega), free_own hF (.inl ha), got_byte hF (by omega), fun h => ?_,
    fun h => hb (scratch_busy hT h), fun h => ?_, fun h => ?_, fun h => hb (busy_at hF hT (data_two e) h)⟩
  · have := hs.inside h
    omega
  · have := rgN (A := 0x20002000) (n := 32) h (by decide)
    omega
  · have := win_rg h
    omega

/-- `IN_TASK`'s byte. -/
theorem it_caller (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    CallerByte S sT 2 pE wE cellW (scW C) (aT e) (mT G C e) itT := by
  have hD := data_two e
  have hs : StackAt (mT G C e) S 0x200F0008 0x20100008 := stack_two hS
  have hq := it_at hT
  have self : ∀ n, 0 < n → InRange (tbE 0 + addrOf inTaskDtpoffLabel) n itT := fun n hn => by
    have h := ProverAsm.Runtime.inRange_add (a := tbE 0 + addrOf inTaskDtpoffLabel) (n := n) (i := 0) hn
    rwa [BitVec.add_zero] at h
  have hr := pool_readyT hF hT hD
  have hp := hr.1.2.1 (Nat.le_refl _)
  refine ⟨dT_some hD (by omega), fun ho => ?_, got_byte hF (by omega), fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_, ?_⟩
  · have := own_at ho
    omega
  · have := hs.inside h
    omega
  · obtain ⟨i, hi, h⟩ := scratch_at hT h
    exact local_ne hT (i := i) (j := 0) hi (by decide) scratch_mem inTask_mem
      (Ne.symm (locals_diff _ List.mem_cons_self).1) h (self 1 (by decide))
  · have := rgN (A := 0x20002000) (n := 32) h (by decide)
    omega
  · have := win_rg h
    omega
  · have word : ∀ {j : Nat}, j < 2 → ¬ InRange (tbE j + addrOf workerIdDtpoffLabel) 8 itT := fun {_} hj h =>
      local_ne hT hj (j := 0) (by decide) worker_mem inTask_mem (Ne.symm (locals_diff _ List.mem_cons_self).2) h
        (self 1 (by decide))
    have stat : ∀ {s : Label × Nat}, s ∈ busyStatics → ¬ InRange (addrOf s.1) s.2 itT := fun {_} hm h => by
      obtain ⟨s, -, h⟩ := static_win hF hm h
      have := win_low hF h
      omega
    rintro ((h | h | h | h | h) | ⟨j, hj, ⟨-, -, h, -⟩ | h⟩ | ⟨-, h⟩)
    · exact hp.itApart h
    · exact stat dispatch_mem.1 (Nat.lt_of_lt_of_le h (by decide))
    · exact stat dispatch_mem.2.1 (Nat.lt_of_lt_of_le h (by decide))
    · rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h
      exact word (by decide) h
    · exact stat dispatch_mem.2.2 h
    · exact absurd h (once_kept hD hj)
    · exact word hj h
    · exact (hr.2.2.2 (Nat.le_refl _)).1 (.inl h)

/-! ## The clauses -/

omit [Kraken.Labels] [End] in
/-- The bytes of the sink's `call` slot. -/
theorem slot_at {q : BitVec 64} (h : InRange ((aT e).sink.vtable + BitVec.ofNat 64 vtableCall) 8 q) :
    0x20006028 ≤ q.toNat ∧ q.toNat < 0x20006030 := rgN (A := 0x20006028) (n := 8) h (by decide)

/-- **The scratches and the vtables against all that is written.** -/
theorem dispatch_off (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    DispatchOff S sT 2 pE wE (scW C) (mT G C e) where
  scr _ hq := (stack_two (G := G) (C := C) (e := e) hS).scratch hF hT hq
  vt _ v hv q h := by
    obtain ⟨hl, hw⟩ := vt_win hF hv h
    have hc := (image_caller (e := e) hF hT hS hl.2.1 hw).1
    exact ⟨hc.own, hc.stack, hc.scr, hc.source, fun h => hc.pool (.inl (.inl h)), fun h =>
      busy_win hl.2.1 hw (win_low hF hw).2 (late_busy hF hT h)⟩

/-- **The job against all that `transform` writes and its claims read.** -/
theorem job_off (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    JobOff S sT 2 pE wE cellW (scW C) (aT e) (jT G C e) (retJ aJ) HT (mT G C e) := by
  have hD := data_two e
  have hs : StackAt (mT G C e) S 0x200F0008 0x20100008 := stack_two hS
  have out : ∀ {q : BitVec 64}, 0x20000000 ≤ q.toNat ∧ q.toNat < 0x20007000 →
      ¬ JobByte (retJ aJ) HT (mT G C e).dmem q ∧ ¬ (jT G C e).Fresh q := fun {q} h =>
    ⟨fun hj => by have := job_at hj; omega, area_fresh (by unfold Area; omega)⟩
  refine ⟨fun i hi q h => ?_, fun q h => ?_, fun q h => ⟨fun h' => ?_, fun h' => ?_⟩, fun v hv q h => ?_, fun q h => ?_,
    fun q h => ?_, fun ev tb hn q h => ?_, fun l hl q h => ?_⟩
  · exact busy_fresh hF (scratch_busy hT ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩)
  · have hq := slot_at h
    have ha : Area q := by unfold Area; omega
    have hb : ¬ Busy q := fun h => busy_area (fun _ h => (win_low hF h).2) h ha
    exact ⟨fun h => by have := hs.inside h; omega, free_own hF (.inl ha), got_byte hF (by omega),
      fun h => hb (scratch_busy hT h), fun h => hb (busy_at hF hT hD h), fun h => by have := heap_block h; omega,
      area_fresh ha⟩
  · have h1 := slot_at h
    have h2 := win_rg h'
    omega
  · have h1 := slot_at h
    have h2 := rgN (A := 0x20002000) (n := 32) h' (by decide)
    omega
  · obtain ⟨hl, hw⟩ := vt_win hF hv h
    exact (image_caller (G := G) (C := C) (e := e) hF hT hS hl.2.1 hw).1.window
  · have := rgN (A := 0x20004000) (n := 48) h (by decide)
    exact out (by omega)
  · have := rgN (A := 0x20002000) (n := 32) h (by decide)
    exact out (by omega)
  · obtain ⟨rfl, rfl⟩ := ntt_one hn
    have hR := regs_two hF
    obtain ⟨r, hr, hq⟩ := h
    have low : q.toNat < 0x3000000 → ¬ JobByte (retJ aJ) HT (mT G C e).dmem q ∧ ¬ (jT G C e).Fresh q := fun h =>
      ⟨fun hj => by have := job_at hj; omega, low_fresh h⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · have hm : r ∈ rsT := by
          rw [← regions_two e]
          exact List.mem_append_right _ hr
        have hf := hR.free r (List.mem_append_left _ hm) q hq
        have hn : ∀ r ∈ nttRegions 0x20010000#64 0x20011000#64 0x20020000#64 8,
            0x20010000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x2002C000 := by
          unfold nttRegions
          rw [length_evals]
          decide +kernel
        have h1 := hn r hr
        have h2 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
        refine ⟨fun hj => ?_, ?_⟩
        · have := job_at hj
          omega
        · rcases hf with hf | ⟨l, -, hf⟩
          · exact area_fresh hf
          · exact low_fresh (win_low hF hf).2
      · rw [tab_parts] at hr
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
        exact low (win_low hF (win_of hF (parts_quiet p hp).1.1 (parts_quiet p hp).2 hq)).2
    · obtain rfl := List.mem_singleton.mp hr
      exact low (win_low hF (win_of0 hF (tls_label ProverAsm.Contract.Prove.EntryImage.scratch_mem) (n := 16)
        (by decide) hq)).2
  · obtain ⟨e1, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e1] at h
    have := rgN h (by omega)
    exact low_fresh (by omega)

/-- **The job and the sink's slot against `IN_TASK`.** -/
theorem inTask_off (hF : HostFacts G C) (hT : ThreadFacts C) :
    InTaskOff itT (aT e) (jT G C e) (retJ aJ) HT (mT G C e) := by
  have hi := it_at hT
  refine ⟨fun q h hj => ?_, fun q h hq => ?_, ⟨fun hj => ?_, not_fresh (by omega) fun ho => ?_⟩, it_clear hF hT⟩
  · have h1 := slot_at h
    have h2 := job_area hj
    omega
  · have h1 := slot_at h
    rw [hq] at h1
    omega
  · have := job_at hj
    omega
  · have := own_at ho
    omega

theorem index_two (hF : HostFacts G C) {l : Label} (hl : l ∈ proveImage.tls) :
    ProverAsm.Statement.TlsIndexAt (mT G C e).dmem (addrOf l) := by
  have h := part_at hF (tls_label hl) (o := 0) (n := 16) (by decide)
  have e0 : (addrOf l).toNat = idxAddr proveLabels l + 0 := (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  refine ⟨fun i hi => dT_some (data_two e) ?_, ?_, (loader_at (m := mT G C e) hF (data_two e) rfl).tls l hl⟩
  · have := win_low hF (win_of0 hF (tls_label hl) (n := 16) (by decide) (ProverAsm.Runtime.inRange_add hi))
    omega
  · unfold NoWrap
    omega

/-- The jump table of the gathered pass. -/
theorem pass_table (hF : HostFacts G C) : PassTableAt (mT G C e).dmem := by
  have h := part_at hF (l := ".LJTI627_0") (jump_label runClosure_jump) (o := 0) (n := 16) (by decide)
  have e0 : (addrOf passTable).toNat = idxAddr proveLabels ".LJTI627_0" + 0 :=
    (congrArg BitVec.toNat (BitVec.add_zero _)).symm.trans h.1
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_⟩
  obtain ⟨v, h1, h2⟩ := (file_at hF (data_two e)).jump _ runClosure_jump i hi
  refine ⟨v.toNat, h1, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  exact h2

/-- **The caller's memory.** -/
theorem caller_mem (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    CallerMem S sT 2 pE wE cellW (scW C) (aT e) itT (mT G C e) where
  arg _ h := arg_caller hF hT hS h
  argSource := show Apart 0x20100010#64 8 0x20002000#64 32 by unfold Apart; decide
  argResult := show Apart 0x20100010#64 8 0x20004000#64 48 by unfold Apart; decide
  inTask := it_caller hF hT hS
  itArg h := by
    have h1 := rgN (A := 0x20100010) (n := 8) h (by decide)
    have h2 := it_at hT
    omega
  itArgs ev tb hn h := by
    obtain ⟨rfl, rfl⟩ := ntt_one hn
    rw [show reg (mT G C e) .rdi = 0x20004000#64 from rfl, show reg (mT G C e) .rsi = 0x20010000#64 from rfl,
      regions_two, tab_parts] at h
    obtain ⟨r, hr, h⟩ := h
    have h2 := it_at hT
    rcases (regs_two hF).free r hr _ h with h | ⟨l, -, h⟩
    · unfold Area at h
      omega
    · have := win_low hF h
      omega
  itRo _ h := by
    have h1 := ro_low hF (.inl ⟨Nat.le_refl 2, h⟩)
    have h2 := it_at hT
    omega
  ro r hr q h := by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact image_caller hF hT hS (index_quiet _ List.mem_cons_self)
          (win_of0 hF (tls_label inTask_index) (n := 16) (by decide) h)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact image_caller hF hT hS (index_quiet _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (win_of0 hF (tls_label ProverAsm.Contract.Prove.EntryImage.scratch_mem) (n := 16) (by decide) h)
        · obtain rfl := List.mem_singleton.mp hr
          exact image_caller hF hT hS
            (index_quiet _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (win_of0 hF (jump_label runClosure_jump) (n := 16) (by decide) h)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hl, hw⟩ := vt_win hF hv h
      exact image_caller hF hT hS hl.2.1 hw
  inTaskIndex := index_two hF inTask_index
  scratchIndex := index_two hF ProverAsm.Contract.Prove.EntryImage.scratch_mem
  table := pass_table hF
  record := map_two (A := 0x20001000) (by decide)
  lanes := Nat.le_refl _
  msgNe := show (0x20003000#64 : BitVec 64) ≠ 0 by decide
  winNe := show (0x21000000#64 : BitVec 64) ≠ 0 by decide
  dtpoff := (loader_at (m := mT G C e) hF (data_two e) rfl).scratch
  cxa := (loader_at (m := mT G C e) hF (data_two e) rfl).cxa

/-- What a dispatch reads only is data memory that the runtime does not own. -/
theorem ro_fresh (hF : HostFacts G C) {q : BitVec 64} (h : (jT G C e).Fresh q) : ¬ dispatchRo 2 q :=
  fun hr => low_fresh (ro_low hF hr) h

end

/-! ## The two theorems -/

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

section
variable [Host] [End] {G C : Label → Nat} {k S : Nat}

/-- **`TransformPreOnce InHole`** at two threads, a gathered pass, a deep pass, a live heap block and a stack of `S`
bytes, for each stack `Ss` of the sink. -/
theorem transform_preOnce_two (hF : HostFacts G C) (hT : ThreadFacts C) (hk : Host.prog[k]? = some retD)
    (hS : S ≤ 65536) (Ss : Nat) :
    TransformPreOnce InHole Host.exe (wrt 64) S Ss sT 2 pE wE cellW (scW C) (aT (Host.addrOf k))
      (jT G C (Host.addrOf k)) (retJ aJ) HT (mT G C (Host.addrOf k)) := by
  have hD := data_two (Host.addrOf k)
  have hs : StackAt (mT G C (Host.addrOf k)) S 0x200F0008 0x20100008 := stack_two hS
  refine ⟨fun q hq => ⟨fun h => ?_, area_fresh (hs.area hq)⟩, fun q hq h => ?_, fun q hq => ⟨fun h => ?_, fun h => ?_⟩,
    fun q hq => ⟨fun h => ?_, ro_fresh hF hq, fun h => ?_⟩, fun d d' h q _ hq _ => h q hq, dispatch_off hF hT hS,
    job_off hF hT hS, inTask_off hF hT, ⟨Ss, transform_pre_two hF hT hS Host.exe Ss⟩, ret_admissibleOnce rfl hk,
    caller_mem hF hT hS⟩
  · have h1 := hs.area hq
    unfold Area at h1
    unfold InHole at h
    omega
  · exact job_busy hF hq (late_busy hF hT h.2)
  · exact job_busy hF (.inr hq) (reads_busy hF hT hD h)
  · have h1 := heap_block hq
    have h2 := ro_low hF h
    omega
  · exact busy_fresh hF (reads_busy hF hT hD h) hq
  · exact busy_fresh hF (late_busy hF hT h.2) hq

/-- **What `TransformSpecOnce` asks beside the precondition**: the scratches of the host's thread, the sink's contract,
its steps, that its calls compose, and the window off `Fresh`. -/
theorem transform_sink_two (hk : Host.prog[k]? = some retD) (Ss : Nat) :
    (scW C).tbs 0 = tbE 0 ∧ (scW C).off = C scratchDtpoffLabel ∧
      SinkSpec (wrt 64) Ss (aT (Host.addrOf k)).sink (jT G C (Host.addrOf k)) (retJ aJ) HT ∧
      (jT G C (Host.addrOf k)).Steps ∧ (jT G C (Host.addrOf k)).Composes (retJ aJ) HT ∧
      ∀ p, InRange (aT (Host.addrOf k)).w (8 * ((aT (Host.addrOf k)).windowRows * (aT (Host.addrOf k)).numNtts)) p →
        ¬ (jT G C (Host.addrOf k)).Fresh p :=
  ⟨rfl, rfl, ret_spec hk, retJob_steps, retJob_composes job_fresh, fun p hp => by
    have := win_rg hp
    exact area_fresh (by unfold Area; omega)⟩

omit [End] in
/-- `transform`'s own code has a `ret`. -/
theorem ret_placed {n : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code n) :
    ∃ i : Nat, Host.prog[i]? = some retD := by
  have h : ∃ i : Fin 64, ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code[1418 + i.val]? = some retD := by
    decide +kernel
  obtain ⟨i, hi⟩ := h
  exact ⟨_, hp.1.getElem?_of hi rfl⟩

/-- **All premises of `TransformSpecOnce` hold together in one state**, at the stack that the commitment gives
`transform` over 64 bytes for the runtime, for each stack `Ss` of the sink. The plan has a gathered pass and a deep
pass. -/
theorem transform_premises_two {n : Nat} (hF : HostFacts G C) (hT : ThreadFacts C)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code n) (Ss : Nat) :
    ∃ (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData),
      (a.start < planDeepStart 2 a.N a.numNtts a.start ∧ planDeepStart 2 a.N a.numNtts a.start < a.N) ∧
        (∀ d, ∃ b ∈ H d, 0 < b.2) ∧ SinkSpec (wrt 64) Ss a.sink j J H ∧ j.Steps ∧ j.Composes J H ∧
        (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) ∧
        TransformPreOnce InHole Host.exe (wrt 64) (ProverAsm.Commit.X64.Keep.transformStack 64) Ss sT 2 pE wE cellW
          (scW C) a j J H m := by
  obtain ⟨i, hk⟩ := ret_placed hp
  obtain ⟨h1, h2, -⟩ := plan_two (Host.addrOf i)
  obtain ⟨-, -, h3, h4, h5, h6⟩ := transform_sink_two (G := G) (C := C) hk Ss
  have hS : ProverAsm.Commit.X64.Keep.transformStack 64 ≤ 65536 := by
    have := ProverAsm.Commit.X64.Keep.stack_eqs 64
    omega
  exact ⟨_, _, _, _, _, ⟨h1, h2⟩, fun _ => ⟨_, List.mem_cons_self, by decide⟩, h3, h4, h5, h6,
    transform_preOnce_two hF hT hk hS Ss⟩

end

end

#guard_axioms transform_preOnce_two
#guard_axioms transform_sink_two
#guard_axioms transform_premises_two

end ProverAsm.Witness.TwoState
