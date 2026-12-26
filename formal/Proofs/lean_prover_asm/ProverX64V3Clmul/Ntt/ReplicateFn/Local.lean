module

public import ProverX64V3Clmul.Ntt.ReplicateFn.Job
public import ProverX64V3Clmul.Ntt.Replicate.Spec
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Heavy

/-!
# `replicate`'s claims as confined walks (x86-64)

`repl_run`: the task closure is a confined walk (`ClaimRunIn`): it reads the captures, `memcpy`'s GOT slot and the message
(`replR`), and writes its tasks' copies. It never stops.
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt reads ReplPre ReplPost replLabel replStack Run)
open ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0 (code)
open ProverAsm.Commit.X64 (MemcpyIn)

@[expose] public section

/-- The bytes the closure reads: the captures, the message, `memcpy`'s GOT slot. -/
def replR [Kraken.Labels] (env : BitVec 64) (c : Capture) (p : BitVec 64) : Prop :=
  (∃ r ∈ reads env c, InRange r.1 r.2 p) ∨ InRange c.msg (8 * c.msgLen) p ∨ InRange (gotAddr "memcpy") 8 p

/-- **The addresses of the job**: `ReplInv`'s facts that speak of no memory, the window apart from `memcpy`'s GOT slot, and
the running thread's number at `cell` none of the bytes read or written. -/
structure ReplOk [Kraken.Labels] (env : BitVec 64) (c : Capture) (cell : BitVec 64) : Prop where
  pos : 0 < c.replicas
  winNw : NoWrap c.dst c.winBytes
  msg : c.inPlace = true ∧ c.msg = c.dst ∨
    c.inPlace = false ∧ NoWrap c.msg (8 * c.msgLen) ∧ Apart c.msg (8 * c.msgLen) c.dst c.winBytes
  readsNw : ∀ r ∈ reads env c, NoWrap r.1 r.2
  readsWin : ∀ r ∈ reads env c, Apart r.1 r.2 c.dst c.winBytes
  gotWin : ∀ p, InRange (gotAddr "memcpy") 8 p → ¬ InRange c.dst c.winBytes p
  cellWin : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i)
  cellR : ∀ i < 8, ¬ replR env c (cell + BitVec.ofNat 64 i)

end

public section

/-- A range from an offset of `a` is in the range from `a` that holds it. -/
theorem inRange_shift {a q : BitVec 64} {k n N : Nat} (h : InRange (a + BitVec.ofNat 64 k) n q) (hk : k + n ≤ N)
    (hN : N ≤ 2 ^ 64) : InRange a N q := by
  unfold InRange at *
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

section
variable [Kraken.Labels] {env : BitVec 64} {c : Capture} {cell : BitVec 64}

theorem ReplOk.msg_le (h : ReplOk env c cell) : 8 * c.msgLen ≤ 2 ^ 64 := by
  have hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64 := h.winNw
  have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
  have : c.msgLen ≤ c.replicas * c.msgLen := Nat.le_mul_of_pos_left _ h.pos
  omega

/-- What the closure reads is the job's, or `memcpy`'s GOT slot. -/
theorem ReplOk.reads_j (h : ReplOk env c cell) {p : BitVec 64} (hp : replR env c p) : replJ env c p ∨ CallGot p := by
  rcases hp with hp | hp | hp
  · exact .inl (.inl hp)
  · rcases h.msg with ⟨-, he⟩ | ⟨hi, -⟩
    · refine .inl (.inr (.inl ?_))
      have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
      have : c.msgLen ≤ c.replicas * c.msgLen := Nat.le_mul_of_pos_left _ h.pos
      rw [he] at hp
      unfold InRange at *
      omega
    · exact .inl (.inr (.inr ⟨hi, hp⟩))
  · exact .inr ⟨_, List.mem_cons_self, hp⟩

/-- **No task writes a byte that the closure reads.** -/
theorem ReplOk.reads_apart (h : ReplOk env c cell) {t : Nat} (ht : t < ntask c) {p : BitVec 64} (hp : taskReg c t p) :
    ¬ replR env c p := by
  have hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64 := h.winNw
  have hin := taskReg_win ht h.pos hw hp
  rintro (⟨r, hr, hq⟩ | hq | hq)
  · exact not_both_apart (h.readsWin r hr) (h.readsNw r hr) h.winNw hq hin
  · rcases h.msg with ⟨hip, hmd⟩ | ⟨-, hnw, hap⟩
    · rw [taskReg_iff ht h.pos hw] at hp
      obtain ⟨hs', h1, -⟩ := hp
      have h0 : t % c.replicas ≠ 0 := fun h0 ↦ hs' ⟨hip, h0⟩
      have : c.msgLen ≤ t % c.replicas * c.msgLen := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
      have hL : c.msgLen ≤ c.replicas * c.msgLen := Nat.le_mul_of_pos_left _ h.pos
      have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
      rw [hmd, ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
      unfold copyOff at h1
      omega
    · exact not_both_apart hap hnw h.winNw hq hin
  · exact h.gotWin p hq hin

end

variable [Host] {k : Nat}

/-- **`replicate`'s task closure is a confined walk**: placed at `k`, with `Smc` bytes of its stack for `memcpy`. -/
theorem repl_run (hp : Placed code k) {rt : Runtime} {Smc T : Nat} (hb : rt.budget ≤ Smc) {env : BitVec 64} {c : Capture}
    {B : Nat → UInt8} {cell : BitVec 64} (hok : ReplOk env c cell) :
    ClaimRunIn rt (replStack Smc) T (replJob env c) cell (ReplInv env c B cell) (replJ env c)
      (regionsEff (task c B) (ntask c)) (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) (fun _ ↦ False) := by
  intro cl ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ hgs
  obtain ⟨hL, hR⟩ := tasks_pos hc hcn
  have hwb : 0 < c.winBytes := by unfold Capture.winBytes; have := Nat.mul_pos hR hL; omega
  have hst' : StackOk m (replStack Smc) := hst
  have hwinJ : ∀ i < c.winBytes, replJ env c (c.dst + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (inRange_add_lt hi))
  have hgot : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  -- `ReplPre`.
  have hpre : ReplPre Smc c m := by
    refine ⟨hst', hdf, by rw [hrdi]; exact hinv.cap, hR, fun _ ↦ by rw [hrdx]; exact hcn, hinv.win, hinv.winNw,
      ?_, ?_, apart_stack hwb hJ hwinJ, fun r hr ↦ ⟨hinv.readsWin r (by rw [hrdi] at hr; exact hr), ?_⟩⟩
    · rcases hinv.msg with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨fun i hi ↦ by rw [hinv.bytes i hi]; rfl, h2, h3, apart_stack (by omega) hJ fun i hi ↦
          .inr (.inr ⟨h1, inRange_add_lt hi⟩)⟩
    · refine ⟨fun l hl ↦ ?_, by simp⟩
      simp only [List.mem_singleton] at hl
      subst hl
      obtain ⟨hw, hnw⟩ := hgs.1 _ hgot
      refine ⟨ProverAsm.Runtime.bytesAt_of_word (v := (Kraken.Labels.label! "memcpy").toBitVec) hw, hnw,
        got_apart hgot (by omega) fun i hi ↦ hgs.2 _ ?_, fun a ha ↦ ?_⟩
      · exact inRange_add_lt hi
      · simp only [List.mem_singleton] at ha
        subst ha
        exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) hwb fun i hi hin ↦
          hok.gotWin _ hin (inRange_add_lt hi)
    · rw [hrdi] at hr
      have h0 : 0 < r.2 := by
        simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact apart_stack h0 hJ fun i hi ↦ .inl ⟨r, hr, inRange_add_lt hi⟩
  have hrsi' : (reg m .rsi).toNat = cl.start := hrsi
  have hrdx' : (reg m .rdx).toNat = cl.stop := hrdx
  have hTR := taskRegions (c := c) B hR hinv.winNw hinv.cellWin
  -- A task's copy is its region.
  have hskip : ∀ t, ¬ c.Skip t → taskSz c t = 8 * c.len t := fun t hs ↦ by
    unfold taskSz; exact ite_eq_right (show ¬ (c.inPlace = true ∧ t % c.replicas = 0) from hs)
  have hcopied : ∀ t p, ¬ c.Skip t → InRange (c.copyDst t) (8 * c.len t) p → taskReg c t p := fun t p hs hp ↦ by
    show InRange (c.copyDst t) (taskSz c t) p
    rw [hskip t hs]; exact hp
  have hcopied' : ∀ t p, taskReg c t p → ¬ c.Skip t ∧ InRange (c.copyDst t) (8 * c.len t) p := fun t p hp ↦ by
    have hp' : InRange (c.copyDst t) (taskSz c t) p := hp
    by_cases hs : c.Skip t
    · unfold taskSz at hp'
      rw [ite_eq_left (show c.inPlace = true ∧ t % c.replicas = 0 from hs)] at hp'
      unfold InRange at hp'; omega
    · rw [hskip t hs] at hp'; exact ⟨hs, hp'⟩
  -- What the closure accesses.
  have ha : Run.Acc ⟨Smc, c, m⟩ (RunStepIn Host.exe rt
      (fun q ↦ replR env c q ∨ regionsW (taskReg c) (ntask c) cl q ∨ scratchRet m (replStack Smc) q)
      (fun q ↦ regionsW (taskReg c) (ntask c) cl q ∨ scratchRet m (replStack Smc) q))
      (fun q ↦ replR env c q ∨ regionsW (taskReg c) (ntask c) cl q ∨ scratchRet m (replStack Smc) q)
      (fun q ↦ regionsW (taskReg c) (ntask c) cl q ∨ scratchRet m (replStack Smc) q) := by
    refine ⟨fun _ _ h ↦ .inl (step1Acc_iff.mp h), ?_, fun r hr q hq ↦ .inl (.inl ⟨r, by
      have hr : r ∈ reads (reg m .rdi) c := hr
      rw [hrdi] at hr
      exact hr, hq⟩),
      fun q hq ↦ .inl (.inr (.inr hq)), fun t _ h2 _ q hq ↦ .inl (.inr (.inl ?_)), fun t h1 h2 hs q hq ↦ .inl ?_,
      fun q hq ↦ ⟨.inr (.inr hq), .inr hq⟩⟩
    · exact fun _ ⟨⟨h1, h2, h3⟩, h4, h5⟩ ↦
        .step _ _ (.inr (.inl ⟨Smc, hb, rfl, h1, h2, h3, h4, h5, fun _ h ↦ h⟩)) fun _ h ↦ .done _ h
    · have h2' : t < (reg m .rdx).toNat := h2
      have hsl := start_add_len_le (c := c) (t := t) (by rw [hrdx'] at h2'; exact Nat.lt_of_lt_of_le h2' hcn) hR
      exact inRange_shift (k := 8 * c.start t) (n := 8 * c.len t) hq (by omega) hok.msg_le
    · have h1' : (reg m .rsi).toNat ≤ t := h1
      have h2' : t < (reg m .rdx).toNat := h2
      rw [hrsi'] at h1'; rw [hrdx'] at h2'
      exact ⟨t, h1', h2', Nat.lt_of_lt_of_le h2' hcn, hcopied t q hs hq⟩
  rw [show (replJob env c).entry = Host.addrOf (k + 0) from Replicate.repl_entry hp]
  refine (Run.repl_main (R := ⟨Smc, c, m⟩) hpre hp ha).monoR fun st ⟨hpc, hrsp, hcopy, hso, hsv, hdf'⟩ ↦
    Or.inl ⟨hpc, hrsp, ?_, hsv, hdf'.trans hdf⟩
  -- Memory after the claim: its tasks' copies, the rest as before but the stack.
  have heff : ∀ p, ¬ scratch m (replStack Smc) p → st.data.dmem.get? p = (regionsEff (task c B) (ntask c) cl m.dmem).get? p := by
    intro p hp
    have hrng : cl.start + (cl.stop - cl.start) = cl.stop := by omega
    show _ = ((List.range' cl.start (cl.stop - cl.start)).foldl (fun d t ↦ taskAt (task c B) (ntask c) t d) m.dmem).get? p
    by_cases hreg : ∃ t, regionAt (taskReg c) (ntask c) t p
    · obtain ⟨t, htN, htr⟩ := hreg
      rw [hTR.foldl_get?_of_mem cl.start (cl.stop - cl.start) m.dmem ⟨htN, htr⟩, hrng]
      by_cases hin : cl.start ≤ t ∧ t < cl.stop
      · rw [ite_eq_left hin]
        obtain ⟨hs, hp'⟩ := hcopied' t p htr
        rw [taskAt, ite_eq_left htN, task, get?_bytesWrite _ _ _ (taskSz_le c t),
          ite_eq_left (show bytesReg c.copyDst (taskSz c) t p from htr)]
        obtain ⟨k, hk, rfl⟩ := eq_add_of_inRange' hp'
        have hlt : 8 * c.len t ≤ 2 ^ 64 := by have := taskSz_le c t; rw [hskip t hs] at this; exact this
        have hb := hcopy t (by rw [hrsi']; exact hin.1) (by rw [hrdx']; exact hin.2) hs k
          (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hk)
        rw [hb, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsl := start_add_len_le (c := c) (t := t) htN hR
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        rw [show c.copySrc t + BitVec.ofNat 64 k = c.msg + BitVec.ofNat 64 (8 * c.start t + k) by
          rw [show c.copySrc t = c.msg + BitVec.ofNat 64 (8 * c.start t) from rfl, BitVec.add_assoc,
            ← BitVec.ofNat_add], hinv.bytes _ (by omega)]
        rfl
      · rw [ite_eq_right hin]
        refine hso p fun h ↦ h.elim (fun ⟨t', h1, h2, hs', hp'⟩ ↦ ?_) hp
        rw [hrsi'] at h1; rw [hrdx'] at h2
        have ht' : t' < ntask c := by show t' < (replJob env c).tasks; omega
        by_cases he : t' = t
        · subst he; exact hin ⟨h1, h2⟩
        · exact hTR.disjoint t' t ht' htN he p (hcopied t' p hs' hp') htr
    · rw [hTR.foldl_writes cl.start (cl.stop - cl.start) m.dmem p fun ⟨t, _, _, hr⟩ ↦ hreg ⟨t, hr⟩]
      refine hso p fun h ↦ h.elim (fun ⟨t', h1, h2, hs', hp'⟩ ↦ hreg ⟨t', ?_, hcopied t' p hs' hp'⟩) hp
      rw [hrdx'] at h2; show t' < (replJob env c).tasks; omega
  exact fun p hp ↦ heff p hp

/-- What the closure reads fixes the job's invariant, with the window mapped. -/
theorem replInv_of_reads {env : BitVec 64} {c : Capture} {B : Nat → UInt8} {cell : BitVec 64} {d0 d : DataMem} (h0 : ReplInv env c B cell d0)
    (hr : ∀ q, replR env c q → d.get? q = d0.get? q) (hm : ∀ q, replJ env c q → (d.get? q).isSome) : ReplInv env c B cell d :=
  ⟨CaptureAt.of_agree h0.cap fun r hr' _ hi ↦ hr _ (.inl ⟨r, hr', inRange_add_lt hi⟩), h0.pos,
    fun _ hi ↦ hm _ (.inr (.inl (inRange_add_lt hi))), h0.winNw, h0.msg,
    fun j hj ↦ (hr _ (.inr (.inl (inRange_add_lt hj)))).trans (h0.bytes j hj), h0.readsWin, h0.cellWin⟩

#guard_axioms repl_run

end

end ProverX64V3Clmul.Ntt.ReplicateFn
