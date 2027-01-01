module

public import ProverX64V3Clmul.Ntt.Replicate.FnBasic
public import ProverX64V3Clmul.Ntt.Replicate.Spec
public import ProverAsm.Runtime.ClaimDrains
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Runtime.X64.ClaimConf
import ProverAsm.Heavy

/-!
# `replicate`'s job on the pool (x86-64)

`replicate` publishes its closure (`Replicate.Capture` at the environment `env`) as a job of `chunks · replicas` tasks
(`replJob`). Its
invariant (`ReplInv`): the captures in memory, the window mapped, the message's bytes `B`, held apart from the window or
the window's
own first replica, the captures and `memcpy`'s GOT slot apart from the window. A claim reads `replR` and writes its
tasks' regions.

`repl_run`: the task closure is a confined walk (`ClaimRunIn`), from its proof under any step relation
(`Run.repl_main`), with the effect
of `replicate`'s tasks (`regionsEff`, `task`). `repl_dispatch`: the job's dispatch from the pool's
dispatches of such claims (`TaskDrains`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.Replicate (Capture CaptureAt reads ReplPre ReplPost replLabel replStack)

@[expose] public section

/-- `replicate`'s job: the environment `env`, its vtable, `chunks · replicas` tasks, the task closure. -/
def replJob [Kraken.Labels] (env : BitVec 64) (c : Capture) : Job :=
  ⟨env, addrOf replicateVtableLabel, ntask c, Kraken.label! replLabel⟩

/-- The job's bytes: the captures (`reads`), the window, the message held apart. -/
def replJ (env : BitVec 64) (c : Capture) (p : BitVec 64) : Prop :=
  (∃ r ∈ reads env c, InRange r.1 r.2 p) ∨ InRange c.dst c.winBytes p ∨
    (c.inPlace = false ∧ InRange c.msg (8 * c.msgLen) p)

/-- What a claim reads besides its copies: the captures, `memcpy`'s GOT slot, the message. -/
def replR [Kraken.Labels] (env : BitVec 64) (c : Capture) (p : BitVec 64) : Prop :=
  (∃ r ∈ reads env c, InRange r.1 r.2 p) ∨ InRange (gotAddr "memcpy") 8 p ∨ InRange c.msg (8 * c.msgLen) p

/-- **The job's invariant**: the captures at `env`, at least one replica, the window mapped and not wrapping around, the
message's
`8 · msg_len` bytes `B`, the window's first replica or held apart from the window, the captures and `memcpy`'s GOT slot
apart from the window. -/
structure ReplInv [Kraken.Labels] (env : BitVec 64) (c : Capture) (B : Nat → UInt8) (d : DataMem) : Prop where
  cap : CaptureAt d env c
  pos : 0 < c.replicas
  win : Mapped d c.dst c.winBytes
  winNw : NoWrap c.dst c.winBytes
  msg : c.inPlace = true ∧ c.msg = c.dst ∨
    c.inPlace = false ∧ NoWrap c.msg (8 * c.msgLen) ∧ Apart c.msg (8 * c.msgLen) c.dst c.winBytes
  bytes : ∀ k < 8 * c.msgLen, d.get? (c.msg + BitVec.ofNat 64 k) = some (B k)
  readsWin : ∀ r ∈ reads env c, Apart r.1 r.2 c.dst c.winBytes
  gotWin : ∀ i < c.winBytes, GotApart (c.dst + BitVec.ofNat 64 i) 1

end

/-! ## Helpers -/

public section

/-- Bytes of `J` are apart from the stack, `J`'s bytes of a region all of `J`. -/
theorem apart_stack {m : MachineData} {n : Nat} {J : BitVec 64 → Prop} {a : BitVec 64} {k : Nat} (hk : 0 < k)
    (hJ : ∀ p, scratchRet m n p → ¬ J p) (ha : ∀ i < k, J (a + BitVec.ofNat 64 i)) :
    Apart a k (stackBelow m n) (n + 8) :=
  ProverX64V3Clmul.Trace.apart_of_not_inRange hk (by omega) fun i hi hin ↦ by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange' hin
    exact hJ _ (show InRange (rspOf m - BitVec.ofNat 64 n) (n + 8) _ from inRange_add_lt hi) (he ▸ ha j hj)

/-- A word kept where memory agrees on its bytes. -/
theorem kw_of_agree {d d' : DataMem} {a w : BitVec 64}
    (hag : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) (h : KeccakF.WordAt d a w) :
    KeccakF.WordAt d' a w := fun i hi ↦ by
  have hi8 : i < 8 := by simpa using hi
  rw [hag i hi8]
  exact h i hi

/-- **The captures read only their bytes** (`reads`). -/
theorem CaptureAt.of_agree {d d' : DataMem} {a : BitVec 64} {c : Capture} (h : CaptureAt d a c)
    (hag : ∀ r ∈ reads a c, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)) :
    CaptureAt d' a c := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, rest⟩ := h
  have hr : ∀ {r : BitVec 64 × Nat}, r ∈ reads a c → ∀ {w : BitVec 64}, 8 ≤ r.2 →
      KeccakF.WordAt d r.1 w → KeccakF.WordAt d' r.1 w := fun {r} hm {w} h8 hw ↦
    kw_of_agree (fun i hi ↦ hag _ hm i (by omega)) hw
  have hcl : ∀ {o : Nat} {w : BitVec 64}, o + 8 ≤ 40 → KeccakF.WordAt d (c.cl + BitVec.ofNat 64 o) w →
      KeccakF.WordAt d' (c.cl + BitVec.ofNat 64 o) w := fun ho hw ↦ kw_of_agree (fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hag (c.cl, 40) (by simp [reads]) _ (by omega)) hw
  have h7 : d'.get? c.pI = d.get? c.pI := by
    have := hag (c.pI, 1) (by simp [reads]) 0 (by simp)
    rwa [BitVec.add_zero] at this
  exact ⟨hr (r := (a, 8)) (by simp [reads]) (by simp) c0, hr (r := (c.cl, 40)) (by simp [reads]) (by simp) c1,
    hcl (o := 8) (by decide) c2, hcl (o := 16) (by decide) c3, hcl (o := 24) (by decide) c4,
    hcl (o := 32) (by decide) c5, hr (r := (c.pR, 8)) (by simp [reads]) (by simp) c6, by rw [h7]; exact c7,
    hr (r := (c.pL, 8)) (by simp [reads]) (by simp) c8, hr (r := (c.pD, 8)) (by simp [reads]) (by simp) c9,
    hr (r := (c.pM, 8)) (by simp [reads]) (by simp) c10, rest⟩

/-- The captures' bytes do not wrap around. -/
theorem CaptureAt.reads_nw {d : DataMem} {a : BitVec 64} {c : Capture} (h : CaptureAt d a c) :
    ∀ r ∈ reads a c, NoWrap r.1 r.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, n0, n1, n2, n3, n4, n5, n6⟩ := h
  intro r hr
  simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- In place, no task writes the message, the window's first replica. -/
theorem not_taskReg_msg {c : Capture} {t : Nat} (ht : t < ntask c) (hR : 0 < c.replicas)
    (hw : c.dst.toNat + c.winBytes ≤ 2 ^ 64)
    (hip : c.inPlace = true) (hmd : c.msg = c.dst) {q : BitVec 64} (hq : InRange c.msg (8 * c.msgLen) q) :
        ¬ taskReg c t q := fun hr ↦ by
  rw [taskReg_iff ht hR hw] at hr
  obtain ⟨hs', h1, -⟩ := hr
  have h0 : t % c.replicas ≠ 0 := fun h0 ↦ hs' ⟨hip, h0⟩
  have : c.msgLen ≤ t % c.replicas * c.msgLen := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  have hwb : c.winBytes = 8 * (c.replicas * c.msgLen) := rfl
  have hRL : c.msgLen ≤ c.replicas * c.msgLen := Nat.le_mul_of_pos_left _ hR
  rw [hmd, ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
  unfold copyOff at h1
  omega

section
variable [Kraken.Labels] {env : BitVec 64} {c : Capture} {B : Nat → UInt8} {d d' : DataMem}

/-- **No task writes what a claim reads** besides its copies. -/
theorem ReplInv.apart (h : ReplInv env c B d) {t : Nat} (ht : t < ntask c) {q : BitVec 64} (hr : taskReg c t q) :
    ¬ replR env c q := by
  have hin := taskReg_win ht h.pos h.winNw hr
  rintro (⟨r, hr', hq⟩ | hq | hq)
  · exact not_both_apart (h.readsWin r hr') (CaptureAt.reads_nw h.cap r hr') h.winNw hq hin
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange' hq
    obtain ⟨i, hi, he⟩ := eq_add_of_inRange' hin
    exact h.gotWin i hi "memcpy" (by simp [runtimeSyms]) j hj (by rw [he]; exact inRange_self' _)
  · rcases h.msg with ⟨h1, h2⟩ | ⟨-, h1, h2⟩
    · exact not_taskReg_msg ht h.pos h.winNw h1 h2 hq hr
    · exact not_both_apart h2 h1 h.winNw hq hin

/-- **The invariant needs only what a claim reads, and the window mapped.** -/
theorem ReplInv.of_mapped (h : ReplInv env c B d) (hag : ∀ q, replR env c q → d'.get? q = d.get? q)
    (hm : ∀ q, replJ env c q → (d'.get? q).isSome) : ReplInv env c B d' :=
  ⟨CaptureAt.of_agree h.cap fun r hr _ hi ↦ hag _ (.inl ⟨r, hr, inRange_add_lt hi⟩), h.pos,
    fun _ hi ↦ hm _ (.inr (.inl (inRange_add_lt hi))), h.winNw, h.msg,
    fun k hk ↦ (hag _ (.inr (.inr (inRange_add_lt hk)))).trans (h.bytes k hk), h.readsWin, h.gotWin⟩

end

end

/-! ## The task closure's claims -/

public section

/-- The tasks of `replicate`, a range of them. -/
theorem tasks_pos {c : Capture} {cl : Claim} (hc : cl.start < cl.stop) (hcn : cl.stop ≤ ntask c) :
    0 < c.msgLen ∧ 0 < c.replicas := by
  unfold ntask Capture.chunks at hcn
  rcases Nat.eq_zero_or_pos c.msgLen with h | h
  · rw [h] at hcn; simp [Replicate.chunk] at hcn; omega
  · rcases Nat.eq_zero_or_pos c.replicas with h' | h'
    · rw [h'] at hcn; simp at hcn; omega
    · exact ⟨h, h'⟩

variable [Host] {k : Nat}

/-- **The task closure is a confined walk**: placed at `k`, with `Smc` bytes of stack for `memcpy`, a claim reads only
`replR`, its
tasks' regions and its stack, writes only its tasks' regions and its stack, and returns with its tasks run. -/
theorem repl_run (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code k) (rt : Runtime)
    {Smc T : Nat}
    (hbud : rt.budget ≤ Smc) (env : BitVec 64) (c : Capture) (B : Nat → UInt8) (cell : BitVec 64)
        (hcell : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i))
    (stop : MachineState → Prop) :
    ClaimRunIn rt (replStack Smc) T (replJob env c) cell (ReplInv env c B) (replJ env c)
        (regionsEff (task c B) (ntask c))
      (regionsW (taskReg c) (ntask c)) (fun _ ↦ replR env c) stop := by
  intro cl ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, h16, hJ, _, hinv, _, hdf⟩ ⟨hgs, hgo⟩
  change (reg m .rdi) = env at hrdi
  obtain ⟨hL, hR⟩ := tasks_pos hc hcn
  have hwb : 0 < c.winBytes := by unfold Capture.winBytes; have := Nat.mul_pos hR hL; omega
  have hwinJ : ∀ i < c.winBytes, replJ env c (c.dst + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inl (inRange_add_lt hi))
  have hgot : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  have hrsi' : (reg m .rsi).toNat = cl.start := hrsi
  have hrdx' : (reg m .rdx).toNat = cl.stop := hrdx
  have hpre : ReplPre Smc c m := by
    refine ⟨hst, .of h16 hdf, by rw [hrdi]; exact hinv.cap, hR, fun _ ↦ by rw [hrdx]; exact hcn, hinv.win, hinv.winNw,
      ?_, ?_, apart_stack hwb hJ hwinJ, fun r hr ↦ ⟨hinv.readsWin r (by rw [hrdi] at hr; exact hr), ?_⟩⟩
    · rcases hinv.msg with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨fun i hi ↦ by rw [hinv.bytes i hi]; rfl, h2, h3, apart_stack (by omega) hJ fun i hi ↦
          .inr (.inr ⟨h1, inRange_add_lt hi⟩)⟩
    · refine ⟨fun l hl ↦ ?_, by simp⟩
      simp only [List.mem_singleton] at hl
      subst hl
      obtain ⟨hw, hnw⟩ := hgs _ hgot
      refine ⟨ProverAsm.Runtime.bytesAt_of_word (v := (Kraken.Labels.label! "memcpy").toBitVec) hw, hnw,
        got_apart hgot (by omega) fun i hi ↦ hgo _ (inRange_add_lt hi), fun a ha ↦ ?_⟩
      simp only [List.mem_singleton] at ha
      subst ha
      exact got_apart hgot hwb hinv.gotWin
    · rw [hrdi] at hr
      have h0 : 0 < r.2 := by
        simp only [reads, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact apart_stack h0 hJ fun i hi ↦ .inl ⟨r, hr, inRange_add_lt hi⟩
  have hTR := taskRegions (c := c) B hR hinv.winNw hcell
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
  -- Memory after the claim: its tasks' copies, the rest as before but the stack.
  have heff : ∀ (st : MachineState), ReplPost Smc c m st.data → ∀ p, ¬ scratch m (replStack Smc) p →
      st.data.dmem.get? p = (regionsEff (task c B) (ntask c) cl m.dmem).get? p := by
    intro st ⟨hcopy, hso, _, _⟩ p hp
    have hrng : cl.start + (cl.stop - cl.start) = cl.stop := by omega
    show _ = ((List.range' cl.start (cl.stop - cl.start)).foldl
        (fun d t ↦ taskAt (task c B) (ntask c) t d) m.dmem).get? p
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
          (by simp only [bytesOf, List.length_map, List.length_range]; exact hk)
        rw [hb, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hsl := start_add_len_le (c := c) (t := t) htN hR
        simp only [bytesOf, List.getElem_map, List.getElem_range]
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
  have htn : ∀ {t}, t < (reg m .rdx).toNat → t < ntask c := fun h ↦ by rw [hrdx'] at h; exact Nat.lt_of_lt_of_le h hcn
  have hIn : Replicate.Run.In ⟨Smc, c, m⟩ (X64.Conf.claim rt
      (fun q ↦ replR env c q ∨ regionsW (taskReg c) (ntask c) cl q ∨ scratchRet m (replStack Smc) q)
      (fun q ↦ regionsW (taskReg c) (ntask c) cl q ∨ scratchRet m (replStack Smc) q)) :=
    ⟨fun q hq ↦ ⟨.inr (.inr hq), .inr hq⟩, fun r hr q hq ↦ .inl (.inl ⟨r, by rw [← hrdi]; exact hr, hq⟩),
      fun q hq ↦ .inl (.inr (.inl hq)), fun t _ h2 _ q hq ↦ .inl (.inr (.inr ?_)),
      fun t h1 h2 hs q hq ↦ .inl ⟨t, by rw [← hrsi']; exact h1, by rw [← hrdx']; exact h2, htn h2, hcopied t q hs hq⟩⟩
  swap
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange' hq
    have hsl := start_add_len_le (c := c) (htn h2) hR
    show InRange c.msg (8 * c.msgLen) (c.msg + BitVec.ofNat 64 (8 * c.start t) + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add_lt (by
      show 8 * c.start t + i < 8 * c.msgLen
      change i < 8 * c.len t at hi
      omega)
  have hrun := Replicate.Run.repl_main (R := ⟨Smc, c, m⟩) hpre hp hIn (X64.memcpyR_claim hbud)
  rw [show (replJob env c).entry = Host.addrOf (k + 0) from
    hp.label ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.entry_at]
  refine hrun.monoR fun st ⟨hpc, hrsp, hpo⟩ ↦
    .inl ⟨hpc, hrsp, fun p hp' ↦ heff st hpo p hp', hpo.2.2.1, hpo.2.2.2.trans hdf⟩

/-- **`replicate`'s dispatch from the pool's dispatches of such claims**, from the opening of the dispatch to the end of
the site's wait. -/
theorem repl_dispatch (hp : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code k) {rt : Runtime}
    {Smc T off : Nat} {cell wp : BitVec 64} (hd : TaskDrains rt (replStack Smc) cell off) (hbud : rt.budget ≤ Smc)
    {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {env : BitVec 64} {c : Capture}
        {B : Nat → UInt8}
    {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
    (hA : DispatchAt rt (replStack Smc) T tbs off (replJob env c) cell σ lines wp o m slot priv out J₀ I stop)
    (hn : 0 < ntask c) (hinv : ReplInv env c B m.dmem)
    (hcell : ∀ i < 8, ¬ InRange c.dst c.winBytes (cell + BitVec.ofNat 64 i) ∧ ¬ replR env c (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt (replStack Smc) T tbs off (replJob env c) cell σ lines 0 m slot priv stop stk mem)
      (replJ env c) (fun _ ↦ replR env c) (regionsW (taskReg c) (ntask c))) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd (replStack Smc) T (replJob env c) 0 (regionsEff (task c B) (ntask c))
          (LateFree σ wp T tbs) rt σ tbs off
        lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hTR := taskRegions (c := c) (cell := cell) B hinv.pos hinv.winNw fun i hi ↦ (hcell i hi).1
  exact hd hn hA (repl_run hp rt hbud env c B cell (fun i hi ↦ (hcell i hi).1) stop)
    (regions_confinedR hTR fun _ i hi ↦ (hcell i hi).2)
    (fun _ _ _ _ hra q hw ↦ regions_apartR hTR (fun _ t ht p hr ↦ hinv.apart ht hr) hra q hw) hJ
    fun _ _ _ hag hm ↦ hinv.of_mapped (fun q hq ↦ hag q (.inl hq)) hm

end

#guard_axioms repl_run
#guard_axioms repl_dispatch

end ProverX64V3Clmul.Ntt.ReplicateFn
