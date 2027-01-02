import ProverX64V3Clmul.Runtime.Threads.Examples.StartFacts

/-!
# Example (a1) of the start: `StartSafe`'s premises at one state with two threads (threads, the examples)

Example (a1) of the start (C12.09): two threads in `DrainEndsEx`'s layout `exL` (the real TLS block of 160 bytes),
thread 0 back from `drain` at `replicate`'s wait (`ReplWait.replThr`), the worker at `thread_start`'s entry (`wThr`,
on the memory `exD` of `Examples/StartEntry.lean`), the witness library in its empty state, a `pthread_create` that
never answers. The run is `WaitRun.wait_run`'s: thread 0 alone moves, for ever, closing the entry word once and
spinning on `exited`; the worker never moves.

`start_a1`: on any host whose library entries are apart, whose text is `lib`, whose thread-locals fit and whose labels
pass `a1Check`, with `replicate` placed and its wait at none of the stops' entries (`hk0`), every premise of
`StartSafe` holds at that run, for every moment `M`: so `StartSafe` gives `StartSafeAt` there. The use parameters:
the library states `exLg` (the empty one), the rely `exRr` (`StartEx.exR` on the kept bytes), `F` empty, the others
holding one reference to the handle (`o = 1`, `x0 = 1`). The recorded host's closure is `ProverAsm/P03/StartA1.lean`.

`startSafe_of`'s premises on the library's state (`DtorsOthers`, `KeysHeld`, `BoxOthers`) and `StackGotApart`,
`StartNoRead` are not shown here (example (a2), `Threads/HANDOFF.md`).
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Start ProverX64V3Clmul.Ntt.ReplicateFn

section
variable [Host]

/-- The bytes the others keep in the example. -/
abbrev exKept : BitVec 64 → Prop := StartKept exL 1 exBox exTp exDp exL.p exL.wp exNp 1 1

/-- The bytes the worker's start writes in the example. -/
abbrev exWrS : BitVec 64 → Prop := StartWr exL 1 exBox exTp exL.wp 1

/-- The example's library states: the empty one. -/
def exLg (g : Start.WLib ThS) : Prop := g = WLib.empty ThS

/-- The example's rely. -/
def exRr : DataMem → DataMem → Prop := exR exKept exTp

/-- **The wait's places**: each state of the wait is at one of its directives 109 to 127. -/
theorem repl_pc {k : Nat} {p : BitVec 64} {m : MachineData} :
    ∀ st, Quiet.Inv (waitCtx p m) (k + 109) waitTable st → ∃ x ≤ 18, st.pc = Host.addrOf (k + 109 + x) := by
  rintro st ⟨x, hx, hpc, -⟩
  exact ⟨x.1, of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp wait_regs x hx)).1, hpc⟩

omit [Host] in
theorem tp_off {q : BitVec 64} (h : InRange exTp 8 q) : ¬ EntryB exL.p q := fun he ↦ by
  have := inR 0x40000100 8 he
  have := inR 0x50000100 8 h
  omega

omit [Host] in
theorem box_off {q : BitVec 64} (h : InRange exBox 24 q) : ¬ EntryB exL.p q := fun he ↦ by
  have := inR 0x40000100 8 he
  have := inR 0x42000000 24 h
  omega

section
variable {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hB : a1Check f = true)
include hf hB

theorem dtors_off {q : BitVec 64} (h : InRange (addrOf dtorsKeyLabel) 8 q) : ¬ EntryB exL.p q := fun he ↦ by
  have := inR 0x40000100 8 he
  have := dtors_low hf hB h
  omega

/-- **The entry word is none of the kept bytes.** -/
theorem kept_off {q : BitVec 64} (h : exKept q) : ¬ EntryB exL.p q := fun he ↦ by
  have := inR 0x40000100 8 he
  rcases h with h | h | h | h | h | h | h | h | h
  · rw [exL_stack1] at h; have := inR 0x60010000 0x10000 h; omega
  · rw [exL_tls1] at h; have := inR 0x70001760 160 h; omega
  · have := inR 0x42000100 56 h; omega
  · have := inR 0x40000240 16 h; omega
  · have := inR 0x41000018 8 h; omega
  · have := inR 0x41000020 4 h; omega
  · have := inR 0x50000110 24 h; omega
  · have := inR 0x42000200 0 h; omega
  · have := startImage_low hf hB h; omega

/-- **The rely holds between memories equal off the entry word.** -/
theorem exR_same {d d' : DataMem} (hk : ∀ q, ¬ EntryB exL.p q → d'.get? q = d.get? q) : exRr d d' :=
  ⟨fun q hq ↦ hk q (kept_off hf hB hq),
    fun hne h0 ↦ hne (dtors_tr (fun q hq ↦ (hk q (dtors_off hf hB hq)).symm) h0),
    fun q hq hs ↦ by
      rw [hk q (by rcases hq with h | h; exacts [dtors_off hf hB h, tp_off h])]
      exact hs⟩

end

/-- **Example (a1): `StartSafe`'s premises at one state with two threads.** On a host whose library entries are apart
(`LibApart`, `StartApart glibcAlloc`, `OtherApart`), whose text is `lib` (`TextOk`), whose thread-locals fit
(`DtpoffIn 160`, `StartTlsFit`), whose `DTORS` is 8-aligned, whose labels pass `a1Check` (by their numbers `f`), with
`replicate` placed at `k` and its wait's directives at none of the stops' entries, and a library whose stack budget is
at most `0x8000`: there are the witness library `C` and a run `r` from the state with thread 0 back from `drain` at
`replicate`'s wait and the worker at `thread_start`'s entry on `exD`, in which only thread 0 moves, such that at every
moment `M`, `StartSafe` at that state (with `exLg`, `exRr`, no `F`) gives the worker's `StartSafeAt`: every premise
of `StartSafe` is met there. -/
theorem start_a1 (hA : LibApart) (hS : StartApart glibcAlloc) (hO : OtherApart) (lib : Int64 → Prop)
    (hT : TextOk lib) (hD : DtpoffIn 160) (hfit : StartTlsFit) (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hB : a1Check f = true)
    {k : Nat} (hk : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k)
    (hk0 : ∀ x ≤ 18, ∀ l ∈ stopLs, Kraken.label! l ≠ Host.addrOf (k + 109 + x))
    (rt : Runtime) (hb : rt.budget ≤ 0x8000) :
    ∃ (C : LibCalls (Start.WLib ThS)) (r : Run (arch lib C noSpawn)),
      r.s 0 = startS (replThr k exL.p) wThr exD (WLib.empty ThS) ∧ (∀ n, r.who n = 0) ∧
      ∀ M, StartSafe lib C noSpawn rt exL (r.s 0) exLg exRr (fun _ ↦ False) →
        StartSafeAt r 1 0 (fun _ ↦ False) exSp1 (exL.tb 1) exL.p exL.wp exTp 1 1 M := by
  have hwst : InRange (exL.stack 1).1 (exL.stack 1).2 (rspOf wThr.st.data) ∧
      InRange (exL.stack 1).1 (exL.stack 1).2 (rspOf wThr.st.data + 7#64) := by
    have e : rspOf wThr.st.data = exSp1 := wSt_rsp wSt.data.dmem
    rw [e, exL_stack1]
    unfold InRange exSp1
    decide
  obtain ⟨C, hTh, hLM, hOA, hSp, -, hown⟩ := start_global_of hA hS hO lib hT hD rt (replThr k exL.p) wThr rfl
    (replThr_stack k exL.p) rfl hwst exD
  have hnw : exL.p.toNat + (poolExited + 8) ≤ 2 ^ 64 := by decide
  have hQ := repl_quietAt (sp := exSp0) hk hnw
  have hownS : ∀ q, ¬ C.own (startS (replThr k exL.p) wThr exD (WLib.empty ThS)).lib q :=
    fun q h ↦ (hown _ q).mp h
  have hent : WordAt exD (exL.p + BitVec.ofNat 64 poolEntry) 8 1 :=
    exD_word hf hB hfit hD (e := (0x40000100#64, 1, 8)) (hi_mem (by simp [hiWs])) (o := 0) (w := 8) (by decide)
      (by decide) (by decide)
  have hex : WordAt exD (exL.p + BitVec.ofNat 64 poolExited) 8 0 :=
    exD_word hf hB hfit hD (e := (0x40000180#64, 0, 8)) (hi_mem (by simp [hiWs])) (o := 0) (w := 8) (by decide)
      (by decide) (by decide)
  have hap : ∀ q, InRange (exL.p + BitVec.ofNat 64 poolExited) 8 q → ¬ EntryB exL.p q := fun q h1 h2 ↦ by
    have := inR 0x40000180 8 h1
    have := inR 0x40000100 8 h2
    omega
  have hc : ∀ q, Counts exL.p q → (exD.get? q).isSome := by
    rintro q (h | h)
    · rw [show exL.p + BitVec.ofNat 64 poolEntry = 0x40000100#64 by decide] at h
      exact exD_isSome (e := (0x40000100#64, 1, 8)) (List.mem_cons_of_mem _ (hi_mem (by simp [hiWs]))) h
    · rw [show exL.p + BitVec.ofNat 64 poolExited = 0x40000180#64 by decide] at h
      exact exD_isSome (e := (0x40000180#64, 0, 8)) (List.mem_cons_of_mem _ (hi_mem (by simp [hiWs]))) h
  have I0 : WInv exL.p (Quiet.Inv (waitCtx exL.p (replM k exL.p exSp0)) (k + 109) waitTable) (exL.tb 0)
      (startS (replThr k exL.p) wThr exD (WLib.empty ThS)) (startS (replThr k exL.p) wThr exD (WLib.empty ThS)) :=
    ⟨fun _ _ ↦ ⟨rfl, rfl⟩, rfl, fun e he ↦ by simp [startS] at he, fun _ _ ↦ rfl, .inl hent,
      ⟨replThr k exL.p, rfl, rfl, rfl, repl_enter hk hnw hc (by decide) hent⟩⟩
  obtain ⟨r, hr0, hwho, hW⟩ := wait_run (Spawn := noSpawn) (hT.entries "syscall" (by decide))
    (fun _ _ _ _ _ _ h ↦ False.elim h) hQ
    (repl_offLib hT hk) hownS hex hap I0
  -- the run: the worker's view is memory, memory is `exD` off the entry word, the library's state empty
  have hv1 : ∀ n, (r.s n).view (arch lib C noSpawn) 1 = (r.s n).mem := fun n ↦
    view_nobytes (by rw [((hW n).others 1 (by decide)).2]; simp)
  have hmem : ∀ n q, ¬ EntryB exL.p q → (r.s n).mem.get? q = exD.get? q := fun n q hq ↦ by
    rw [(hW n).mem q hq]
    rfl
  have hlib : ∀ n, (r.s n).lib = WLib.empty ThS := fun n ↦ (hW n).glib
  have hthr1 : ∀ n, (r.s n).thr 1 = some wThr := fun n ↦ ((hW n).others 1 (by decide)).1
  have hthr : ∀ n i, (r.s n).thr (i + 2) = none := fun n i ↦ by
    rw [((hW n).others (i + 2) (by omega)).1]
    simp [startS]
  refine ⟨C, r, hr0, hwho, fun M hSS ↦ ?_⟩
  have hy : StartHyp C exLg exRr exTp exKept exWrS :=
    exR_hyp fun g hg q _ h ↦ by
      subst hg
      exact (hown _ q).mp h
  have hmid : StartMid rt exSp1 wThr.tb exBox exTp exDp exL.p exL.wp exNp 1 1 1
      (X64.view wThr.st ((r.s 0).view (arch lib C noSpawn) 1)) ((r.s 0).view (arch lib C noSpawn) 1) := by
    rw [hv1 0, hr0]
    exact ⟨0, exD_startAt hf hB hfit hD rt hb⟩
  have hns : ∀ j, NoStop (EndStop lib) (r.s j) := fun j i t ht hst ↦ by
    obtain ⟨l, hl, e⟩ := endStop_pc hst
    rcases i with _ | _ | i
    · obtain ⟨t', ht', -, -, hI⟩ := (hW j).pos
      rw [ht'] at ht
      cases ht
      obtain ⟨x, hx, hpc⟩ := repl_pc _ hI
      exact hk0 x hx l hl (e.symm.trans hpc)
    · rw [hthr1 j] at ht
      cases ht
      exact threadStart_ne hf hB hl e
    · rw [hthr j i] at ht
      cases ht
  have hne : ∀ j t', (r.s j).thr 1 = some t' →
      ¬ StartEnd lib exSp1 wThr.tb exL.p exL.wp exTp 1 1 (X64.view t'.st ((r.s j).view (arch lib C noSpawn) 1)) := by
    intro j t' ht' hE
    rw [hthr1 j] at ht'
    cases ht'
    rcases startEnd_pc hE with ⟨l, hl, e⟩ | e
    · exact threadStart_ne hf hB hl e
    · have := wSt_rsp ((r.s j).view (arch lib C noSpawn) 1)
      exact absurd (this.symm.trans e) (by decide)
  have hkeep : Lift.KeepOn r 1 (fun _ ↦ False) exRr 0 0 M := fun k _ _ _ _ ↦ by
    rw [hv1, hv1]
    exact exR_same hf hB fun q hq ↦ by rw [hmem (k + 1) q hq, hmem k q hq]
  have hcount : CountOn r 1 (fun _ ↦ False) exTp (fun _ ↦ 1) 0 M := fun k _ _ _ ↦
    ⟨le_rfl, fun _ ↦ rfl, fun _ v hv ↦ by
      rw [hv1] at hv ⊢
      exact DrainWalk.wordAt_tr hv fun i hi ↦ by
        have hq := tp_off (DrainWalk.in_lt hi (by decide))
        rw [hmem (k + 1) _ hq, hmem k _ hq]⟩
  have hbox : BoxOn r 1 (fun _ ↦ False) exSp1 exBox 0 M := fun k _ _ _ _ _ q hq ↦ by
    rw [hv1, hv1, hmem (k + 1) q (box_off hq), hmem k q (box_off hq)]
  have hbnl : BoxNotLib r 1 exSp1 exBox 0 M := fun k _ _ _ q _ h ↦ by
    rw [hlib k] at h
    exact (hown _ q).mp h
  rw [hr0] at hSS
  exact hSS hTh hLM hOA hSp r hr0 1 M wThr exSp1 exBox exTp exDp exL.p exL.wp exNp 1 1 1 (fun _ ↦ 1)
    (fun k _ ↦ hlib k) hy (fun _ _ h ↦ h) (by norm_num) hal (hthr1 0) rfl (ex_stackIn rt hb) hfit
    (ex_stackApart hf hB rt hb) (ex_countApart hf hB) (ex_boxApart hf hB) (ex_wordsApart hf hB hfit hD) hmid
    (fun j _ ↦ hns j) (fun j _ t' ht' ↦ hne j t' ht') hkeep le_rfl hcount hbox hbnl

end

end ProverAsm.Threads.Examples
