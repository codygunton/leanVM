import ProverX64V3Clmul.Runtime.Threads.Start.StageKit

/-!
# The thread's `errno` word and a call's stack (threads, a thread's start)

The library's calls of the start may write the thread's `errno` word and the call's stack below RSP. The `errno` word
is none of the stages' facts' regions (`factsOff_errno`, from `StartWordsApart`), none of the count's bytes and off the
box (`errno_pairs`, `errno_box`); the call's stack at `thread_start`'s sites lies in the start's stack region
(`callStk_reg`). The TLS call at 14 (`adv_at14`) is `Start/Stage14.lean`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Runtime.LibcWitness (inRange_ofNat eq_add_of_inRange)

section
variable [Host] {L : PoolLayout} {i : Nat} {tb box tp dp p wp np : BitVec 64} {nl num : Nat}

/-- `startBlocks`' pairs that the `errno` word's block is in: the thread-local words' block before it, the record's
before it, the handle's `ArcInner` after it. -/
theorem errno_pairs (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    (∀ w ∈ startTlsWords, ∀ q, InRange (blockOf tb (addrOf w.1)) w.2 q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q) ∧
    (∀ r ∈ [(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8), (onceAddr wp num, 4)], ∀ q,
      InRange r.1 r.2 q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q) ∧
    (∀ q, InRange ((L.tls i).1 + L.errnoOff) 4 q → ¬ InRange tp 40 q) := by
  have hb := hw.blocks
  unfold startBlocks at hb
  have h0 := (List.pairwise_cons.1 hb).1
  have hb1 := (List.pairwise_cons.1 hb).2
  have h1 := (List.pairwise_cons.1 hb1).1
  have hb3 := (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1 hb1).2).2).1
  have m3 : [((L.tls i).1 + L.errnoOff, 4)] ∈ [[(wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8),
      (onceAddr wp num, 4)], [(addrOf dtorsKeyLabel, 8)], [((L.tls i).1 + L.errnoOff, 4)], [(tp, 40)]] :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨fun w hw' q hq ↦ h0 _ m3 _ (List.mem_map_of_mem hw') _ List.mem_cons_self q hq,
    fun r hr q hq ↦ h1 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hr _ List.mem_cons_self q hq,
    fun q hq ↦ hb3 _ List.mem_cons_self _ List.mem_cons_self _ List.mem_cons_self q hq⟩

/-- **The thread's `errno` word is off the box** (`StartWordsApart.reads`). -/
theorem errno_box (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    ∀ q, InRange box 24 q → ¬ InRange ((L.tls i).1 + L.errnoOff) 4 q := fun q hq he ↦
  (hw.reads [((L.tls i).1 + L.errnoOff, 4)]
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    ((L.tls i).1 + L.errnoOff, 4) List.mem_cons_self q he).1 hq

/-- **The thread's `errno` word is off every fact's region** (`StartWordsApart`: its block is apart from the
thread-local words', the record's and the handle's, and off the box, the closure's data, the workers' array, the name
and the image's words). -/
theorem factsOff_errno (hw : StartWordsApart L i tb box tp dp p wp np nl num) :
    FactsOff L i box tp dp p wp np nl num (InRange ((L.tls i).1 + L.errnoOff) 4) := by
  obtain ⟨-, hrec, htp⟩ := errno_pairs hw
  have hm : [((L.tls i).1 + L.errnoOff, 4)] ∈ startBlocks L i tb tp wp num :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr : ∀ q, InRange ((L.tls i).1 + L.errnoOff) 4 q →
      ¬ InRange box 24 q ∧ ¬ InRange dp 56 q ∧ ¬ InRange (p + BitVec.ofNat 64 poolWorkers) 16 q ∧
        ¬ InRange np (nameCopy nl) q ∧ ¬ StartImage q :=
    hw.reads [((L.tls i).1 + L.errnoOff, 4)] hm ((L.tls i).1 + L.errnoOff, 4) List.mem_cons_self
  exact
    { dp := fun q hq he ↦ (hr q he).2.1 hq
      workers := fun q hq he ↦ (hr q he).2.2.1 hq
      handle := hrec (wp + BitVec.ofNat 64 (workerBytes * num + workerThread), 8) List.mem_cons_self
      once := hrec (onceAddr wp num, 4) (List.mem_cons_of_mem _ List.mem_cons_self)
      words := fun q hq he ↦ htp q he (in_sub (o := 16) hq (by decide) (by decide))
      name := fun q hq he ↦ (hr q he).2.2.2.1 hq
      image := fun q hq he ↦ (hr q he).2.2.2.2 hq }

end

/-- The call's stack at a site `e` bytes below `sp` (`e + 8` within `startFrames`) lies in the start's stack region. -/
theorem callStk_regE {rt : Runtime} {sp : BitVec 64} {d : DataMem} (hs : StartStack d rt sp) {u : MachineData}
    {e : Nat} (he : e + 8 ≤ startFrames) (hrsp : rspOf u = sp - BitVec.ofNat 64 e) {q : BitVec 64}
    (h : callStk u rt.budget q) : StackReg rt sp q := by
  have hnw := hs.noWrap
  have he' : e + 8 ≤ 2048 := he
  unfold NoWrap startDepth startFrames at hnw
  unfold callStk InRange at h
  unfold StackReg InRange startDepth startFrames
  rw [hrsp] at h
  bv_omega

/-- The call's stack at `thread_start`'s sites (RSP `sp - 72`) lies in the start's stack region. -/
theorem callStk_reg {rt : Runtime} {sp : BitVec 64} {d : DataMem} (hs : StartStack d rt sp) {u : MachineData}
    (hrsp : rspOf u = sp - 80#64 + 8#64) {q : BitVec 64} (h : callStk u rt.budget q) : StackReg rt sp q :=
  callStk_regE hs (e := 72) (by decide) (by rw [hrsp]; bv_omega) h

end ProverAsm.Threads.Start
