import ProverX64V3Clmul.Runtime.Threads.Examples.StartEntry

/-!
# The worker at `thread_start`'s entry: `StartMid` and its apart facts (threads, the examples)

Example (a1) of the start (C12.09), on the memory `exD` of `Examples/StartEntry.lean`, over any host whose labels
pass `a1Check` and whose thread-locals fit:

- `wSt`, `wThr`: the worker at `thread_start`'s entry, RSP `exSp1`, RDI the box, its block `exL`'s second;
- `exD_startAt`: `StartAt.entry` there (so `StartMid`), the others holding one reference to the handle;
- `ex_stackIn`, `ex_stackApart`, `ex_countApart`, `ex_boxApart`, `ex_wordsApart`: `StartSafe`'s premises on the
  worker's places, for a library whose stack budget is at most `0x8000`.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Start

/-- Concrete words and numbers: unfold the example's places, reduce the powers, then `omega`. -/
local macro "vnum" : tactic =>
  `(tactic| (simp only [exTp, exDp, exNp, exBox, exL, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.pow_zero, Nat.div_one, Nat.reduceMul, Nat.reduceAdd] at *; omega))

/-- The stack window of the start at `exSp1`, by its numbers. -/
theorem win_nat {D : Nat} (hD : D ≤ 0x8800) {q : BitVec 64}
    (h : InRange (exSp1 - BitVec.ofNat 64 D) (D + 8) q) : 0x6001FFF8 - D ≤ q.toNat ∧ q.toNat < 0x60020000 := by
  unfold InRange exSp1 at h
  bv_omega

theorem lt64 (a : BitVec 64) : a.toNat < 256 ^ 8 := by
  have := a.isLt
  norm_num at this ⊢
  omega

/-- The handle's word. -/
def tpE : BitVec 64 × Nat × Nat := (0x50000100#64, 2 + 0x42000200 * 256 ^ 24 + 256 ^ 32, 40)
/-- The closure's data's word. -/
def dpE : BitVec 64 × Nat × Nat := (0x42000100#64, 0x40000000 * 256 ^ 32 + 256 ^ 40, 56)
/-- The record's word. -/
def recE : BitVec 64 × Nat × Nat := (0x41000018#64, 3 * 256 ^ 8, 12)

section
variable [Host]

theorem hi_mem {e : BitVec 64 × Nat × Nat} (h : e ∈ hiWs) : e ∈ hiWs ++ imgWs := List.mem_append_left _ h
theorem tpE_mem : tpE ∈ hiWs ++ imgWs := hi_mem (by simp [hiWs, tpE])
theorem dpE_mem : dpE ∈ hiWs ++ imgWs := hi_mem (by simp [hiWs, dpE])
theorem recE_mem : recE ∈ hiWs ++ imgWs := hi_mem (by simp [hiWs, recE])
theorem wk_mem : ((0x40000240#64, 0x41000000, 8) : BitVec 64 × Nat × Nat) ∈ hiWs ++ imgWs := hi_mem (by simp [hiWs])
theorem wl_mem : ((0x40000248#64, 2, 8) : BitVec 64 × Nat × Nat) ∈ hiWs ++ imgWs := hi_mem (by simp [hiWs])

/-- **The worker at `thread_start`'s entry**: RSP `exSp1`, RDI the box. -/
def wSt : MachineState :=
  ⟨{ regs := (({} : Reg64s).set64 .rsp exSp1).set64 .rdi exBox, fsBase := 0 }, Kraken.label! threadStartLabel⟩

/-- The worker, running, its block `exL`'s second. -/
def wThr : Thr MachineState := ⟨wSt, exL.tb 1, .run⟩

theorem wSt_rsp (d : DataMem) : rspOf (X64.view wSt d).data = exSp1 := by
  simp [X64.view, wSt, rspOf, get64_set64_self, get64_set64_ne]

theorem wSt_rdi (d : DataMem) : NativeRustcX64.reg (X64.view wSt d).data .rdi = exBox := by
  simp [X64.view, wSt, NativeRustcX64.reg, get64_set64_self]

section
variable {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hB : a1Check f = true)
  (hfit : StartTlsFit) (hD : DtpoffIn 160)
include hf hB hfit hD

/-- **`StartCommon` at `exD`.** -/
theorem ex_common (rt : Runtime) (hb : rt.budget ≤ 0x8000) :
    StartCommon rt exSp1 (exL.tb 1) exTp exL.p exL.wp exNp 1 exD := by
  have W := @exD_word _ f hf hB hfit hD
  have W0 := @exD_word0 _ f hf hB hfit hD
  have L := @img_low _ f hf hB
  have hD8 : startDepth rt ≤ 0x8800 := by unfold startDepth startFrames; omega
  refine ⟨⟨fun l hl ↦ W0 (List.mem_append_right _ (got_memI (List.mem_append_left _ hl))) (lt64 _),
      W (List.mem_append_right _ vt_memI) (o := 24) (w := 8) (by norm_num) rfl
        (by rw [Nat.mul_div_cancel _ (by norm_num), Nat.mod_eq_of_lt (lt64 _)]),
      W0 (List.mem_append_right _ hv_memI) (lt64 _),
      fun l hl ↦ by
        rw [idx_eq hf hB hl]
        exact W (List.mem_append_right _ idx_memI) (o := 8) (w := 8) (by norm_num) rfl (by simp)⟩,
    fun l hl ↦ W0 (List.mem_append_right _ (got_memI (List.mem_append_right _ hl))) (lt64 _),
    ⟨fun l hl ↦ by
        rw [idx_eq hf hB hl]
        exact ⟨(W (List.mem_append_right _ idx_memI) (o := 0) (w := 16) le_rfl (by simp) rfl).1,
          by have := L idx_memI; unfold NoWrap; dsimp only at this; omega⟩,
      (W (List.mem_append_right _ vt_memI) (o := 0) (w := 32) le_rfl (by simp) rfl).1,
      by have := L vt_memI; unfold NoWrap; dsimp only at this; omega⟩,
    ⟨fun i hi ↦ exD_isSome (e := (0x60010000#64, 0, 0x10000))
        (List.mem_cons_of_mem _ (List.mem_append_left _ (by simp [hiWs]))) (by
          generalize startDepth rt = D at *
          unfold InRange exSp1
          bv_omega),
      by generalize startDepth rt = D at *; unfold NoWrap exSp1; bv_omega, by decide⟩,
    fun w hw ↦ ⟨exD_tls_mapped hfit hD hw, tls_noWrap hfit hD hw⟩,
    ⟨(W tpE_mem (o := 0) (w := 8) (by decide) (by decide) rfl).1,
      (W tpE_mem (o := 16) (w := 24) (by decide) (by decide) rfl).1,
      by unfold NoWrap; decide, by decide, by decide,
      W tpE_mem (o := 24) (w := 8) (by decide) (by decide) (by decide),
      W tpE_mem (o := 32) (w := 8) (by decide) (by decide) (by decide),
      le_rfl, fun _ hi ↦ absurd hi (by simp [nameCopy]), by unfold NoWrap; decide⟩,
    W wk_mem (o := 0) (w := 8) (by decide) (by decide) (by decide),
    (W (List.mem_append_right _ dtors_memI) (o := 0) (w := 8) (by norm_num) (by simp) rfl).1,
    fun l hl ↦ by have := L (got_memI hl); unfold NoWrap; dsimp only at this; omega,
    by have := L hv_memI; unfold NoWrap; dsimp only at this; omega,
    (W (List.mem_append_right _ dtors_memI) (o := 8) (w := 8) (by norm_num) rfl rfl).1⟩

/-- **The worker's box** at `exD`. -/
theorem ex_box : StartBox exD exBox exTp exDp exL.p 1 := by
  have W := @exD_word _ f hf hB hfit hD
  have hA := (addrOf startVtableLabel).isLt
  have hbx : (0x300000000000#64, 0x50000100 + 0x42000100 * 256 ^ 8 + (addrOf startVtableLabel).toNat * 256 ^ 16, 24)
      ∈ hiWs ++ imgWs := hi_mem (by simp [hiWs])
  have hdp := dpE_mem
  exact ⟨W hbx (o := 0) (w := 8) (by norm_num) (by simp [exBox]) (by vnum),
    W hbx (o := 8) (w := 8) (by norm_num) rfl (by vnum),
    W hbx (o := 16) (w := 8) (by norm_num) rfl (by vnum),
    W hdp (o := 0) (w := 8) (by decide) (by decide) (by decide),
    W hdp (o := 16) (w := 8) (by decide) (by decide) (by decide),
    W hdp (o := 24) (w := 8) (by decide) (by decide) (by decide),
    W hdp (o := 32) (w := 8) (by decide) (by decide) (by decide),
    W hdp (o := 40) (w := 8) (by decide) (by decide) (by decide),
    by unfold NoWrap; decide, (W hdp (o := 0) (w := 56) (by decide) (by decide) rfl).1, by unfold NoWrap; decide⟩

/-- **A new thread's thread-locals** at `exD`. -/
theorem ex_fresh : FreshTls exD (exL.tb 1) := by
  have sbIn : ∀ {q}, InRange sbAddr 1 q → InRange (blockOf (exL.tb 1) (addrOf spawnHooksDtpoffLabel)) 9 q :=
    fun h ↦ by rw [eq_of_inRange1 h]; exact sb_in
  refine ⟨exD_tls_word hfit hD (w := (currentDtpoffLabel, 8)) (by decide) le_rfl fun i hi h ↦ ?_,
    exD_tls_word hfit hD (w := (startIdDtpoffLabel, 8)) (by decide) le_rfl fun i hi h ↦ ?_,
    exD_tls_word hfit hD (w := (spawnHooksDtpoffLabel, 9)) (by decide) (by norm_num) fun i hi h ↦ ?_, ?_⟩
  · exact ex_std hf hB (exL.tb 1) _ (by decide) (spawnHooksDtpoffLabel, 9) (by decide) (by decide) _
      (inRange_add (by norm_num) hi) (sbIn h)
  · exact ex_std hf hB (exL.tb 1) _ (by decide) (spawnHooksDtpoffLabel, 9) (by decide) (by decide) _
      (inRange_add (by norm_num) hi) (sbIn h)
  · have e := eq_of_inRange1 h
    unfold sbAddr at e
    have : BitVec.ofNat 64 i = 8#64 := by simpa using e
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have := memOf_head_word (x := (sbAddr, 1, 1)) (ws := exWs) (by show 1 ≤ 2 ^ 64; norm_num) (o := 0) (w := 1)
      le_rfl
    have e1 : ((sbAddr, 1, 1) : BitVec 64 × Nat × Nat).2.1 / 256 ^ 0 % 256 ^ 1 = 1 := by norm_num
    rw [show sbAddr + BitVec.ofNat 64 0 = sbAddr by simp, e1] at this
    exact this

/-- **The worker's record** at `exD`, its `Once` word `3`. -/
theorem ex_record : StartRecord exD exL.p exL.wp 1 := by
  have W := @exD_word _ f hf hB hfit hD
  have hr := recE_mem
  exact ⟨⟨2, W wl_mem (o := 0) (w := 8) (by decide) (by decide) (by decide), by norm_num⟩,
    W hr (o := 8) (w := 4) (by decide) (by decide) (by decide),
    (W hr (o := 0) (w := 8) (by decide) (by decide) rfl).1,
    by unfold NoWrap; decide, by unfold NoWrap; decide⟩

/-- **The worker at `thread_start`'s entry** (`StartAt.entry`, so `StartMid`), on `exD`, the others holding one
reference to its handle (the count `1 + 1`). -/
theorem exD_startAt (rt : Runtime) (hb : rt.budget ≤ 0x8000) :
    StartAt rt exSp1 (exL.tb 1) exBox exTp exDp exL.p exL.wp exNp 1 1 1 0 (X64.view wSt exD) exD :=
  .entry (ex_common hf hB hfit hD rt hb) rfl (wSt_rsp exD) (wSt_rdi exD) rfl (ex_box hf hB hfit hD)
    (ex_fresh hf hB hfit hD) (ex_record hf hB hfit hD)
    (exD_word hf hB hfit hD tpE_mem (o := 0) (w := 8) (by decide) (by decide) (by decide))

/-! ## The apart facts -/

omit [Host] hf hB hfit hD in
/-- **The start's stack is the worker's** (`StartStackIn`). -/
theorem ex_stackIn (rt : Runtime) (hb : rt.budget ≤ 0x8000) : StartStackIn exL 1 rt exSp1 := by
  intro q hq
  have hD8 : startDepth rt ≤ 0x8800 := by unfold startDepth startFrames; omega
  have := win_nat hD8 hq
  rw [exL_stack1]
  exact inRange_of_nat (by simp; omega) (by simp; omega)

omit hfit hD in
/-- **The start's bytes off its stack are apart from it** (`StartStackApart`). -/
theorem ex_stackApart (rt : Runtime) (hb : rt.budget ≤ 0x8000) :
    StartStackApart exL 1 rt exSp1 exBox exTp exDp exL.p exL.wp exNp 1 1 := by
  intro q hq hw
  have hD8 : startDepth rt ≤ 0x8800 := by unfold startDepth startFrames; omega
  have := win_nat hD8 hw
  rcases hq with h | h | h | h | h | h | h | h | h | h | h
  · rw [exL_tls1] at h; have := inR 0x70001760 160 h; omega
  · have := inR 0x700016F8 4 h; omega
  · have := inR 0x300000000000 24 h; omega
  · have := inR 0x42000100 56 h; omega
  · have := inR 0x40000240 16 h; omega
  · have := inR 0x41000018 8 h; omega
  · have := inR 0x41000020 4 h; omega
  · have := inR 0x50000100 40 h; omega
  · have := inR 0x42000200 0 h; omega
  · have := startImage_low hf hB h; omega
  · have := dtors_low hf hB h; omega

omit hfit hD in
/-- **The handle's count is apart from the kept bytes** (`StartCountApart`). -/
theorem ex_countApart : StartCountApart exL 1 exBox exTp exDp exL.p exL.wp exNp 1 1 := by
  intro q hq hk
  have := inR 0x50000100 8 hq
  rcases hk with h | h | h | h | h | h | h | h | h | h
  · rw [exL_stack1] at h; have := inR 0x60010000 0x10000 h; omega
  · rw [exL_tls1] at h; have := inR 0x70001760 160 h; omega
  · have := inR 0x300000000000 24 h; omega
  · have := inR 0x42000100 56 h; omega
  · have := inR 0x40000240 16 h; omega
  · have := inR 0x41000018 8 h; omega
  · have := inR 0x41000020 4 h; omega
  · have := inR 0x50000110 24 h; omega
  · have := inR 0x42000200 0 h; omega
  · have := startImage_low hf hB h; omega

omit hfit hD in
/-- **The box is apart from the other objects it keeps** (`StartBoxApart`). -/
theorem ex_boxApart : StartBoxApart exBox exDp exL.p exNp 1 := by
  intro q hq
  have := inR 0x300000000000 24 hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := inR 0x42000100 56 h; omega
  · have := inR 0x40000240 16 h; omega
  · have := inR 0x42000200 0 h; omega
  · have := startImage_low hf hB h; omega

omit hfit hD in
/-- A byte high enough, below the thread-locals' end and off the closure's data is none of the objects
`StartWordsApart.reads` names. -/
theorem reads_of_nat {q : BitVec 64} (h1 : 0x40000250 ≤ q.toNat) (h2 : q.toNat < 0x42000100 ∨ 0x42000200 ≤ q.toNat)
    (h3 : q.toNat < 0x70001800) :
    ¬ InRange exBox 24 q ∧ ¬ InRange exDp 56 q ∧ ¬ InRange (exL.p + BitVec.ofNat 64 poolWorkers) 16 q ∧
      ¬ InRange exNp (nameCopy 1) q ∧ ¬ StartImage q := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := inR 0x300000000000 24 h; omega
  · have := inR 0x42000100 56 h; omega
  · have := inR 0x40000240 16 h; omega
  · have := inR 0x42000200 0 h; omega
  · have := startImage_low hf hB h; omega

/-- **The words the start stores are apart from the other bytes it uses** (`StartWordsApart`). -/
theorem ex_wordsApart : StartWordsApart exL 1 (exL.tb 1) exBox exTp exDp exL.p exL.wp exNp 1 1 := by
  have b0 : ∀ r ∈ startTlsWords.map (fun w ↦ (blockOf (exL.tb 1) (addrOf w.1), w.2)), ∀ q, InRange r.1 r.2 q →
      0x70001760 ≤ q.toNat ∧ q.toNat < 0x70001800 := by
    intro r hr q hq
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact tls_nat hfit hD hw hq
  have b1 : ∀ r ∈ [(exL.wp + BitVec.ofNat 64 (workerBytes * 1 + workerThread), 8), (onceAddr exL.wp 1, 4)],
      ∀ q, InRange r.1 r.2 q → 0x41000018 ≤ q.toNat ∧ q.toNat < 0x41000024 := by
    intro r hr q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · have := inR 0x41000018 8 hq; omega
    · have := inR 0x41000020 4 hq; omega
  have b2 : ∀ r ∈ [(addrOf dtorsKeyLabel, 8)], ∀ q, InRange r.1 r.2 q → 0 ≤ q.toNat ∧ q.toNat < 0x40000000 := by
    intro r hr q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact ⟨Nat.zero_le _, dtors_low hf hB hq⟩
  have b3 : ∀ r ∈ [(exL.tb 1 + exL.errnoOff, 4)], ∀ q, InRange r.1 r.2 q →
      0x700016F8 ≤ q.toNat ∧ q.toNat < 0x700016FC := by
    intro r hr q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact inR 0x700016F8 4 hq
  have b4 : ∀ r ∈ [(exTp, 40)], ∀ q, InRange r.1 r.2 q → 0x50000100 ≤ q.toNat ∧ q.toNat < 0x50000128 := by
    intro r hr q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact inR 0x50000100 40 hq
  refine ⟨ex_cells hf hB (exL.tb 1), ex_std hf hB (exL.tb 1), ?_, ?_⟩
  · unfold startBlocks
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact sep b0 b1 (by norm_num)
      · exact sep b0 b2 (by norm_num)
      · exact sep b0 b3 (by norm_num)
      · exact sep b0 b4 (by norm_num)
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact sep b1 b2 (by norm_num)
      · exact sep b1 b3 (by norm_num)
      · exact sep b1 b4 (by norm_num)
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact sep b2 b3 (by norm_num)
      · exact sep b2 b4 (by norm_num)
    · intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact sep b3 b4 (by norm_num)
    · intro y hy
      cases hy
  · intro x hx r hr q hq
    unfold startBlocks at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have := b0 r hr q hq; exact reads_of_nat hf hB (by omega) (by omega) (by omega)
    · have := b1 r hr q hq; exact reads_of_nat hf hB (by omega) (by omega) (by omega)
    · have := b2 r hr q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, dtors_image hf hB hq⟩
      · have := inR 0x300000000000 24 h; omega
      · have := inR 0x42000100 56 h; omega
      · have := inR 0x40000240 16 h; omega
      · have := inR 0x42000200 0 h; omega
    · have := b3 r hr q hq; exact reads_of_nat hf hB (by omega) (by omega) (by omega)
    · have := b4 r hr q hq; exact reads_of_nat hf hB (by omega) (by omega) (by omega)

end

end

end ProverAsm.Threads.Examples
