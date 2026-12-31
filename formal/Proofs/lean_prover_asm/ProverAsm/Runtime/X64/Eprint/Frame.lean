module

public import ProverAsm.Runtime.X64.Eprint.Walks
import ProverAsm.Runtime.X64.Hrk.Steps
import all ProverAsm.Runtime.X64.Eprint.Walks

/-!
# `__eprint`: the state between two walks

`Mid`: a state of the body, from the entry `m0`, with the runtime at `σ`: what the run so far did (`Run`, its writes in `Wr`), and the
caller's registers and the return address in the frame. `envAt` is a walk's environment there. `Locked`: at the call of
`core::fmt::write`, with the lock taken; it gives the callee's precondition (`Locked.pre`). `Back`: at its return (`Locked.back`).
-/

namespace ProverAsm.Runtime.Eprint

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

@[expose] public section

/-- The frame: 112 bytes below the entry's RSP. -/
abbrev fr (m0 : MachineData) : BitVec 64 := rspOf m0 - 112#64

/-- The function's writes: its stack, `stderr`, and `EprintWrites`. -/
def Wr [Kraken.Labels] (tb : BitVec 64) (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  scratch m0 S p ∨ InRange (addrOf stderrLabel) 24 p ∨ EprintWrites tb m0.dmem p

/-- The writes of its own code after the first call: the locals, the lock, and for a new id the `ID` and the counter. -/
def Own [Kraken.Labels] (tb : BitVec 64) (m0 : MachineData) (p : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 112 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 40) ∨ InRange (addrOf stderrLabel) 16 p ∨
    wordOf m0.dmem (idCell tb) 8 = 0 ∧ (InRange (idCell tb) 8 p ∨ InRange (addrOf counterLabel) 8 p)

/-- The writes of a call that the function makes, with `S0` bytes of stack, `w` the writer's regions. -/
def Low [Kraken.Labels] (S0 : Nat) (w : List (BitVec 64 × Nat)) (m0 : MachineData) (p : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 112 - S0 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 112) ∨ InRegions w p

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(72, reg m0 .rbx), (80, reg m0 .r12), (88, reg m0 .r14), (96, reg m0 .r15), (104, reg m0 .rbp), (112, (retOf m0).toBitVec)]

/-- **A state of the body**, the runtime at `σ`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop where
  run : Run rt σ0 σ (Wr tb S m0) m0 m
  rbp : reg m .rbp = fr m0 + 104#64
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (fr m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- The walks' regions. -/
def rgs [Kraken.Labels] (tb : BitVec 64) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(fr m0, 120), (addrOf stderrLabel, 24), (idCell tb, 8), (addrOf counterLabel, 8)]

/-- The environment of a walk from `m`. -/
def envAt [Kraken.Labels] (tb : BitVec 64) (m0 m : MachineData) (vs : Nat → BitVec 64) (ret : BitVec 64) : Env :=
  Env.ofMachine m (rgs tb m0) vs ret

/-- `stderr`'s words while this thread has the lock once, and the thread's id drawn. -/
structure Held [Kraken.Labels] (tb : BitVec 64) (m0 m : MachineData) : Prop where
  ptr : WordAt m.dmem (fr m0 + 64#64) 8 (addrOf stderrLabel).toNat
  futex : WordAt m.dmem (addrOf stderrLabel + 8#64) 4 1
  count : WordAt m.dmem (addrOf stderrLabel + 12#64) 4 1
  borrow : WordAt m.dmem (addrOf stderrLabel + 16#64) 8 0
  id : IdStep tb m0.dmem m.dmem

/-- **At the call of `core::fmt::write`.** -/
structure Locked [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (M : Message) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop extends Mid rt S σ0 tb m0 σ m, Held tb m0 m where
  rsp : reg m .rsp = fr m0
  rdi : reg m .rdi = fr m0 + 32#64
  rsi : reg m .rsi = addrOf adapterVtable
  rdx : reg m .rdx = M.tpl
  rcx : reg m .rcx = M.args
  writer : WordAt m.dmem (fr m0 + 32#64) 8 (fr m0 + 64#64).toNat
  error : WordAt m.dmem (fr m0 + 40#64) 8 0

/-- **At its return.** -/
structure Back [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (m0 : MachineData) (σ : RtState)
    (m : MachineData) : Prop extends Mid rt S σ0 tb m0 σ m, Held tb m0 m where
  rsp : reg m .rsp = fr m0 + 8#64

end

public section

variable [Kraken.Labels] {rt : Runtime} {S S0 : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64} {M : Message} {m0 m m1 m2 : MachineData}
  {vs : Nat → BitVec 64} {ret : BitVec 64} {W : BitVec 64 → Prop}

/-! ## The entry's facts -/

omit [Kraken.Labels] in
/-- A range is part of a longer one. -/
theorem inRange_sub {a p : BitVec 64} {o n k : Nat} (hn : NoWrap a k) (ho : o + n ≤ k) (h : InRange (a + BitVec.ofNat 64 o) n p) :
    InRange a k p := by
  obtain ⟨i, hi, rfl⟩ := inRange_off h
  rw [addr_add]
  exact inRange_at hn (by omega)

omit [Kraken.Labels] in
theorem inRange_le {a p : BitVec 64} {n k : Nat} (h : n ≤ k) (hp : InRange a n p) : InRange a k p := Nat.lt_of_lt_of_le hp h

/-- The statics, one by one. -/
theorem stat_lock {p : BitVec 64} (h : InRange (addrOf stderrLabel) 24 p) : InRegions (eprintStatics tb) p := ⟨_, .head _, h⟩
theorem stat_id {p : BitVec 64} (h : InRange (idCell tb) 8 p) : InRegions (eprintStatics tb) p := ⟨_, .tail _ (.head _), h⟩
theorem stat_counter {p : BitVec 64} (h : InRange (addrOf counterLabel) 8 p) : InRegions (eprintStatics tb) p :=
  ⟨_, .tail _ (.tail _ (.head _)), h⟩
theorem stat_os {p : BitVec 64} (h : InRange (addrOf hrkOsFunctions) 8 p) : InRegions (eprintStatics tb) p :=
  ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩

theorem writes_stat {p : BitVec 64} (h : EprintWrites tb m0.dmem p) : InRegions (eprintStatics tb) p :=
  h.elim stat_os fun h ↦ h.2.elim stat_id stat_counter

namespace EprintPre

variable (E : EprintPre rt S σ0 tb M m0)
include E

/-- A static's byte: data memory, not the runtime's, off the stack, off the GOT slots. -/
theorem stat {p : BitVec 64} (h : InRegions (eprintStatics tb) p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧ ¬ scratchRet m0 S p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨r, hr, hp⟩ := h
  have hg := E.statics.got r hr
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  obtain ⟨h1, -, h3⟩ := E.statics.bytes r hr
  exact ⟨h1 i hi, (h3 i hi).1, (h3 i hi).2, fun l hl j hj h ↦ hg l hl j hj (h ▸ hp)⟩

/-- A byte of the stack. -/
theorem stack {p : BitVec 64} (h : scratchRet m0 S p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i :=
  ⟨stackOk_mapped E.call.1.1 h, E.call.1.2.2.2.1 p h, fun l hl i hi e ↦ E.call.1.2.2.2.2.2 l hl i hi (e ▸ h)⟩

theorem ret_iff {p : BitVec 64} : scratchRet m0 S p ↔ (rspOf m0).toNat - S ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff E.call.1.1.1 E.call.1.1.2.1

/-- What the function writes: data memory that is not the runtime's, off the GOT slots. -/
theorem wr {p : BitVec 64} (h : Wr tb S m0 p) :
    (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := by
  have hs : InRegions (eprintStatics tb) p → (m0.dmem.get? p).isSome ∧ ¬ σ0.own p ∧
      ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i := fun h ↦ ⟨(E.stat h).1, (E.stat h).2.1, (E.stat h).2.2.2⟩
  rcases h with h | h | h
  · refine E.stack (E.ret_iff.mpr ?_)
    rw [scratch_iff E.call.1.1.1] at h
    omega
  · exact hs (stat_lock h)
  · exact hs (writes_stat h)

/-- What the function only reads. -/
theorem read {p : BitVec 64} (h : Unwritten σ0 S (eprintStatics tb) m0 p) : ¬ Wr tb S m0 p := fun hw ↦ by
  rcases hw with hw | hw | hw
  · refine h.2.2.1 (E.ret_iff.mpr ?_)
    rw [scratch_iff E.call.1.1.1] at hw
    omega
  · exact h.2.2.2 (stat_lock hw)
  · exact h.2.2.2 (writes_stat hw)

/-- A byte of the frame. -/
theorem frame (hS : 112 ≤ S) {o : Nat} (ho : o < 120) :
    (fr m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 112 + o ∧ scratchRet m0 S (fr m0 + BitVec.ofNat 64 o) := by
  have h1 := E.call.1.1.1
  have h2 := E.call.1.1.2.1
  have hf : (fr m0).toNat = (rspOf m0).toNat - 112 := toNat_sub_of_le (S := 112) (Nat.le_trans hS h1)
  have h := toNat_add_of_lt (a := fr m0) (i := o) (by omega)
  refine ⟨by omega, E.ret_iff.mpr ?_⟩
  omega

theorem fr_wrap (hS : 112 ≤ S) : NoWrap (fr m0) 120 := by
  have h1 := E.call.1.1.1
  have h2 := E.call.1.1.2.1
  have hf : (fr m0).toNat = (rspOf m0).toNat - 112 := toNat_sub_of_le (S := 112) (Nat.le_trans hS h1)
  unfold NoWrap
  omega

theorem lock_wrap : NoWrap (addrOf stderrLabel) 24 := (E.statics.bytes _ (.head _)).2.1
theorem id_wrap : NoWrap (idCell tb) 8 := (E.statics.bytes _ (.tail _ (.head _))).2.1
theorem counter_wrap : NoWrap (addrOf counterLabel) 8 := (E.statics.bytes _ (.tail _ (.tail _ (.head _)))).2.1
theorem os_wrap : NoWrap (addrOf hrkOsFunctions) 8 := (E.statics.bytes _ (.tail _ (.tail _ (.tail _ (.head _))))).2.1

/-- The statics are pairwise apart. -/
theorem aparts : (Apart (addrOf stderrLabel) 24 (idCell tb) 8 ∧ Apart (addrOf stderrLabel) 24 (addrOf counterLabel) 8 ∧
    Apart (addrOf stderrLabel) 24 (addrOf hrkOsFunctions) 8) ∧ (Apart (idCell tb) 8 (addrOf counterLabel) 8 ∧
    Apart (idCell tb) 8 (addrOf hrkOsFunctions) 8) ∧ Apart (addrOf counterLabel) 8 (addrOf hrkOsFunctions) 8 := by
  have h := E.statics.apart
  simp only [eprintStatics, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    false_implies, implies_true, List.Pairwise.nil, and_true] at h
  exact h

/-- A static's byte is not one of another static. -/
theorem off_lock {p : BitVec 64} (h : InRange (addrOf stderrLabel) 24 p) :
    ¬ InRange (idCell tb) 8 p ∧ ¬ InRange (addrOf counterLabel) 8 p ∧ ¬ InRange (addrOf hrkOsFunctions) 8 p :=
  ⟨not_inRange_of_apart E.lock_wrap E.id_wrap E.aparts.1.1 h, not_inRange_of_apart E.lock_wrap E.counter_wrap E.aparts.1.2.1 h,
    not_inRange_of_apart E.lock_wrap E.os_wrap E.aparts.1.2.2 h⟩

theorem off_id {p : BitVec 64} (h : InRange (idCell tb) 8 p) :
    ¬ InRange (addrOf stderrLabel) 24 p ∧ ¬ InRange (addrOf counterLabel) 8 p ∧ ¬ InRange (addrOf hrkOsFunctions) 8 p :=
  ⟨fun h' ↦ (E.off_lock h').1 h, not_inRange_of_apart E.id_wrap E.counter_wrap E.aparts.2.1.1 h,
    not_inRange_of_apart E.id_wrap E.os_wrap E.aparts.2.1.2 h⟩

theorem off_counter {p : BitVec 64} (h : InRange (addrOf counterLabel) 8 p) :
    ¬ InRange (addrOf stderrLabel) 24 p ∧ ¬ InRange (idCell tb) 8 p ∧ ¬ InRange (addrOf hrkOsFunctions) 8 p :=
  ⟨fun h' ↦ (E.off_lock h').2.1 h, fun h' ↦ (E.off_id h').2.1 h, not_inRange_of_apart E.counter_wrap E.os_wrap E.aparts.2.2 h⟩

/-! ## A run's writes -/

theorem own_wr (hS : 112 ≤ S) {p : BitVec 64} (h : Own tb m0 p) : Wr tb S m0 p := by
  have h1 := E.call.1.1.1
  rcases h with h | h | h
  · refine .inl ?_
    rw [scratch_iff h1]
    omega
  · exact .inr (.inl (inRange_le (by decide) h))
  · exact .inr (.inr (.inr h))

theorem own_os (hS : 112 ≤ S) {p : BitVec 64} (h : Own tb m0 p) : ¬ InRange (addrOf hrkOsFunctions) 8 p := fun ho ↦ by
  rcases h with h | h | h
  · refine (E.stat (stat_os ho)).2.2.1 (E.ret_iff.mpr ?_)
    omega
  · exact (E.off_lock (inRange_le (by decide) h)).2.2 ho
  · exact h.2.elim (fun h ↦ (E.off_id h).2.2 ho) fun h ↦ (E.off_counter h).2.2 ho

theorem not_own {p : BitVec 64} (hr : Run rt σ0 σ (Wr tb S m0) m0 m) (h : Wr tb S m0 p) : ¬ σ.own p ∧ (m.dmem.get? p).isSome :=
  let ⟨h1, h2, _⟩ := E.wr h; ⟨hr.not_own h1 h2, hr.kept p h1 h2⟩

/-- **A walk's environment is well formed.** -/
theorem env_wf (hS : 112 ≤ S) (hr : Run rt σ0 σ (Wr tb S m0) m0 m) : (envAt tb m0 m vs ret).WFRo := by
  have hf := E.fr_wrap hS
  have hap : ∀ r ∈ eprintStatics tb, 0 < r.2 → Apart (fr m0) 120 r.1 r.2 := fun r hr h0 ↦
    apart_of_off (by decide) h0 hf (E.statics.bytes r hr).2.1 fun i hi h ↦ (E.stat ⟨r, hr, h⟩).2.2.1 (E.frame hS hi).2
  have hst : ∀ r ∈ eprintStatics tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := fun r hr' ↦
    let ⟨h1, h2, h3⟩ := E.statics.bytes r hr'
    ⟨fun i hi ↦ hr.kept _ (h1 i hi) (h3 i hi).1, h2⟩
  refine wfRo_split (rgs tb m0) [] rfl rfl (fun r hr' ↦ ?_) (.cons (fun r hr' ↦ ?_) (.cons (fun r hr' ↦ ?_) (.cons (fun r hr' ↦ ?_)
    (.cons nofun .nil)))) nofun
  · simp only [rgs, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨fun i hi ↦ let ⟨h1, h2, _⟩ := E.stack (E.frame hS hi).2; hr.kept _ h1 h2, hf⟩
    · exact hst _ (.head _)
    · exact hst _ (.tail _ (.head _))
    · exact hst _ (.tail _ (.tail _ (.head _)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact hap _ (.head _) (Nat.zero_lt_succ _)
    · exact hap _ (.tail _ (.head _)) (Nat.zero_lt_succ _)
    · exact hap _ (.tail _ (.tail _ (.head _))) (Nat.zero_lt_succ _)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · exact E.aparts.1.1
    · exact E.aparts.1.2.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    exact E.aparts.2.1.1

/-- **A walk's writes are a `Run`.** -/
theorem leaf_run (hS : 112 ≤ S) (hr : Run rt σ0 σ (Wr tb S m0) m0 m) {S1 : SState} (hm : Match (envAt tb m0 m vs ret) S1 m1)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S1 lim = true) (hl : ∀ p, InLim (envAt tb m0 m vs ret) lim p → Own tb m0 p) :
    Run rt σ σ (Own tb m0) m m1 := by
  have hwf := E.env_wf (vs := vs) (ret := ret) hS hr
  have hs : SameOutside m.dmem m1.dmem (Own tb m0) := (hm.sameOutside_within hwf hw).mono hl
  exact Run.of_writes hr.rtAt (hm.kept_ro hwf) hs (fun p hp ↦ (E.not_own hr (E.own_wr hS hp)).1)
    (fun p hp ↦ (E.not_own hr (E.own_wr hS hp)).2) (fun l hl i hi h ↦ (E.wr (E.own_wr hS h)).2.2 l hl i hi rfl)
    (.inl fun i hi ↦ hs _ fun h ↦ E.own_os hS h (inRange_at E.os_wrap hi))

/-- The ranges of a walk that takes the lock, and draws an id where `n` is `0`. -/
theorem lim_own (hS : 112 ≤ S) {b : Bool} (hb : b = true → wordOf m0.dmem (idCell tb) 8 = 0) {p : BitVec 64}
    (h : InLim (envAt tb m0 m vs ret) ([(0, 0, 72), (1, 0, 16)] ++ if b = true then [(2, 0, 8), (3, 0, 8)] else []) p) : Own tb m0 p := by
  have h1 := E.call.1.1.1
  have hf : (fr m0).toNat = (rspOf m0).toNat - 112 := toNat_sub_of_le (S := 112) (Nat.le_trans hS h1)
  have hlw := E.lock_wrap
  obtain ⟨q, hq, a, sz, ha, h2, h3⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases ha
      refine .inl ?_
      simp only at h2 h3
      omega
    · cases ha
      refine .inr (.inl ((Sym.inRange_iff (by unfold NoWrap at hlw; omega)).mpr ?_))
      simp only at h2 h3
      omega
  · cases b
    · cases hq
    · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · cases ha
        exact .inr (.inr ⟨hb rfl, .inl ((Sym.inRange_iff E.id_wrap).mpr (by simp only at h2 h3; omega))⟩)
      · cases ha
        exact .inr (.inr ⟨hb rfl, .inr ((Sym.inRange_iff E.counter_wrap).mpr (by simp only at h2 h3; omega))⟩)

/-! ## The words that a stretch keeps -/

/-- The bytes of a word of the frame. -/
theorem word_frame (hS : 112 ≤ S) (hr : Run rt σ0 σ (Wr tb S m0) m0 m) (hr' : Run rt σ σ' W m m1) {o n v : Nat} (ho : o + n ≤ 120)
    (hW : ∀ p : BitVec 64, (rspOf m0).toNat - 112 + o ≤ p.toNat → p.toNat < (rspOf m0).toNat - 112 + o + n → scratchRet m0 S p → ¬ W p)
    (h : WordAt m.dmem (fr m0 + BitVec.ofNat 64 o) n v) : WordAt m1.dmem (fr m0 + BitVec.ofNat 64 o) n v := by
  refine hr'.word h (fun i hi ↦ ?_) fun i hi ↦ ?_ <;> rw [addr_add] <;> obtain ⟨h1, h2⟩ := E.frame hS (o := o + i) (by omega)
  · exact hr.not_own (E.stack h2).1 (E.stack h2).2.1
  · exact hW _ (by omega) (by omega) h2

/-- The bytes of a word of a static. -/
theorem word_stat (hr : Run rt σ0 σ (Wr tb S m0) m0 m) (hr' : Run rt σ σ' W m m1) {r : BitVec 64 × Nat} (hs : r ∈ eprintStatics tb)
    {o n v : Nat} (ho : o + n ≤ r.2) (hW : ∀ p, InRange (r.1 + BitVec.ofNat 64 o) n p → InRegions (eprintStatics tb) p → ¬ W p)
    (h : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m1.dmem (r.1 + BitVec.ofNat 64 o) n v := by
  have hn := (E.statics.bytes r hs).2.1
  have hb : ∀ i < n, InRegions (eprintStatics tb) (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨r, hs, by rw [addr_add]; exact inRange_at hn (by omega)⟩
  refine hr'.word h (fun i hi ↦ ?_) fun i hi ↦ hW _ ?_ (hb i hi)
  · exact hr.not_own (E.stat (hb i hi)).1 (E.stat (hb i hi)).2.1
  · unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold NoWrap at hn; have := r.1.isLt; omega)]
    exact hi

/-- **A stretch that leaves the upper part of the frame keeps a state of the body.** -/
theorem mid (hS : 112 ≤ S) (hM : Mid rt S σ0 tb m0 σ m) (hr : Run rt σ σ' W m m1) (hW : ∀ p, W p → Wr tb S m0 p)
    (hhi : ∀ p, W p → scratchRet m0 S p → p.toNat < (rspOf m0).toNat - 40) (h1 : reg m1 .rbp = fr m0 + 104#64)
    (h2 : reg m1 .r13 = reg m0 .r13) (h3 : m1.df = false) : Mid rt S σ0 tb m0 σ' m1 := by
  refine ⟨hM.run.trans (hr.mono hW), h1, h2, h3, fun q hq ↦ ?_⟩
  have h0 := E.call.1.1.1
  have hq1 : 72 ≤ q.1 ∧ q.1 ≤ 112 := by
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  refine E.word_frame hS hM.run hr (by omega) (fun p hp _ hs hw ↦ ?_) (hM.saved q hq)
  have := hhi p hw hs
  omega

theorem own_hi {p : BitVec 64} (h : Own tb m0 p) (hs : scratchRet m0 S p) : p.toNat < (rspOf m0).toNat - 40 := by
  rcases h with h | h | h
  · exact h.2
  · exact absurd hs (E.stat (stat_lock (inRange_le (by decide) h))).2.2.1
  · exact absurd hs (h.2.elim (fun h ↦ (E.stat (stat_id h)).2.2.1) fun h ↦ (E.stat (stat_counter h)).2.2.1)

/-! ## The calls -/

/-- The writer's regions: its error in the frame, the borrow flag, `OS_FUNCTIONS`. -/
theorem writer_cases (hS : 112 ≤ S) {p : BitVec 64} (h : InRegions (writerRegions (fr m0 + 32#64)) p) :
    (scratchRet m0 S p ∧ (rspOf m0).toNat - 112 + 40 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 112 + 48) ∨
      InRange (addrOf stderrLabel + BitVec.ofNat 64 16) 8 p ∨ InRange (addrOf hrkOsFunctions) 8 p := by
  obtain ⟨r, hr, hp⟩ := h
  simp only [writerRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    simp only at hi
    obtain ⟨h1, h2⟩ := E.frame hS (o := 40 + i) (by omega)
    have e : fr m0 + 32#64 + 8#64 + BitVec.ofNat 64 i = fr m0 + BitVec.ofNat 64 (40 + i) := by
      rw [addr_add, addr_add, show 32 + (8 + i) = 40 + i by omega]
    simp only [e]
    exact .inl ⟨h2, by omega, by omega⟩
  · exact .inr (.inl hp)
  · exact .inr (.inr hp)

theorem borrow_lock {p : BitVec 64} (h : InRange (addrOf stderrLabel + BitVec.ofNat 64 16) 8 p) :
    InRange (addrOf stderrLabel) 24 p := inRange_sub E.lock_wrap (by decide) h

theorem low_wr (hS : 112 + S0 ≤ S) {p : BitVec 64} (h : Low S0 (writerRegions (fr m0 + 32#64)) m0 p) : Wr tb S m0 p := by
  have h1 := E.call.1.1.1
  rcases h with h | h
  · refine .inl ?_
    rw [scratch_iff h1]
    omega
  rcases E.writer_cases (by omega) h with ⟨-, h⟩ | h | h
  · refine .inl ?_
    rw [scratch_iff h1]
    omega
  · exact .inr (.inl (E.borrow_lock h))
  · exact .inr (.inr (.inl h))

theorem low_hi (hS : 112 + S0 ≤ S) {p : BitVec 64} (h : Low S0 (writerRegions (fr m0 + 32#64)) m0 p) (hs : scratchRet m0 S p) :
    p.toNat < (rspOf m0).toNat - 40 := by
  have h1 := E.call.1.1.1
  rcases h with h | h
  · omega
  rcases E.writer_cases (by omega) h with h | h | h
  · omega
  · exact absurd hs (E.stat (stat_lock (E.borrow_lock h))).2.2.1
  · exact absurd hs (E.stat (stat_os h)).2.2.1

/-- A static's byte that such a call writes. -/
theorem low_stat (hS : 112 + S0 ≤ S) {p : BitVec 64} (h : Low S0 (writerRegions (fr m0 + 32#64)) m0 p)
    (hs : InRegions (eprintStatics tb) p) : InRange (addrOf stderrLabel + BitVec.ofNat 64 16) 8 p ∨ InRange (addrOf hrkOsFunctions) 8 p := by
  have hn := (E.stat hs).2.2.1
  rcases h with h | h
  · refine absurd (E.ret_iff.mpr ?_) hn
    omega
  · exact (E.writer_cases (by omega) h).resolve_left fun h ↦ hn h.1

/-- **The precondition of a call**, RSP at the frame's base. -/
theorem call_pre (hS : 112 + S0 ≤ S) (hr : Run rt σ0 σ (Wr tb S m0) m0 m) (h1 : reg m .rsp = fr m0) (hd : m.df = false) :
    CallPre rt S0 σ m := by
  have h0 := E.call.1.1.1
  have h2 := E.call.2.2
  refine ⟨hr.rtPre E.call.1 h1 hS, hd, ?_⟩
  rw [show rspOf m = fr m0 from h1, toNat_sub_of_le (S := 112) (by omega)]
  omega

theorem call_scr (hS : 112 + S0 ≤ S) (h1 : reg m .rsp = fr m0) {p : BitVec 64} :
    (scratch m S0 p ↔ (rspOf m0).toNat - 112 - S0 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 112) ∧
      (scratchRet m S0 p ↔ (rspOf m0).toNat - 112 - S0 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - 112 + 8) := by
  have h0 := E.call.1.1.1
  have h2 := E.call.1.1.2.1
  have hf : (rspOf m).toNat = (rspOf m0).toNat - 112 := by
    rw [show rspOf m = fr m0 from h1]
    exact toNat_sub_of_le (S := 112) (by omega)
  rw [scratch_iff (by omega), scratchRet_iff (by omega) (by omega), hf]
  exact ⟨.rfl, .rfl⟩

/-- **A byte that the function has not written, or one of its frame above the call's return address, is not for the call.** -/
theorem unwritten (hS : 112 + S0 ≤ S) (hr : Run rt σ0 σ (Wr tb S m0) m0 m) (h1 : reg m .rsp = fr m0) {p : BitVec 64}
    (h2 : (m0.dmem.get? p).isSome) (h3 : ¬ σ0.own p) (h4 : ¬ scratchRet m0 S p ∨ (rspOf m0).toNat - 112 + 8 ≤ p.toNat)
    (h5 : ¬ InRegions (writerRegions (fr m0 + 32#64)) p) : Unwritten σ S0 (writerRegions (fr m0 + 32#64)) m p := by
  refine ⟨hr.kept p h2 h3, hr.not_own h2 h3, fun h ↦ ?_, h5⟩
  rw [(E.call_scr hS h1).2] at h
  rcases h4 with h4 | h4
  · refine h4 (E.ret_iff.mpr ?_)
    omega
  · omega

/-- **The message and the image's words are there at the call.** -/
theorem message (hS : 112 + S0 ≤ S) (hr : Run rt σ0 σ (Wr tb S m0) m0 m) (h1 : reg m .rsp = fr m0) :
    MessageAt σ S0 (writerRegions (fr m0 + 32#64)) M m := by
  have hu : ∀ p, Unwritten σ0 S (eprintStatics tb) m0 p → Unwritten σ S0 (writerRegions (fr m0 + 32#64)) m p := fun p h ↦
    E.unwritten hS hr h1 h.1 h.2.1 (.inl h.2.2.1) fun hw ↦ by
      rcases E.writer_cases (by omega) hw with hw | hw | hw
      · exact h.2.2.1 hw.1
      · exact h.2.2.2 (stat_lock (E.borrow_lock hw))
      · exact h.2.2.2 (stat_os hw)
  refine ⟨fun w hw ↦ ?_, M.frame _ _ E.msg.is fun p hp ↦ ?_, fun p hp ↦ hu p (E.msg.foot p hp)⟩
  · obtain ⟨h2, h3⟩ := E.msg.words w hw
    exact ⟨hr.word h2 (fun i hi ↦ (h3 i hi).2.1) fun i hi ↦ E.read (h3 i hi), fun i hi ↦ hu _ (h3 i hi)⟩
  · have h := E.msg.foot p hp
    exact hr.get_eq h.1 h.2.1 (E.read h)

/-- **`core::fmt::write`'s precondition.** -/
theorem write_pre (hS : 112 + S0 ≤ S) (h : Locked rt S σ0 tb M m0 σ m) : WritePre rt S0 σ M m := by
  have hS' : 112 ≤ S := by omega
  have h0 := E.call.1.1.1
  have hr := h.run
  have hfw := E.fr_wrap hS'
  have hlw := E.lock_wrap
  have ho : ∀ o < 120, 8 ≤ o → (o < 40 ∨ 48 ≤ o) →
      Unwritten σ S0 (writerRegions (fr m0 + 32#64)) m (fr m0 + BitVec.ofNat 64 o) := fun o h1 h2 h3 ↦ by
    obtain ⟨h4, h5⟩ := E.frame hS' h1
    refine E.unwritten hS hr h.rsp (E.stack h5).1 (E.stack h5).2.1 (.inr (by omega)) fun hw ↦ ?_
    rcases E.writer_cases hS' hw with hw | hw | hw
    · omega
    · exact (E.stat (stat_lock (E.borrow_lock hw))).2.2.1 h5
    · exact (E.stat (stat_os hw)).2.2.1 h5
  have hcb : ∀ p, Wr tb S m0 p → (∀ hs : scratchRet m0 S p, (rspOf m0).toNat - 112 + 8 ≤ p.toNat) →
      (m.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ¬ scratchRet m S0 p := fun p hw hs ↦ by
    refine ⟨(E.not_own hr hw).2, (E.not_own hr hw).1, fun h' ↦ ?_⟩
    rw [(E.call_scr hS h.rsp).2] at h'
    have := hs (E.ret_iff.mpr (by omega))
    omega
  have e40 : fr m0 + 32#64 + 8#64 = fr m0 + BitVec.ofNat 64 40 := addr_add _ _ _
  have hw40 : NoWrap (fr m0 + BitVec.ofNat 64 40) 8 := by
    have := (E.frame hS' (o := 40) (by decide)).1
    unfold NoWrap at hfw ⊢
    omega
  have hw32 : NoWrap (fr m0 + 32#64) 8 := by
    have : (fr m0 + 32#64).toNat = _ := (E.frame hS' (o := 32) (by decide)).1
    unfold NoWrap at hfw ⊢
    omega
  have hw64 : NoWrap (fr m0 + 64#64) 8 := by
    have : (fr m0 + 64#64).toNat = _ := (E.frame hS' (o := 64) (by decide)).1
    unfold NoWrap at hfw ⊢
    omega
  have hw16 : NoWrap (addrOf stderrLabel + BitVec.ofNat 64 16) 8 := by
    unfold NoWrap at hlw ⊢
    rw [toNat_add_of_lt (by omega)]
    omega
  have hreg : ∀ r ∈ writerRegions (fr m0 + 32#64), NoWrap r.1 r.2 ∧ 0 < r.2 := fun r hr ↦ by
    simp only [writerRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [e40]
      exact ⟨hw40, Nat.zero_lt_succ _⟩
    · exact ⟨hw16, Nat.zero_lt_succ _⟩
    · exact ⟨E.os_wrap, Nat.zero_lt_succ _⟩
  have hin : ∀ r ∈ writerRegions (fr m0 + 32#64), ∀ i < r.2, InRegions (writerRegions (fr m0 + 32#64)) (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ ⟨r, hr, inRange_at (hreg r hr).1 hi⟩
  refine ⟨E.call_pre hS hr h.rsp h.df, h.rsi, h.rdx, h.rcx, ⟨fr m0 + 64#64, ?_⟩, ?_, h.borrow, ?_, ?_⟩ <;> rw [h.rdi]
  · refine ⟨h.writer, h.ptr, ⟨hw32, hw64⟩, fun i hi ↦ ⟨?_, ?_⟩⟩
    · rw [addr_add]
      exact ho _ (by omega) (by omega) (by omega)
    · rw [addr_add]
      exact ho _ (by omega) (by omega) (by omega)
  · rw [e40]
    exact h.error
  · refine ⟨fun r hr' ↦ ?_, ?_, fun r hr' l hl i hi hp ↦ ?_⟩
    · have hx : ∀ i < r.2, _ := fun i hi ↦ hcb (r.1 + BitVec.ofNat 64 i) (E.low_wr hS (.inr (hin r hr' i hi))) fun hs ↦ by
        rcases E.writer_cases hS' (hin r hr' i hi) with hw | hw | hw
        · omega
        · exact absurd hs (E.stat (stat_lock (E.borrow_lock hw))).2.2.1
        · exact absurd hs (E.stat (stat_os hw)).2.2.1
      exact ⟨fun i hi ↦ (hx i hi).1, (hreg r hr').1, fun i hi ↦ (hx i hi).2⟩
    · have hfs : ∀ {a : BitVec 64} {n : Nat}, 0 < n → NoWrap a n → (∀ p, InRange a n p → ¬ scratchRet m0 S p) →
          Apart (fr m0 + 32#64 + 8#64) 8 a n := fun h1 h2 h3 ↦ by
        rw [e40]
        refine apart_of_off (by decide) h1 hw40 h2 fun i hi hp ↦ h3 _ hp ?_
        rw [addr_add]
        exact (E.frame hS' (by omega)).2
      refine .cons (fun r hr' ↦ ?_) (.cons (fun r hr' ↦ ?_) (.cons nofun .nil))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact hfs (Nat.zero_lt_succ _) hw16 fun p hp ↦ (E.stat (stat_lock (E.borrow_lock hp))).2.2.1
        · exact hfs (Nat.zero_lt_succ _) E.os_wrap fun p hp ↦ (E.stat (stat_os hp)).2.2.1
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact apart_of_off (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hw16 E.os_wrap fun i hi hp ↦
          (E.off_lock (E.borrow_lock (inRange_at hw16 hi))).2.2 hp
    · exact (E.wr (E.low_wr hS (.inr ⟨r, hr', hp⟩))).2.2 l hl i hi rfl
  · exact E.message hS hr h.rsp

/-- **`core::fmt::write`'s return.** -/
theorem write_back (hS : 112 + S0 ≤ S) (h : Locked rt S σ0 tb M m0 σ m) {e : BitVec 64} {K : MachineData → MachineData → Prop}
    (hp : WritePost rt S0 σ e K m m1) (hsp : rspOf m1 = rspOf m + 8#64) : ∃ σ', Back rt S σ0 tb m0 σ' m1 := by
  have hS' : 112 ≤ S := by omega
  obtain ⟨⟨σ', h1, h2, h3, h4⟩, h5, h6, h7, -⟩ := hp
  rw [h.rdi] at h1
  have hr : Run rt σ σ' (Low S0 (writerRegions (fr m0 + 32#64)) m0) m m1 :=
    Run.of_post h1 h2 h3 h4 (fun p hp ↦ hp.imp (E.call_scr hS h.rsp).1.mp id) h6
  have hreg := h1.1.1
  have hs : ∀ {r : BitVec 64 × Nat}, r ∈ eprintStatics tb → ∀ {o n v : Nat}, o + n ≤ r.2 →
      (∀ p, InRange (r.1 + BitVec.ofNat 64 o) n p → ¬ InRange (addrOf stderrLabel + BitVec.ofNat 64 16) 8 p ∧
        ¬ InRange (addrOf hrkOsFunctions) 8 p) → WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v →
      WordAt m1.dmem (r.1 + BitVec.ofNat 64 o) n v := fun hr' o n v ho hn hw ↦
    E.word_stat h.run hr hr' ho (fun p hp hs hl ↦ (E.low_stat hS hl hs).elim (hn p hp).1 (hn p hp).2) hw
  have hl : ∀ o, o + 4 ≤ 16 → ∀ v, WordAt m.dmem (addrOf stderrLabel + BitVec.ofNat 64 o) 4 v →
      WordAt m1.dmem (addrOf stderrLabel + BitVec.ofNat 64 o) 4 v := fun o ho v hw ↦ by
    refine hs (r := (addrOf stderrLabel, 24)) (.head _) (by simp only; omega) (fun p hp ↦ ⟨fun hq ↦ ?_, ?_⟩) hw
    · have hlw := E.lock_wrap
      unfold NoWrap at hlw
      simp only at hp
      rw [Sym.inRange_iff (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega)] at hp hq
      omega
    · exact (E.off_lock (inRange_sub E.lock_wrap (by omega) hp)).2.2
  have hz : ∀ {a : BitVec 64}, a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  refine ⟨σ', ⟨E.mid hS' h.toMid hr (fun p ↦ E.low_wr hS) (fun p ↦ E.low_hi hS) ((hreg .rbp rfl).trans h.rbp)
    ((hreg .r13 rfl).trans h.r13) h5, ⟨?_, hl 8 (by decide) _ h.futex, hl 12 (by decide) _ h.count, h7, ?_, ?_⟩,
    hsp.trans (by rw [show rspOf m = _ from h.rsp])⟩⟩
  · refine E.word_frame hS' h.run hr (o := 64) (by decide) (fun p h8 h9 hs' hl' ↦ ?_) h.ptr
    have h0 := E.call.1.1.1
    rcases hl' with hl' | hl'
    · omega
    rcases E.writer_cases hS' hl' with hw | hw | hw
    · omega
    · exact (E.stat (stat_lock (E.borrow_lock hw))).2.2.1 hs'
    · exact (E.stat (stat_os hw)).2.2.1 hs'
  · have := hs (r := (idCell tb, 8)) (.tail _ (.head _)) (o := 0) (n := 8) (Nat.le_refl _) (fun p hp ↦ by
      rw [hz] at hp
      exact ⟨fun hq ↦ (E.off_id hp).1 (E.borrow_lock hq), (E.off_id hp).2.2⟩) (by rw [hz]; exact h.id.1)
    rwa [hz] at this
  · have := hs (r := (addrOf counterLabel, 8)) (.tail _ (.tail _ (.head _))) (o := 0) (n := 8) (Nat.le_refl _) (fun p hp ↦ by
      rw [hz] at hp
      exact ⟨fun hq ↦ (E.off_counter hp).1 (E.borrow_lock hq), (E.off_counter hp).2.2⟩) (by rw [hz]; exact h.id.2)
    rwa [hz] at this

end EprintPre

end

end ProverAsm.Runtime.Eprint
