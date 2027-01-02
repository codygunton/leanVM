module

public import ProverAsm.Runtime.AllocWalk
public import ProverAsm.Runtime.X64.CallRule
public import ProverX64V3Clmul.KeccakGkr.Frame
import ProverAsm.Heavy

/-!
# Jobs that fold into their worker's slot: one loop theorem (x86-64)

`parallel::drain_into_slots` runs a claim so: it asks `__tls_get_addr` for its thread's number, takes this worker's slot, folds its tasks into the slot's
value one after the other, and puts the value back. A task may also write bytes of its own, as in `map_reduce_chunks_mut`.

- `SlotTasks`: what such a job is: the bytes that every claim reads, the slots, the bytes that task `t` writes and what it leaves there.
- `SlotTasks.Ok`: what the job shows of these sets, once. `SlotTasks.use`: the claims share nothing but their worker's slot, which is the premise of
  `ClaimRunSlots.dispatch`.
- `Entry`: what a claim finds at its entry, and, in the memory that the call of `__tls_get_addr` leaves, at the call's return.
- `AtCall`, `Back`: the machine at that call and at its return. `Turns`: one task, and the end.
- `SlotTasks.run_of_turns`: **the contract `ClaimRunSlots` from four runs of the code**: to the call, from it to the first task, one task, the return.

No slot holds a heap block, and no claim of such a job stops, so the set of stops is free.
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **A job of tasks that fold into slots.** -/
structure SlotTasks where
  /-- The bytes that every claim reads. -/
  R : BitVec 64 → Prop
  /-- The slots, without heap blocks. -/
  K : ProverAsm.Runtime.Slots
  /-- The bytes that task `t` writes besides the slot. It may read them: they still hold what they held at the dispatch's start. -/
  P : Nat → BitVec 64 → Prop
  /-- What memory holds in `P t` after task `t`. -/
  New : Nat → DataMem → Prop

namespace SlotTasks

/-- The tasks of a claim, in order. -/
def tasks (c : Claim) : List Nat := List.range' c.start (c.stop - c.start)

variable (J : SlotTasks)

/-- The bytes of claim `c`'s tasks. -/
def Own (c : Claim) (q : BitVec 64) : Prop := ∃ t ∈ tasks c, J.P t q

/-- What claim `c` writes: its worker's slot, and its tasks' bytes. -/
def W (c : Claim) (q : BitVec 64) : Prop := J.K.V c.worker q ∨ J.Own c q

/-- What claim `c` leaves besides its slot: no block, and its tasks' bytes. -/
def Q (c : Claim) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop := bs = [] ∧ ∀ t ∈ tasks c, J.New t d

/-- **What a job of `n` tasks and `T` workers shows of its bytes**, `B` all of them, `e` the memory at the dispatch's start. -/
structure Ok [Kraken.Labels] (T n : Nat) (B : BitVec 64 → Prop) (e : DataMem) : Prop where
  noBlock : ∀ w d, J.K.H w d = []
  reads : ∀ q, J.R q → B q ∧ (∀ w < T, ¬ J.K.V w q) ∧ ∀ t < n, ¬ J.P t q
  slot : ∀ w < T, ∀ q, J.K.V w q → B q ∧ ∀ w' < T, J.K.V w' q → w = w'
  own : ∀ t < n, ∀ q, J.P t q → B q ∧ (∀ w < T, ¬ J.K.V w q) ∧ ∀ s < n, J.P s q → s = t
  /-- The claims do not write the runtime's GOT slots. -/
  got : ∀ q, HeapGot q → (∀ w < T, ¬ J.K.V w q) ∧ ∀ t < n, ¬ J.P t q
  new : ∀ t < n, ∀ d d', J.New t d → (∀ q, J.P t q → d'.get? q = d.get? q) → J.New t d'
  keep : ∀ w ks d d', J.K.I w ks d → (∀ q, J.K.V w q → d'.get? q = d.get? q) → J.K.I w ks d'
  init : ∀ w < T, J.K.I w [] e
  /-- `WORKER_ID`'s `tls_index`, whose offset is zero. -/
  idx : NoWrap (addrOf workerIdTlsIndexLabel) 16 ∧ (∀ q, InRange (addrOf workerIdTlsIndexLabel) 16 q → J.R q) ∧
    WordAt e (addrOf workerIdTlsIndexLabel + 8#64) 8 0

end SlotTasks

variable [Kraken.Labels]

/-- The bytes that claim `c`, entered at `m`, may read. -/
def Rd (J : SlotTasks) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (q : BitVec 64) : Prop :=
  J.R q ∨ J.W c q ∨ scratchRet m S q ∨ Num tb q ∨ HeapGot q

/-- The bytes that it may write. -/
def Wr (J : SlotTasks) (S : Nat) (c : Claim) (m : MachineData) (q : BitVec 64) : Prop := J.W c q ∨ scratchRet m S q

/-- **What claim `c` finds at its entry `m`**, `e` the memory at the dispatch's start: RDI the job's environment, its range, its stack, its worker's
number, its own bytes as in `e`, and a slot that earlier claims of the worker left. The same holds of `m` with the memory after the call of `__tls_get_addr`. -/
structure Entry (J : SlotTasks) (S T n : Nat) (B : BitVec 64 → Prop) (e : DataMem) (data tb : BitVec 64) (c : Claim) (m : MachineData) : Prop where
  claim : ClaimOf T n c
  rdi : reg m .rdi = data
  rsi : (reg m .rsi).toNat = c.start
  rdx : (reg m .rdx).toNat = c.stop
  stack : StackOk m S
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  off : ∀ q, scratchRet m S q → ¬ B q ∧ GotApart q 1
  num : NumSeen S B tb c.worker m
  mapped : ∀ q, J.R q ∨ J.W c q → (m.dmem.get? q).isSome
  reads : ∀ q, J.R q ∨ J.Own c q → m.dmem.get? q = e.get? q
  slot : ∃ ks, J.K.I c.worker ks m.dmem
  got : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8

/-- From memory `d` to `d'` only bytes of `W` and the claim's stack changed. -/
def Moved (S : Nat) (W : BitVec 64 → Prop) (m : MachineData) (d d' : DataMem) : Prop :=
  SameOutside d d' (fun q ↦ W q ∨ scratch m S q) ∧ Kept d d'

/-- **At the call of `__tls_get_addr`**, `f` bytes below the claim's entry. -/
structure AtCall (S f : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  rsp : rspOf st.data = rspOf m - BitVec.ofNat 64 f
  rdi : reg st.data .rdi = addrOf workerIdTlsIndexLabel
  moved : Moved S (fun _ ↦ False) m m.dmem st.data.dmem
  df : st.data.df = false

/-- **Back from the call at `st1`**, in the memory `d`: RAX is the address of the thread's variable, the callee-saved registers and the frame are kept. -/
structure Back (f : Nat) (tb : BitVec 64) (st1 : MachineState) (d : DataMem) (st : MachineState) : Prop where
  mem : st.data.dmem = d
  pc : st.pc = retOf st1.data
  rsp : rspOf st.data = rspOf st1.data + 8#64
  rax : reg st.data .rax = tb
  regs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = st1.data.regs.get64 r
  df : st.data.df = false
  frame : ∀ i < f + 8, d.get? (rspOf st1.data + BitVec.ofNat 64 i) = st1.data.dmem.get? (rspOf st1.data + BitVec.ofNat 64 i)

/-- At task `t`, what the claim reads, its number, and the bytes of the tasks from `t` on are as in `m`. -/
def Here (J : SlotTasks) (tb : BitVec 64) (c : Claim) (m : MachineData) (t : Nat) (d : DataMem) : Prop :=
  Kept m.dmem d ∧ ∀ q, J.R q ∨ Num tb q ∨ HeapGot q ∨ (∃ s ∈ SlotTasks.tasks c, t ≤ s ∧ J.P s q) → d.get? q = m.dmem.get? q

/-- **A claim's tasks**, `m` the claim's entry with the memory after the call, `step` the confined step: states `At t` at the head of task `t` (at the end of the
loop for `t = c.stop`), the run of one task, and the run from the end to the return, which leaves the slot one claim further. -/
structure Turns (J : SlotTasks) (S : Nat) (tb : BitVec 64) (step : MachineState → (MachineState → Prop) → Prop) (c : Claim) (m : MachineData) where
  At : Nat → MachineState → Prop
  turn : ∀ t st, c.start ≤ t → t < c.stop → At t st → Here J tb c m t st.data.dmem →
    Eventually step (fun st' ↦ At (t + 1) st' ∧ Moved S (fun q ↦ J.K.V c.worker q ∨ J.P t q) m st.data.dmem st'.data.dmem ∧ J.New t st'.data.dmem) st
  leave : ∀ st, At c.stop st → Here J tb c m c.stop st.data.dmem → Eventually step (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
    (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧ st'.data.df = false ∧
    Moved S (J.K.V c.worker) m st.data.dmem st'.data.dmem ∧ ∀ ks, J.K.I c.worker ks m.dmem → J.K.I c.worker (ks ++ [c]) st'.data.dmem) st

end

public section

theorem SlotTasks.mem_tasks {c : Claim} {t : Nat} : t ∈ SlotTasks.tasks c ↔ c.start ≤ t ∧ t < c.stop := by
  unfold SlotTasks.tasks
  rw [List.mem_range'_1]
  omega

theorem Moved.refl (S : Nat) (W : BitVec 64 → Prop) (m : MachineData) (d : DataMem) : Moved S W m d d := ⟨fun _ _ ↦ rfl, fun _ h ↦ h⟩

theorem Moved.trans {S : Nat} {W W' W'' : BitVec 64 → Prop} {m : MachineData} {d d' d'' : DataMem} (h : Moved S W m d d') (h' : Moved S W' m d' d'')
    (h1 : ∀ q, W q → W'' q) (h2 : ∀ q, W' q → W'' q) : Moved S W'' m d d'' :=
  ⟨fun q hq ↦ (h'.1 q fun hn ↦ hq (hn.imp_left (h2 q))).trans (h.1 q fun hn ↦ hq (hn.imp_left (h1 q))), fun q hq ↦ h'.2 q (h.2 q hq)⟩

section
variable [Kraken.Labels] {J : SlotTasks} {S T n f : Nat} {B : BitVec 64 → Prop} {e : DataMem} {data tb : BitVec 64} {c : Claim} {m : MachineData}

/-- **The claims share nothing but their worker's slot.** -/
theorem SlotTasks.Ok.use (ok : J.Ok T n B e) : SlotUse T n B J.K (fun _ ↦ J.R) J.W J.Q e where
  apart c c' hc hc' ha q hW h := by
    rcases hW with hW | ⟨t, ht, hW⟩
    · refine ⟨?_, hW⟩
      rcases h with (h | ⟨s, hs, h⟩) | h
      · exact (ok.slot _ hc.2.2 q hW).2 _ hc'.2.2 h
      · rw [mem_tasks] at hs
        exact absurd hW ((ok.own s (by have := hc'.2.1; omega) q h).2.1 _ hc.2.2)
      · exact absurd hW ((ok.reads q h).2.1 _ hc.2.2)
    · rw [mem_tasks] at ht
      have htn : t < n := by have := hc.2.1; omega
      rcases h with (h | ⟨s, hs, h⟩) | h
      · exact absurd h ((ok.own t htn q hW).2.1 _ hc'.2.2)
      · rw [mem_tasks] at hs
        have := (ok.own t htn q hW).2.2 s (by have := hc'.2.1; omega) h
        unfold RangesApart at ha
        omega
      · exact absurd hW ((ok.reads q h).2.2 t htn)
  mine c w q hc hw h h' := by
    rcases h with h | ⟨t, ht, h⟩
    · exact (ok.slot _ hc.2.2 q h).2 w hw h'
    · rw [mem_tasks] at ht
      exact absurd h' ((ok.own t (by have := hc.2.1; omega) q h).2.1 w hw)
  sub _ _ _ h := .inl h
  slot w q hw h := (ok.slot w hw q h).1
  frame c bs d d' hc h hd := ⟨h.1, fun t ht ↦ by
    have ht' := mem_tasks.1 ht
    have htn : t < n := by have := hc.2.1; omega
    exact ok.new t htn d d' (h.2 t ht) fun q hq ↦ hd q (.inl ⟨.inr (.inr ⟨t, ht, hq⟩), (ok.own t htn q hq).2.1 _ hc.2.2⟩)⟩
  blocks w d d' _ := (ok.noBlock w d').trans (ok.noBlock w d).symm
  stay := Slots.stays fun w d d' _ ↦ (ok.noBlock w d').trans (ok.noBlock w d).symm
  keep w ks d d' h hd := ok.keep w ks d d' h fun q hq ↦ hd q (.inl hq)
  init w hw := ⟨ok.noBlock w e, ok.init w hw⟩

/-- What a claim reads and writes is among the job's bytes. -/
theorem SlotTasks.Ok.bytes (ok : J.Ok T n B e) (hc : ClaimOf T n c) {q : BitVec 64} (h : J.R q ∨ J.W c q) : B q := by
  rcases h with h | h | ⟨t, ht, h⟩
  · exact (ok.reads q h).1
  · exact (ok.slot _ hc.2.2 q h).1
  · exact (ok.own t (by have := (mem_tasks.1 ht).2; have := hc.2.1; omega) q h).1

/-- The GOT slots are off the claim's stack. -/
theorem Entry.gotOff (h : Entry J S T n B e data tb c m) {q : BitVec 64} (hq : HeapGot q) : ¬ scratchRet m S q := fun hs ↦ by
  obtain ⟨l, hl, hne, hr⟩ := hq
  have := (h.off q hs).2 l hl (q - gotAddr l).toNat hr
  rw [BarFix.at_off] at this
  exact this (BarFix.self q)

/-- **A write of the claim's stack, its slot or a task's bytes leaves the rest as it was.** -/
theorem Here.next (ok : J.Ok T n B e) (h : Entry J S T n B e data tb c m) {t : Nat} {d d' : DataMem}
    (hh : Here J tb c m t d) (ht : t < n) (hm : Moved S (fun q ↦ J.K.V c.worker q ∨ J.P t q) m d d') : Here J tb c m (t + 1) d' := by
  refine ⟨fun q hq ↦ hm.2 q (hh.1 q hq), fun q hq ↦ (hm.1 q fun hn ↦ ?_).trans (hh.2 q (hq.imp_right (Or.imp_right (Or.imp_right
    fun ⟨s, h1, h2, h3⟩ ↦ ⟨s, h1, by omega, h3⟩))))⟩
  have hc := h.claim
  have hB : ∀ q, J.K.V c.worker q ∨ J.P t q → B q := fun q hq ↦ hq.elim (fun hq ↦ (ok.slot _ hc.2.2 q hq).1) fun hq ↦ (ok.own t ht q hq).1
  have hstk : ∀ q, scratch m S q → ¬ B q := fun q hs ↦ (h.off q (BarFix.toRet hs)).1
  rcases hq with hq | hq | hq | ⟨s, hs, hts, hq⟩
  · rcases hn with (hn | hn) | hn
    · exact (ok.reads q hq).2.1 _ hc.2.2 hn
    · exact (ok.reads q hq).2.2 t ht hn
    · exact hstk q hn (ok.reads q hq).1
  · exact hn.elim (fun hn ↦ h.num.job q hq (hB q hn)) fun hn ↦ h.num.stack q hq (BarFix.toRet hn)
  · exact hn.elim (fun hn ↦ hn.elim ((ok.got q hq).1 _ hc.2.2) ((ok.got q hq).2 t ht)) fun hn ↦ h.gotOff hq (BarFix.toRet hn)
  · have hsn : s < n := by have := (SlotTasks.mem_tasks.1 hs).2; have := hc.2.1; omega
    rcases hn with (hn | hn) | hn
    · exact (ok.own s hsn q hq).2.1 _ hc.2.2 hn
    · have := (ok.own t ht q hn).2.2 s hsn hq
      omega
    · exact hstk q hn (ok.own s hsn q hq).1

/-- **The loop over a claim's tasks.** -/
theorem Turns.loop {step : MachineState → (MachineState → Prop) → Prop} (ok : J.Ok T n B e) (h : Entry J S T n B e data tb c m) (L : Turns J S tb step c m) {d0 : DataMem} :
    ∀ (k t : Nat) (st : MachineState), t + k = c.stop → c.start ≤ t → L.At t st → Here J tb c m t st.data.dmem → Moved S (J.W c) m d0 st.data.dmem →
      (∀ s, c.start ≤ s → s < t → J.New s st.data.dmem) →
      Eventually step (fun st' ↦ L.At c.stop st' ∧ Here J tb c m c.stop st'.data.dmem ∧ Moved S (J.W c) m d0 st'.data.dmem ∧
        ∀ s, c.start ≤ s → s < c.stop → J.New s st'.data.dmem) st
  | 0, t, st, hk, _, hA, hH, hM, hN => by
    obtain rfl : t = c.stop := by omega
    exact .done _ ⟨hA, hH, hM, hN⟩
  | k + 1, t, st, hk, hst, hA, hH, hM, hN => by
    have hc := h.claim
    have htn : t < n := by have := hc.2.1; omega
    have ht : t ∈ SlotTasks.tasks c := SlotTasks.mem_tasks.2 ⟨hst, by omega⟩
    refine eventually_trans _ _ _ _ (L.turn t st hst (by omega) hA hH) fun st' ⟨hA', hM', hN'⟩ ↦
      Turns.loop ok h L k (t + 1) st' (by omega) (by omega) hA' (hH.next ok h htn hM')
        (hM.trans hM' (fun _ h ↦ h) fun q hq ↦ hq.imp_right fun hq ↦ ⟨t, ht, hq⟩) fun s h1 h2 ↦ ?_
    by_cases he : s = t
    · exact he ▸ hN'
    · have hsn : s < n := by omega
      refine ok.new s hsn _ _ (hN s h1 (by omega)) fun q hq ↦ hM'.1 q fun hn ↦ ?_
      rcases hn with (hn | hn) | hn
      · exact (ok.own s hsn q hq).2.1 _ hc.2.2 hn
      · exact he ((ok.own t htn q hn).2.2 s hsn hq)
      · exact (h.off q (BarFix.toRet hn)).1 (ok.own s hsn q hq).1

end

section
variable [Host] {J : SlotTasks} {S T f : Nat} {B : BitVec 64 → Prop} {e : DataMem}

/-- **The contract of a job of tasks that fold into slots, from four runs of its code**: to the call of `__tls_get_addr`, from its return to the first task, one
task, and from the last one to the return. `C` is what the code knows at the call, `f` the bytes of its frame with the word that the call pushes. -/
theorem SlotTasks.run_of_turns {rt : Runtime} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {Stp : MachineState → Prop}
    (ok : J.Ok T job.tasks B e) (hf : f % 16 = 0) (hS : rt.budget + f ≤ S) (C : Claim → MachineData → MachineState → Prop)
    (call : ∀ c m, Entry J S T job.tasks B e job.data (tbs c.worker) c m →
      Eventually (RunStepIn Host.exe rt.loose (Rd J S (tbs c.worker) c m) (Wr J S c m)) (fun st ↦ AtCall S f m st ∧ C c m st) ⟨m, job.entry⟩)
    (back : ∀ c m d st1 st, Entry J S T job.tasks B e job.data (tbs c.worker) c m → AtCall S f m st1 → C c m st1 →
      Entry J S T job.tasks B e job.data (tbs c.worker) c { m with dmem := d } → Back f (tbs c.worker) st1 d st →
      ∃ L : Turns J S (tbs c.worker) (RunStepIn Host.exe rt.loose (Rd J S (tbs c.worker) c m) (Wr J S c m)) c { m with dmem := d },
        Eventually (RunStepIn Host.exe rt.loose (Rd J S (tbs c.worker) c m) (Wr J S c m))
          (fun st' ↦ L.At c.start st' ∧ Moved S (J.K.V c.worker) m d st'.data.dmem) st) :
    ClaimRunSlots rt S T tbs True job cell B J.K (fun _ ↦ J.R) J.W J.Q (fun _ ↦ 1) Stp e := by
  intro c hc m ks hpre hgot hnum hB _ he hI hheld
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hpre
  have hnum := hnum trivial
  have hown : ∀ q, J.Own c q → ¬ J.K.V c.worker q := fun q ⟨t, ht, hq⟩ ↦
    (ok.own t (by have := (mem_tasks.1 ht).2; have := hc.2.1; omega) q hq).2.1 _ hc.2.2
  have hE : Entry J S T job.tasks B e job.data (tbs c.worker) c m :=
    { claim := hc, rdi := p1, rsi := p2, rdx := p3, stack := p4, align := p5, df := p10, num := hnum, slot := ⟨ks, hI⟩
      off := fun q hq ↦ ⟨p6 q hq, hgot.2 q hq⟩
      mapped := fun q hq ↦ hB q (ok.bytes hc hq)
      reads := fun q hq ↦ he q (hq.elim (fun hq ↦ ⟨.inl hq, (ok.reads q hq).2.1 _ hc.2.2⟩) fun hq ↦ ⟨.inr (.inr hq), hown q hq⟩)
      got := fun l hl _ ↦ hgot.1 l hl }
  have hH : ∀ w d, J.K.H w d = [] := ok.noBlock
  have hRd : ∀ q, Rd J S (tbs c.worker) c m q → AllocRd S (RdNum True (tbs c.worker) J.R) (J.K.Wr J.W m c) m [] q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (.inl hq)
    · exact .inr (.inl (.inl hq))
    · exact .inr (.inr (.inl hq))
    · exact .inl (.inr ⟨trivial, hq⟩)
    · exact .inr (.inr (.inr (.inl hq)))
  have hWr : ∀ q, Wr J S c m q → AllocWr S (J.K.Wr J.W m c) m [] q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inl hq)) fun hq ↦ .inr (.inl hq)
  have lift : ∀ {P : MachineState → Prop} {s : MachineState}, Eventually (RunStepIn Host.exe rt.loose (Rd J S (tbs c.worker) c m) (Wr J S c m)) P s →
      Eventually (RunStepIn Host.exe rt.loose (AllocRd S (RdNum True (tbs c.worker) J.R) (J.K.Wr J.W m c) m []) (AllocWr S (J.K.Wr J.W m c) m [])) P s :=
    fun h ↦ Eventually.of_imp (fun _ _ h ↦ runStepIn_mono hRd hWr h) h
  have hmid : ∀ bs d, SlotMid J.K c.worker (J.K.H c.worker m.dmem) bs d := fun bs d ↦ by
    rw [hH]
    exact ⟨fun _ h ↦ (nomatch h), fun b h ↦ by rw [hH] at h; cases h⟩
  show AllocGo _ _ _ _ _ _ _ _ _ 1 _ _
  rw [AllocGo]
  refine (lift (call c m hE)).monoR fun st1 ⟨hat, hC⟩ ↦ .inr ⟨⟨fun q hq ↦ hat.moved.1 q fun hn ↦ hn.elim id fun hn ↦ hq (.inr (.inl (BarFix.toRet hn))),
    hat.moved.2⟩, ?_⟩
  have hr1 : S ≤ (rspOf m).toNat := p4.1
  have hr2 : (rspOf m).toNat + 8 ≤ 2 ^ 64 := p4.2.1
  have hrs1 : (rspOf st1.data).toNat = (rspOf m).toNat - f := by rw [hat.rsp]; exact KeccakGkr.toNat_sub_of_le (by omega)
  have hsc : ∀ q, scratch m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat := fun q ↦ KeccakGkr.scratch_iff hr1
  have hsr : ∀ q, scratchRet m S q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q ↦ KeccakGkr.scratchRet_iff hr1 hr2
  have hsc1 : ∀ q, scratch st1.data (S - f) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - f := fun q ↦ by
    rw [KeccakGkr.scratch_iff (by omega), hrs1]; omega
  have hsr1 : ∀ q, scratchRet st1.data (S - f) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - f + 8 := fun q ↦ by
    rw [KeccakGkr.scratchRet_iff (by omega) (by omega), hrs1]; omega
  have hsub : ∀ q, scratchRet st1.data (S - f) q → scratchRet m S q := fun q hq ↦ by rw [hsr1] at hq; rw [hsr]; omega
  have hmapS : ∀ q, scratchRet m S q → (m.dmem.get? q).isSome := fun q hq ↦ LocalJob.mapped_at p4.2.2 hq
  have hstk1 : StackOk st1.data (S - f) := by
    refine ⟨by omega, by omega, fun i hi ↦ hat.moved.2 _ (hmapS _ (hsub _ (inRange_ofNat hi (by omega))))⟩
  have hoff1 : ∀ q, B q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ hat.moved.1 q fun hn ↦ hn.elim id fun hn ↦ p6 q (BarFix.toRet hn) hq
  refine .tls (S' := S - f) ⟨by omega, hstk1, hsub, .of (by rw [hrs1]; omega) hat.df⟩ hat.pc (fun q hq ↦ .inl (ok.idx.2.1 q (by rw [hat.rdi] at hq; exact hq)))
    (by rw [hat.rdi]; exact ok.idx.1) fun st' hb hrax ↦ ⟨hmid _ _, ?_⟩
  -- the claim's own bytes after the call
  have hm : ∀ q, Rd J S (tbs c.worker) c m q → ¬ scratch st1.data (S - f) q → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q hq hn ↦ hb.mem q (hRd q hq) hn id
  have hnB : ∀ q, B q → ¬ scratch st1.data (S - f) q := fun q hq hs ↦ p6 q (hsub q (BarFix.toRet hs)) hq
  have hmB : ∀ q, J.R q ∨ J.W c q → st'.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    have hq' := ok.bytes hc hq
    (hm q (hq.elim .inl fun hq ↦ .inr (.inl hq)) (hnB q hq')).trans (hoff1 q hq')
  have hmO : ∀ q, Num (tbs c.worker) q ∨ HeapGot q → ¬ scratchRet m S q → st'.data.dmem.get? q = m.dmem.get? q := fun q hq hn ↦
    (hm q (.inr (.inr (.inr hq))) fun hs ↦ hn (hsub q (BarFix.toRet hs))).trans (hat.moved.1 q fun h ↦ h.elim id fun h ↦ hn (BarFix.toRet h))
  have hframe : ∀ q, (rspOf m).toNat - f ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → st'.data.dmem.get? q = st1.data.dmem.get? q := fun q h1 h2 ↦
    hm q (.inr (.inr (.inl ((hsr q).2 (by omega))))) fun hs ↦ by rw [hsc1] at hs; omega
  have hret : retOf { m with dmem := st'.data.dmem } = retOf m := ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi ↦ by
    have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := KeccakGkr.toNat_add_of_lt (by omega)
    refine (hframe _ (by rw [e]; omega) (by rw [e]; omega)).trans (hat.moved.1 _ fun h ↦ h.elim id fun h ↦ ?_)
    rw [hsc, e] at h
    omega
  have hE2 : Entry J S T job.tasks B e job.data (tbs c.worker) c { m with dmem := st'.data.dmem } :=
    { claim := hc, rdi := p1, rsi := p2, rdx := p3, align := p5, df := p10, off := hE.off
      stack := ⟨p4.1, p4.2.1, fun i hi ↦ by
        have hs : scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := inRange_ofNat hi (by omega)
        exact hb.mapped _ (hRd _ (.inr (.inr (.inl hs)))) (hat.moved.2 _ (hmapS _ hs))⟩
      num := ⟨hnum.word.of_agree fun i hi ↦ (by
          have hq : Num (tbs c.worker) (tbs c.worker + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
          exact hmO _ (.inl hq) (hnum.stack _ hq)), hnum.noWrap, hnum.stack, hnum.job⟩
      mapped := fun q hq ↦ by
        show (st'.data.dmem.get? q).isSome
        rw [hmB q hq]; exact hE.mapped q hq
      reads := fun q hq ↦ (hmB q (hq.imp_right .inr)).trans (hE.reads q hq)
      slot := ⟨ks, ok.keep _ _ _ _ hI fun q hq ↦ hmB q (.inr (.inl hq))⟩
      got := fun l hl hne ↦ ⟨(hE.got l hl hne).1.of_agree fun i hi ↦ (by
          have hq : HeapGot (gotAddr l + BitVec.ofNat 64 i) := ⟨l, hl, hne, inRange_ofNat hi (by decide)⟩
          exact hmO _ (.inr hq) (hE.gotOff hq)), (hE.got l hl hne).2⟩ }
  have hidx : wordOf st1.data.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 = 0 := by
    rw [← ok.idx.2.2.2]
    refine wordOf_congr fun i hi ↦ ?_
    have hq : J.R (addrOf workerIdTlsIndexLabel + 8#64 + BitVec.ofNat 64 i) := ok.idx.2.1 _ (by
      rw [show addrOf workerIdTlsIndexLabel + 8#64 = addrOf workerIdTlsIndexLabel + BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_ofNat (by omega) (by decide))
    exact (hoff1 _ (ok.reads _ hq).1).trans (hE.reads _ (.inl hq))
  have hBk : Back f (tbs c.worker) st1 st'.data.dmem st' :=
    { mem := rfl, pc := hb.pc, rsp := hb.rsp, regs := hb.regs, df := hb.df
      rax := by rw [hrax, hat.rdi, hidx]; exact BitVec.add_zero _
      frame := fun i hi ↦ by
        have e : (rspOf st1.data + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - f + i := by rw [KeccakGkr.toNat_add_of_lt (by omega), hrs1]
        exact hframe _ (by rw [e]; omega) (by rw [e]; omega) }
  obtain ⟨L, hL⟩ := back c m st'.data.dmem st1 st' hE hat hC hE2 hBk
  rw [AllocGo]
  have hV : ∀ q, J.K.V c.worker q → J.W c q := fun _ h ↦ .inl h
  have hM0 : ∀ {d : DataMem}, Moved S (J.K.V c.worker) m st'.data.dmem d → Here J (tbs c.worker) c { m with dmem := st'.data.dmem } c.start d := fun h ↦
    ⟨h.2, fun q hq ↦ h.1 q fun hn ↦ by
      have hb : J.K.V c.worker q → B q := fun h ↦ (ok.slot _ hc.2.2 q h).1
      rcases hq with hq | hq | hq | ⟨s, hs, -, hq⟩
      · exact hn.elim ((ok.reads q hq).2.1 _ hc.2.2) fun hn ↦ p6 q (BarFix.toRet hn) (ok.reads q hq).1
      · exact hn.elim (fun hn ↦ hnum.job q hq (hb hn)) fun hn ↦ hnum.stack q hq (BarFix.toRet hn)
      · exact hn.elim ((ok.got q hq).1 _ hc.2.2) fun hn ↦ hE.gotOff hq (BarFix.toRet hn)
      · exact hn.elim (hown q ⟨s, hs, hq⟩) fun hn ↦ p6 q (BarFix.toRet hn) (ok.bytes hc (.inr (.inr ⟨s, hs, hq⟩)))⟩
  have hc1 := hc.1
  refine lift (eventually_trans _ _ _ _ hL fun st2 ⟨hA, hM⟩ ↦ eventually_trans _ _ _ _ (L.loop ok hE2 (d0 := st'.data.dmem) (c.stop - c.start) c.start st2
    (by omega) (Nat.le_refl _) hA (hM0 hM) (hM.trans (.refl S (J.W c) m _) hV fun _ h ↦ h) fun s h1 h2 ↦ by omega) fun st3 ⟨hA3, hH3, hM3, hN3⟩ ↦
      (L.leave st3 hA3 hH3).monoR fun st4 ⟨e1, e2, e3, e4, e5, e6⟩ ↦ .inr ?_)
  have hM4 := hM3.trans e5 (fun _ h ↦ h) hV
  refine ⟨⟨fun q hq ↦ hM4.1 q fun hn ↦ hq (hWr q (hn.imp_right BarFix.toRet)), hM4.2⟩, e1.trans hret, e2, e3, e4, ⟨⟨rfl, fun t ht ↦ ?_⟩, fun b hb ↦ ?_,
    fun ks' hI' ↦ e6 ks' (ok.keep _ _ _ _ hI' fun q hq ↦ hmB q (.inr (.inl hq)))⟩, fun b hb ↦ ?_⟩
  · have ht' := mem_tasks.1 ht
    have htn : t < job.tasks := by have := hc.2.1; omega
    refine ok.new t htn _ _ (hN3 t ht'.1 ht'.2) fun q hq ↦ e5.1 q fun hn ↦ ?_
    exact hn.elim ((ok.own t htn q hq).2.1 _ hc.2.2) fun hn ↦ p6 q (BarFix.toRet hn) (ok.own t htn q hq).1
  · rw [hH] at hb; cases hb
  · rw [hH] at hb; cases hb

#guard_axioms SlotTasks.run_of_turns
#guard_axioms SlotTasks.Ok.use

end

end

end ProverX64V3Clmul.Whir.Slots
