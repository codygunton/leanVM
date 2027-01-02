module

public import ProverAsm.Bus.X64.Table.Small.Call
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Contract.Bus.Callees
import Elf.X64.Sym.Cfg.RtPost

/-!
# `message_small` and its heap blocks

`Run`: the machine in the function, `bs` its live blocks. `cx`: a stretch between two calls, over the memory at its start. It reads what was there at the entry and was not the runtime's, off the stack and the
result; its own bytes are the result and the blocks. `Run.did` takes `Run` along a stretch, `malloc_run`, `memalign_run` and `free_run` along a call.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (RtOk)
open ProverX64V3Clmul.Whir.Slots

@[expose] public section

/-- A byte that was data memory at the entry, and not the runtime's. -/
def Old (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := (m0.dmem.get? a).isSome ∧ ¬ σ0.own a

/-- **The entry**: the runtime, the stack, and the result's 48 bytes at `Q`. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) : Prop where
  pre : RtPre rt S σ0 m0
  rule : CallRule m0
  room : 1440 ≤ S
  wrap : NoWrap Q 48
  res : ∀ a, InRange Q 48 a → Old σ0 m0 a ∧ ¬ scratchRet m0 S a
  got : GotApart Q 48

/-- **The machine in the function**, the runtime at `σ`, `bs` the function's live blocks. -/
structure Run [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (σ : RtState) (bs : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  rt : RtOk rt σ0 m0 σ d
  live : σ.live = bs ++ σ0.live
  kept : ∀ a, Old σ0 m0 a → (d.dmem.get? a).isSome
  same : ∀ a, Old σ0 m0 a → ¬ scratch m0 S a → ¬ InRange Q 48 a → d.dmem.get? a = m0.dmem.get? a
  new : ∀ a, InRegions bs a → ¬ Old σ0 m0 a
  df : d.df = false

/-- **A stretch of the function** from the memory `d`. -/
def cx (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Cx where
  m0 := { m0 with dmem := d }
  S := S
  fsz := 1440
  R a := Old σ0 m0 a ∧ ¬ scratchRet m0 S a ∧ ¬ InRange Q 48 a
  O a := InRange Q 48 a ∨ InRegions bs a

/-- **What a call of the runtime leaves**: RSP, the callee-saved registers, and the bytes that are not the runtime's, on its stack or in `G`. -/
structure Called (Sr : Nat) (σ : RtState) (G : BitVec 64 → Prop) (st st' : MachineState) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  regs : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r
  bytes : ∀ a, (st.data.dmem.get? a).isSome → ¬ σ.own a → ¬ scratch st.data Sr a → ¬ G a → st'.data.dmem.get? a = st.data.dmem.get? a

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {d : MachineData}

omit [Host] in
theorem not_old {a : BitVec 64} : ¬ Old σ0 m0 a ↔ σ0.own a ∨ Unm m0 a := by
  unfold Old Unm
  cases m0.dmem.get? a <;> simp

theorem Entry.stack (E : Entry rt S σ0 m0 Q) {a : BitVec 64} (h : scratchRet m0 S a) : Old σ0 m0 a := LayoutTables.rtPre_stack_ok E.pre h

theorem Entry.rspB (E : Entry rt S σ0 m0 Q) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 := ⟨E.pre.1.1, E.pre.1.2.1⟩

theorem Entry.start (E : Entry rt S σ0 m0 Q) : Run rt S σ0 m0 Q σ0 [] m0 :=
  ⟨LayoutTables.rtOk_entry E.pre, rfl, fun _ h ↦ h.1, fun _ _ _ _ ↦ rfl, fun _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil, E.rule.2⟩

theorem Run.own (h : Run rt S σ0 m0 Q σ bs d) {a : BitVec 64} (ho : Old σ0 m0 a) : ¬ σ.own a := fun hs ↦ not_old.2 (h.rt.own a hs) ho

theorem Run.block (h : Run rt S σ0 m0 Q σ bs d) {b : BitVec 64 × Nat} (hb : b ∈ bs) : b ∈ σ.live := by
  rw [h.live]
  exact List.mem_append_left _ hb

/-- A byte of a block. -/
theorem Run.inBlock (h : Run rt S σ0 m0 Q σ bs d) {a : BitVec 64} (ha : InRegions bs a) : (d.dmem.get? a).isSome ∧ ¬ σ.own a := by
  obtain ⟨b, hb, hr⟩ := ha
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hr
  exact ⟨(h.rt.rtAt.2.1.2.2 b (h.block hb)).1 i hi, h.rt.rtAt.2.1.1 b (h.block hb) i hi⟩

/-- **The stretch's bytes are sound.** -/
theorem Run.good (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs d) : Good (cx S σ0 m0 Q bs d.dmem) where
  stk := ⟨E.rspB.1, E.rspB.2, fun i hi ↦ h.kept _ (E.stack (LayoutTables.scratchRet_add E.rspB.1 E.rspB.2 hi))⟩
  al := E.rule.1
  room := E.room
  df := E.rule.2
  reads q hq := ⟨h.kept q hq.1, hq.2.1, fun ho ↦ ho.elim hq.2.2 fun ho ↦ h.new q ho hq.1⟩
  owns q hq := by
    rcases hq with hq | hq
    · exact ⟨h.kept q (E.res q hq).1, (E.res q hq).2⟩
    · exact ⟨(h.inBlock hq).1, fun hs ↦ h.new q hq (E.stack hs)⟩

/-- A byte of the stretch's stack or of its own. -/
theorem Run.wr (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs d) {a : BitVec 64} (ha : scratch m0 S a ∨ InRange Q 48 a ∨ InRegions bs a) :
    (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  have ret : scratch m0 S a → scratchRet m0 S a := ProverAsm.Runtime.BarFix.toRet
  have old : Old σ0 m0 a → (d.dmem.get? a).isSome ∧ ¬ σ.own a := fun ho ↦ ⟨h.kept a ho, h.own ho⟩
  rcases ha with ha | ha | ha
  · refine ⟨(old (E.stack (ret ha))).1, (old (E.stack (ret ha))).2, fun l hl i hi e ↦ E.pre.2.2.2.2.2 l hl i hi (e ▸ ret ha)⟩
  · exact ⟨(old (E.res a ha).1).1, (old (E.res a ha).1).2, fun l hl i hi e ↦ E.got l hl i hi (e ▸ ha)⟩
  · refine ⟨(h.inBlock ha).1, (h.inBlock ha).2, fun l hl i hi e ↦ ?_⟩
    obtain ⟨b, hb, hr⟩ := ha
    exact h.rt.rtAt.2.2.2.1 b (h.block hb) l hl i hi (e ▸ hr)

/-- **`Run` along writes** to the stack, the result and the blocks. -/
theorem Run.writes (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs d) {d' : MachineData} (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hs : SameOutside d.dmem d'.dmem fun a ↦ scratch m0 S a ∨ InRange Q 48 a ∨ InRegions bs a) : Run rt S σ0 m0 Q σ bs d' where
  rt := h.rt.frame hs hk (HoleKept.of_sameOutside hs fun _ ha ↦ (h.wr E ha).1) (fun _ ha ↦ (h.wr E ha).2.1) fun l hl i hi ha ↦ (h.wr E ha).2.2 l hl i hi rfl
  live := h.live
  kept a ha := hk a (h.kept a ha)
  same a ha h1 h2 := (hs a fun hn ↦ hn.elim h1 fun hn ↦ hn.elim h2 fun hn ↦ h.new a hn ha).trans (h.same a ha h1 h2)
  new := h.new
  df := hdf.trans h.df

theorem Run.did (E : Entry rt S σ0 m0 Q) {st st' : MachineState} (h : Run rt S σ0 m0 Q σ bs st.data) {d0 : DataMem} {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop}
    (D : Did (cx S σ0 m0 Q bs d0) pc ch L W st st') (hL : ∀ q ∈ L, q.2 ≤ 1440) (hW : ∀ a, W a → InRange Q 48 a ∨ InRegions bs a) : Run rt S σ0 m0 Q σ bs st'.data := by
  refine h.writes E D.kept D.df (D.same.mono fun a ha ↦ ?_)
  rcases ha with ha | ⟨q, hq, h1, h2⟩
  · exact .inr (hW a ha)
  · have h3 := hL q hq; have h4 := E.rspB; have h5 := E.room
    refine .inl ((ProverX64V3Clmul.KeccakGkr.scratch_iff h4.1).2 ?_)
    have h1 : (rspOf m0).toNat - 1440 + q.1 ≤ a.toNat := h1
    have h2 : a.toNat < (rspOf m0).toNat - 1440 + q.2 := h2
    omega

/-- **`Run` along a call of the runtime.** -/
theorem Run.post (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (h : Run rt S σ0 m0 Q σ bs d) {d' : MachineData} (hsp : rspOf d = rspOf m0 - BitVec.ofNat 64 1440) {σ' : RtState} {G Rel : BitVec 64 → Prop}
    (hp : RtPostRel rt Sr σ σ' G Rel d d') (hh : HoleKept d d') (hdf : d'.df = false) (hG : ∀ a, G a → σ'.own a → ¬ Old σ0 m0 a) (hG' : ∀ a, G a → Old σ0 m0 a → scratch m0 S a ∨ InRange Q 48 a)
    (hR : ∀ a, Rel a → ¬ Old σ0 m0 a) {bs' : List (BitVec 64 × Nat)} (hl : σ'.live = bs' ++ σ0.live) (hn : ∀ a, InRegions bs' a → ¬ Old σ0 m0 a) : Run rt S σ0 m0 Q σ' bs' d' where
  rt := by
    refine ⟨⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.2.1⟩, fun a ha ↦ not_old.1 fun ho ↦ ?_, h.rt.hole.trans hh, hp.2.2.2.2.2.2.1.trans h.rt.threads.1, hp.2.2.2.2.2.2.2.trans h.rt.threads.2⟩
    rcases hp.2.2.2.2.1 a ha with h1 | h1 | h1
    · exact h.own ho h1
    · have := h.kept a ho
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this
    · exact hG a h1 ha ho
  live := hl
  kept a ha := hp.1.2 a (fun hn ↦ hn.elim (h.own ha) fun hn ↦ hR a hn ha) (h.kept a ha)
  same a ha h1 h2 := by
    refine (hp.2.2.2.1 a fun hn ↦ ?_).trans (h.same a ha h1 h2)
    rcases hn with hn | hn | hn | hn
    · exact h.own ha hn
    · have h3 := (ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hsp, LayoutTables.rsp_sub (by have := E.rspB; omega)]; have := E.rspB; omega)).1 hn
      rw [hsp, LayoutTables.rsp_sub (by have := E.rspB; omega)] at h3
      exact h1 ((ProverX64V3Clmul.KeccakGkr.scratch_iff E.rspB.1).2 (by omega))
    · exact (hG' a hn ha).elim h1 h2
    · have := h.kept a ha
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this
  new := hn
  df := hdf

/-- **A callee's precondition.** -/
theorem Run.rtPre (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (h : Run rt S σ0 m0 Q σ bs d) (hsp : rspOf d = rspOf m0 - BitVec.ofNat 64 1440) : RtPre rt Sr σ d := by
  have hc : ∀ {a}, scratchRet d Sr a → scratchRet m0 S a := fun ha ↦ (LayoutTables.rtPre_callee_stack E.pre hS hsp ha).1
  exact ⟨LayoutTables.callee_stackOk_of E.rspB.1 E.rspB.2 hS hsp fun a ha ↦ h.kept a (E.stack ha), h.rt.rtAt.1, h.rt.rtAt.2.1, fun a ha ↦ h.own (E.stack (hc ha)), h.rt.rtAt.2.2,
    fun l hl i hi hs ↦ E.pre.2.2.2.2.2 l hl i hi (hc hs)⟩

theorem Entry.callRule (E : Entry rt S σ0 m0 Q) (h : Run rt S σ0 m0 Q σ bs d) (hsp : rspOf d = rspOf m0 - BitVec.ofNat 64 1440) : CallRule d := by
  refine ⟨?_, h.df⟩
  have h1 := E.rule.1; have h2 := E.rspB; have h3 := E.room
  rw [hsp, LayoutTables.rsp_sub (by omega)]
  omega

/-- A handed-out block is new. -/
theorem Run.handed (h : Run rt S σ0 m0 Q σ bs d) {d' : MachineData} {σ' : RtState} {q : BitVec 64} {n : Nat} (hH : Handed Sr σ σ' (fun _ ↦ False) d d' q n) :
    ∀ a, InRegions ((q, n) :: bs) a → ¬ Old σ0 m0 a := fun a ⟨b, hb, hr⟩ ho ↦ by
  rcases List.mem_cons.1 hb with rfl | hb
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hr
    rcases (hH.2.2 i hi).1 with h1 | h1 | h1
    · exact h.own ho h1
    · have := h.kept _ ho
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this
    · exact h1
  · exact h.new a ⟨b, hb, hr⟩ ho

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {bs : List (BitVec 64 × Nat)} {st : MachineState} {R : MachineState → Prop}

omit [Host] in
theorem called_of [Kraken.Labels] {σ' : RtState} {G Rel : BitVec 64 → Prop} {st' : MachineState} (hpc : st'.pc = retOf st.data) (hsp : rspOf st'.data = rspOf st.data + 8#64)
    (hp : RtPostRel rt Sr σ σ' G Rel st.data st'.data) : Called Sr σ G st st' :=
  ⟨hpc, hsp, hp.1.1, fun a h1 h2 h3 h4 ↦ hp.2.2.2.1 a fun hn ↦ by
    rcases hn with hn | hn | hn | hn
    · exact h2 hn
    · exact h3 hn
    · exact h4 hn
    · rw [Option.isNone_iff_eq_none.mp hn] at h1
      cases h1⟩

/-- **`malloc`.** -/
theorem malloc_run (hC : MallocSpec rt Sr) (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (h : Run rt S σ0 m0 Q σ bs st.data) (hpc : st.pc = Kraken.label! "malloc")
    (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 1440) {n : Nat} (hn : (reg st.data .rdi).toNat = n) (h0 : 0 < n)
    (bad : ∀ σ' st', Called Sr σ (fun _ ↦ False) st st' → Run rt S σ0 m0 Q σ' bs st'.data → reg st'.data .rax = 0 → Host.refuses → Eventually (step1 Host.exe) R st')
    (ok : ∀ σ' st', Called Sr σ (fun _ ↦ False) st st' → Run rt S σ0 m0 Q σ' ((reg st'.data .rax, n) :: bs) st'.data → reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % 8 = 0 ∨ n < 8 →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine ((hC σ).apply hpc ⟨h.rtPre E hS hsp, by omega, E.callRule h hsp⟩).bind fun st' ⟨h1, h2, ⟨σ', hp, hc, hh⟩, hdf⟩ ↦ ?_
  have c := called_of h1 h2 hp
  have no : ∀ {P : BitVec 64 → Prop} (a : BitVec 64), (fun _ ↦ False) a → P a := fun _ h ↦ h.elim
  rw [hn] at hc
  rcases hc with ⟨h3, h4⟩ | ⟨h3, h4, h5, h6⟩
  · exact bad σ' st' c (h.post E hS hsp hp hh hdf (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (h4.1.trans h.live) h.new) h3 h4.2
  · refine ok σ' st' c (h.post E hS hsp hp hh hdf (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (h6.trans (by rw [h.live]; rfl)) (h.handed h4)) h3 ?_
    by_cases h8 : 2 ^ 3 ≤ n
    · exact .inl (h5 3 (by decide) h8)
    · exact .inr (by omega)

/-- **`posix_memalign`**, 64 bytes aligned, its out word in the frame. -/
theorem memalign_run (hC : PosixMemalignSpec rt Sr) (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (h : Run rt S σ0 m0 Q σ bs st.data) (hpc : st.pc = Kraken.label! "posix_memalign")
    (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 1440) {o : Nat} (ho : o + 8 ≤ 1440) (h8 : 8 ≤ o) (hdi : reg st.data .rdi = rspOf m0 - BitVec.ofNat 64 1440 + BitVec.ofNat 64 o)
    (hsi : reg st.data .rsi = 64#64) {n : Nat} (hn : (reg st.data .rdx).toNat = n) (h0 : 0 < n)
    (bad : ∀ σ' st', Called Sr σ (fun _ ↦ False) st st' → Run rt S σ0 m0 Q σ' bs st'.data → (reg st'.data .rax).setWidth 32 ≠ 0 → Host.refuses → Eventually (step1 Host.exe) R st')
    (ok : ∀ σ' st' q, Called Sr σ (InRange (reg st.data .rdi) 8) st st' → Run rt S σ0 m0 Q σ' ((q, n) :: bs) st'.data → (reg st'.data .rax).setWidth 32 = 0 → q ≠ 0 → q.toNat % 64 = 0 →
      WordAt st'.data.dmem (reg st.data .rdi) 8 q.toNat → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hB := E.rspB
  have hr := E.room
  have e0 : (rspOf m0 - BitVec.ofNat 64 1440).toNat = (rspOf m0).toNat - 1440 := LayoutTables.rsp_sub (by omega)
  have eo : (reg st.data .rdi).toNat = (rspOf m0).toNat - 1440 + o := by
    rw [hdi, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e0]
  have hnw : NoWrap (reg st.data .rdi) 8 := by unfold NoWrap; omega
  have sc : ∀ a, InRange (reg st.data .rdi) 8 a → scratch m0 S a ∧ (rspOf m0).toNat - 1440 + 8 ≤ a.toNat := fun a ha ↦ by
    have := (NativeRustcX64.Sym.inRange_iff hnw).1 ha
    exact ⟨(ProverX64V3Clmul.KeccakGkr.scratch_iff hB.1).2 (by omega), by omega⟩
  have old : ∀ a, InRange (reg st.data .rdi) 8 a → Old σ0 m0 a := fun a ha ↦ E.stack (ProverAsm.Runtime.BarFix.toRet (sc a ha).1)
  have inr : ∀ i < 8, InRange (reg st.data .rdi) 8 (reg st.data .rdi + BitVec.ofNat 64 i) := fun i hi ↦ ProverAsm.Runtime.inRange_add hi
  refine ((hC σ).apply hpc ⟨⟨h.rtPre E hS hsp, ⟨6, by decide, by rw [hsi]; rfl⟩, fun i hi ↦ h.kept _ (old _ (inr i hi)), hnw, fun i hi ↦ ⟨h.own (old _ (inr i hi)), fun hs ↦ ?_⟩,
    fun l hl i hi hx ↦ (h.wr E (.inl (sc _ hx).1)).2.2 l hl i hi rfl, by omega⟩, E.callRule h hsp⟩).bind fun st' ⟨h1, h2, ⟨σ', hc, hh⟩, hdf⟩ ↦ ?_
  · have := (LayoutTables.rtPre_callee_stack E.pre hS hsp hs).2
    have := (sc _ (inr i hi)).2
    omega
  rw [hn, hsi] at hc
  rcases hc with ⟨h3, q, hp, hg, hw, hH, ha, hl⟩ | ⟨h3, hp, hl⟩
  · refine ok σ' st' q (called_of h1 h2 hp) (h.post E hS hsp hp hh hdf (fun a ha hs ho ↦ ?_) (fun a ha _ ↦ .inl (sc a ha).1) (fun _ h ↦ h.elim) (hl.trans (by rw [h.live]; rfl)) (h.handed hH)) h3
      (hp.2.2.1.2.2 (q, n) (by rw [hl]; exact List.mem_cons_self)).2.2.1 ha hw
    rcases hg a hs with h4 | h4
    · exact h.own ho h4
    · have := h.kept a ho
      rw [Option.isNone_iff_eq_none.mp h4] at this
      cases this
  · exact bad σ' st' (called_of h1 h2 hp) (h.post E hS hsp hp hh hdf (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (hl.1.trans h.live) h.new) h3 hl.2

/-- **`free`** of the block `(q, n)`. -/
theorem free_run (hC : FreeSpec rt Sr) (E : Entry rt S σ0 m0 Q) (hS : Sr + 1440 ≤ S) (h : Run rt S σ0 m0 Q σ bs st.data) (hpc : st.pc = Kraken.label! "free")
    (hsp : rspOf st.data = rspOf m0 - BitVec.ofNat 64 1440) {q : BitVec 64} {n : Nat} (hq : (q, n) ∈ bs) (hdi : reg st.data .rdi = q)
    (cont : ∀ σ' st', Called Sr σ (InRange q n) st st' → Run rt S σ0 m0 Q σ' (bs.erase (q, n)) st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hb := h.rt.rtAt.2.1.2.2 _ (h.block hq)
  have hnew : ∀ a, InRange q n a → ¬ Old σ0 m0 a := fun a ha ↦ h.new a ⟨_, hq, ha⟩
  refine ((hC σ n).apply hpc ⟨⟨h.rtPre E hS hsp, .inr ⟨by rw [hdi]; exact h.block hq, by rw [hdi]; exact hb.1, by rw [hdi]; exact hb.2.1, fun i hi hs ↦ ?_⟩⟩, E.callRule h hsp⟩).bind
    fun st' ⟨h1, h2, ⟨σ', hc, hh⟩, hdf⟩ ↦ ?_
  · rw [hdi] at hs
    exact hnew _ (ProverAsm.Runtime.inRange_add hi) (E.stack (LayoutTables.rtPre_callee_stack E.pre hS hsp hs).1)
  rw [hdi] at hc
  rcases hc with ⟨h3, -⟩ | ⟨-, hp, hl⟩
  · exact absurd h3 hb.2.2.1
  · refine cont σ' st' (called_of h1 h2 hp) (h.post E hS hsp hp hh hdf (fun a ha _ ↦ hnew a ha) (fun a ha ho ↦ absurd ho (hnew a ha)) hnew ?_ fun a ⟨b, hb, hr⟩ ↦ h.new a ⟨b, List.mem_of_mem_erase hb, hr⟩)
    rw [hl, h.live, List.erase_append_left _ hq]

end

end ProverAsm.Bus.X64.Table.Small
