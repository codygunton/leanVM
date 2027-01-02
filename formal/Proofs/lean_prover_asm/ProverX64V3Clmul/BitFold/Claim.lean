module

public import ProverX64V3Clmul.BitFold.Spec
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.RunKept
public import ProverAsm.Runtime.X64.ClaimConf
public import ProverAsm.Commit.X64.Keep.Plan
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `BitFold::new` in the walk of a claim that allocates

`new_go`: a claim that calls `BitFold::new` runs its two calls of `malloc` as the ends of two segments, and goes on at its return with the two new
blocks, or stops. The claim knows no state of the runtime: `cst` takes for the runtime's memory each byte that is not the claim's own, so
`BitFold::new`'s runs (`entry_call`, `tabs_run`, `tabDone_call`, `nibs_run`) hold with `Call.real` false.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Field.BitFoldNew (code)
open ProverX64V3Clmul.KeccakGkr.Prove (FoldAt)
open LeanVM.Parameters (E)

@[expose] public section

/-- The state that stands for the runtime's: it owns what the claim, holding the blocks `bs`, does not, but for the function's blocks `bl`. -/
def cst [Host] (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs bl : List (BitVec 64 × Nat)) : RtState where
  own q := ¬ AllocRd S R W m bs q ∧ ¬ InWords bl q
  live := bl
  tls _ := 0
  thr _ := 0
  arg _ := 0

/-- **A claim at the call of `BitFold::new`** on the weights `ws`, in the state `m`, with `S'` bytes of stack for `malloc` and its kind. -/
structure CallIn [Host] (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (ws : List E)
    (m : MachineData) : Prop where
  budget : rt.budget ≤ S'
  stack : StackOk m (newStack S')
  sub : ∀ q, scratchRet m (newStack S') q → scratchRet m0 S q
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  rdx : (reg m .rdx).toNat = ws.length
  w : BytesAt m.dmem (reg m .rsi) (ws.flatMap E.toBytes)
  wOff : NoWrap (reg m .rsi) (24 * ws.length) ∧ Apart (reg m .rsi) (24 * ws.length) (rspOf m - BitVec.ofNat 64 (newStack S')) (newStack S' + 8)
  wRd : ∀ i < 24 * ws.length, AllocRd S R W m0 bs (reg m .rsi + BitVec.ofNat 64 i)
  out : Mapped m.dmem (reg m .rdi) outBytes
  outOff : NoWrap (reg m .rdi) outBytes ∧ Apart (reg m .rdi) outBytes (rspOf m - BitVec.ofNat 64 (newStack S')) (newStack S' + 8)
  outWr : ∀ i < outBytes, AllocWr S W m0 bs (reg m .rdi + BitVec.ofNat 64 i)
  outGot : GotApart (reg m .rdi) outBytes
  outW : Apart (reg m .rdi) outBytes (reg m .rsi) (24 * ws.length)
  got : ∀ l ∈ gotSyms, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat
  gotNw : ∀ l ∈ runtimeSyms, NoWrap (gotAddr l) 8
  gotOff : GotOffStack m (newStack S')

/-- **What the claim knows at the return** `st` of such a call: the `BitFold` with its new blocks `T` and `N`, and its own bytes as they were but on
the function's stack and in the result. -/
structure CallOut [Host] (S S' : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (ws : List E)
    (m : MachineData) (st : MachineState) (T N : BitVec 64) : Prop where
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  regs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = false
  rows : ws.length = 8 * (ws.length / 8) ∧ ws.length / 8 ∈ chunkCounts
  fold : FoldAt st.data.dmem (reg m .rdi) ws.toArray T N
  blockT : NewBlock S R W m0 bs st.data.dmem T (tableBytes * (ws.length / 8))
  blockN : NewBlock S R W m0 ((T, tableBytes * (ws.length / 8)) :: bs) st.data.dmem N (entryBytes * (24 * (ws.length / 8)))
  same : ∀ q, AllocRd S R W m0 bs q → ¬ scratch m (newStack S') q → ¬ InRange (reg m .rdi) outBytes q → (m.dmem.get? q).isSome → st.data.dmem.get? q = m.dmem.get? q
  fixed : ∀ q, AllocRd S R W m0 bs q → ¬ AllocWr S W m0 bs q → st.data.dmem.get? q = m.dmem.get? q
  kept : ∀ q, AllocRd S R W m0 bs q → (m.dmem.get? q).isSome → (st.data.dmem.get? q).isSome

end

public section

section
variable [Host] {S : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {bs bs' : List (BitVec 64 × Nat)} {q : BitVec 64}

theorem _root_.ProverAsm.Runtime.AllocRd.more (hs : ∀ b ∈ bs, b ∈ bs') (h : AllocRd S R W m0 bs q) : AllocRd S R W m0 bs' q := by
  rcases h with h | h | h | h | ⟨b, hb, hq⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr ⟨b, hs b hb, hq⟩)))

omit [Host] in
theorem _root_.ProverAsm.Runtime.AllocWr.more (hs : ∀ b ∈ bs, b ∈ bs') (h : AllocWr S W m0 bs q) : AllocWr S W m0 bs' q := by
  rcases h with h | h | ⟨b, hb, hq⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hs b hb, hq⟩)

theorem _root_.ProverAsm.Runtime.AllocWr.rd (h : AllocWr S W m0 bs q) : AllocRd S R W m0 bs q := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inr h)))

end

section
variable [Host] {rt : Runtime} {S S' : Nat} {R W : BitVec 64 → Prop} {m0 m : MachineData} {bs : List (BitVec 64 × Nat)} {ws : List E}
  {t : RtState → List (BitVec 64 × Nat) → Prop}

/-- The call, for the runs of `BitFold::new`; `t` is what the claim knows between them. -/
@[expose] def cl (t : RtState → List (BitVec 64 × Nat) → Prop) (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (ws : List E) (m : MachineData) : Call :=
  ⟨False, t, rt, S', cst S R W m0 bs [], ws, m⟩

theorem CallIn.own (_ : CallIn rt S S' R W m0 bs ws m) {q : BitVec 64} (hq : AllocRd S R W m0 bs q) : ¬ (cl t rt S S' R W m0 bs ws m).σ.own q := fun h ↦ h.1 hq

theorem CallIn.entry (h : CallIn rt S S' R W m0 bs ws m) : Entry (cl t rt S S' R W m0 bs ws m) where
  stack := h.stack
  at' := False.elim
  scr q hq := h.own (.inr (.inr (.inl (h.sub q hq))))
  gots l hl := ⟨h.got l hl, fun i hi ↦ h.own (.inr (.inr (.inr (.inl ⟨l, gotSyms_sub hl, by revert l; decide, inRange_ofNat hi (by decide)⟩))))⟩
  gotNw := h.gotNw
  gotOff := h.gotOff
  df := h.df
  align := h.align
  rdx := h.rdx
  wbytes := h.w
  woff := ⟨h.wOff.1, h.wOff.2, fun i hi ↦ h.own (h.wRd i hi)⟩
  outMap := h.out
  outOff := ⟨h.outOff.1, h.outOff.2, fun i hi ↦ h.own (h.outWr i hi).rd⟩
  outGot := h.outGot
  outW := h.outW

/-- **The function's bytes are the claim's own**, with the blocks `bl` that it was handed. -/
theorem CallIn.inK (h : CallIn rt S S' R W m0 bs ws m) (bl : List (BitVec 64 × Nat)) :
    InK (X64.Conf.claim rt (AllocRd S R W m0 (bl ++ bs)) (AllocWr S W m0 (bl ++ bs))) (InWords bl) (cl t rt S S' R W m0 bs ws m) := by
  have hs : ∀ b ∈ bs, b ∈ bl ++ bs := fun b hb ↦ List.mem_append_right _ hb
  have at' : ∀ {a : BitVec 64} {n : Nat} {q : BitVec 64}, InRange a n q → ∃ i < n, q = a + BitVec.ofNat 64 i := fun {a n q} hq ↦
    ⟨(q - a).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  refine ⟨fun q hq ↦ ⟨.inr (.inr (.inl (h.sub q hq))), .inr (.inl (h.sub q hq))⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun l hl i hi ↦ ?_, fun q ⟨b, hb, hq⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := at' hq
    exact ⟨((h.outWr i hi).more hs).rd, (h.outWr i hi).more hs⟩
  · obtain ⟨i, hi, rfl⟩ := at' hq
    exact (h.wRd i hi).more hs
  · exact .inr (.inr (.inr (.inl ⟨l, gotSyms_sub hl, by revert l; decide, inRange_ofNat hi (by decide)⟩)))
  · have hb : b ∈ bl ++ bs := List.mem_append_left _ hb
    exact ⟨.inr (.inr (.inr (.inr ⟨b, hb, hq⟩))), .inr (.inr ⟨b, hb, hq⟩)⟩

/-- **The claim at a call of `malloc`** of `BitFold::new`. -/
theorem CallIn.heap (h : CallIn rt S S' R W m0 bs ws m) {bl : List (BitVec 64 × Nat)} {n : Nat} {st : MachineState}
    (hM : MalAt (cl t rt S S' R W m0 bs ws m) (cst S R W m0 bs bl) bl n st) : HeapCall rt S S' m0 st :=
  ⟨h.budget, h.entry.stack_call hM.rsp hM.kept, fun q hq ↦ h.sub q (h.entry.scratch_sub hM.rsp hq), h.entry.rule hM.rsp hM.df⟩

/-- **`malloc`'s return**, as the runs of `BitFold::new` read it. -/
theorem CallIn.ret (h : CallIn rt S S' R W m0 bs ws m) {bl bs' : List (BitVec 64 × Nat)} {n : Nat} {st st' : MachineState}
    (hM : MalAt (cl t rt S S' R W m0 bs ws m) (cst S R W m0 bs bl) bl n st) (hc : CallBack S S' R W m0 (bl ++ bs) (fun _ ↦ False) st st')
    (hr : reg st'.data .rax = 0 ∧ bs' = bl ++ bs ∧ Host.refuses ∨ NewBlock S R W m0 (bl ++ bs) st'.data.dmem (reg st'.data .rax) (reg st.data .rdi).toNat ∧
      MallocAligned (reg st.data .rdi).toNat (reg st'.data .rax) ∧ bs' = (reg st'.data .rax, (reg st.data .rdi).toNat) :: (bl ++ bs)) (hpos : ∀ b ∈ bl, 0 < b.2)
    (ht0 : reg st'.data .rax = 0 → t (cst S R W m0 bs bl) bl)
    (ht1 : reg st'.data .rax ≠ 0 → t (cst S R W m0 bs ((reg st'.data .rax, n) :: bl)) ((reg st'.data .rax, n) :: bl)) :
    ∃ bl', bs' = bl' ++ bs ∧ (reg st'.data .rax = 0 ∧ bl' = bl ∧ Host.refuses ∨ NewBlock S R W m0 (bl ++ bs) st'.data.dmem (reg st'.data .rax) n ∧ bl' = (reg st'.data .rax, n) :: bl) ∧
      MalRet (cl t rt S S' R W m0 bs ws m) (cst S R W m0 bs bl) bl n st st' := by
  have hrd : ∀ q, AllocRd S R W m0 (bl ++ bs) q ↔ ¬ (cst S R W m0 bs bl).own q := fun q ↦ by
    constructor
    · rintro hq ⟨h1, h2⟩
      rcases hq with hq | hq | hq | hq | ⟨b, hb, hq⟩
      · exact h1 (.inl hq)
      · exact h1 (.inr (.inl hq))
      · exact h1 (.inr (.inr (.inl hq)))
      · exact h1 (.inr (.inr (.inr (.inl hq))))
      · rcases List.mem_append.1 hb with hb | hb
        · exact h2 ⟨b, hb, hq⟩
        · exact h1 (.inr (.inr (.inr (.inr ⟨b, hb, hq⟩))))
    · intro hq
      by_cases h1 : AllocRd S R W m0 bs q
      · exact h1.more fun b hb ↦ List.mem_append_right _ hb
      · by_cases h2 : InWords bl q
        · obtain ⟨b, hb, h2⟩ := h2
          exact .inr (.inr (.inr (.inr ⟨b, List.mem_append_left _ hb, h2⟩)))
        · exact absurd ⟨h1, h2⟩ hq
  have eff : RtEff (cl t rt S S' R W m0 bs ws m) (cst S R W m0 bs bl) st.data st'.data :=
    ⟨fun q hq ↦ hc.mem q ((hrd q).2 fun h ↦ hq (.inl h)) (fun h ↦ hq (.inr (.inl h))) id, fun q hq hs ↦ hc.mapped q ((hrd q).2 hq) hs, hc.regs⟩
  have hold : ∀ b ∈ bl, Mapped st'.data.dmem b.1 b.2 := fun b hb i hi ↦ hc.mapped _
    (.inr (.inr (.inr (.inr ⟨b, List.mem_append_left _ hb, inRange_of_lt _ hi⟩)))) ((hM.rt.handed b hb).1 i hi)
  rw [hM.rdi] at hr
  rcases hr with ⟨h0, hbs, hrf⟩ | ⟨hB, -, hbs⟩
  · refine ⟨bl, hbs, .inl ⟨h0, rfl, hrf⟩, hc.pc, hc.rsp, hc.df, eff, cst S R W m0 bs bl, .inl ⟨h0, ?_, hrf⟩⟩
    exact ⟨False.elim, hM.rt.own, ⟨rfl, rfl⟩, hM.rt.live, fun b hb ↦ ⟨hold b hb, (hM.rt.handed b hb).2⟩, hM.rt.apart, ht0 h0⟩
  · refine ⟨(reg st'.data .rax, n) :: bl, hbs, .inr ⟨hB, rfl⟩, hc.pc, hc.rsp, hc.df, eff, cst S R W m0 bs ((reg st'.data .rax, n) :: bl), .inr ⟨hB.ne, ?_⟩⟩
    have off' : ∀ i < n, ¬ AllocRd S R W m0 (bl ++ bs) (reg st'.data .rax + BitVec.ofNat 64 i) := fun i hi ↦ hB.off _ (inRange_of_lt _ hi)
    refine ⟨False.elim, fun q hq ↦ .inl ⟨hq.1, fun ⟨_, h, _⟩ ↦ (nomatch h)⟩, ⟨rfl, rfl⟩, (List.append_nil _).symm, fun b hb ↦ ?_, List.pairwise_cons.2 ⟨fun b hb ↦ ?_, hM.rt.apart⟩, ht1 hB.ne⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · refine ⟨hB.mapped, hB.noWrap, fun i hi ↦ ⟨.inl ⟨fun h' ↦ off' i hi (h'.more fun b hb ↦ List.mem_append_right _ hb), fun ⟨_, h, _⟩ ↦ (nomatch h)⟩, fun h' ↦ ?_, fun hs ↦ ?_⟩⟩
        · exact h'.2 ⟨_, List.mem_cons_self, inRange_of_lt _ hi⟩
        · exact off' i hi (.inr (.inr (.inl (h.sub _ hs))))
      · obtain ⟨-, h2, h3⟩ := hM.rt.handed b hb
        exact ⟨hold b hb, h2, fun i hi ↦ ⟨(h3 i hi).1, fun h' ↦ h'.2 ⟨b, List.mem_cons_of_mem _ hb, inRange_of_lt _ hi⟩, (h3 i hi).2.2⟩⟩
    · refine Classical.byContradiction fun hn ↦ ?_
      obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hB.pos (hpos b hb) hn
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, e⟩ := addr_of_range h3 h4
      exact off' i hi (.inr (.inr (.inr (.inr ⟨b, List.mem_append_left _ hb, by rw [e]; exact inRange_of_lt _ hj⟩))))

/-- A run of the function's code is a run of the claim's segment, with its footprint. -/
theorem seg_of {bl : List (BitVec 64 × Nat)} {P : MachineState → Prop} {st : MachineState}
    (h : Eventually (X64.Conf.claim rt (AllocRd S R W m0 (bl ++ bs)) (AllocWr S W m0 (bl ++ bs))).tr P st) :
    Eventually (RunStepIn Host.exe rt.loose (AllocRd S R W m0 (bl ++ bs)) (AllocWr S W m0 (bl ++ bs)))
      (fun st1 ↦ P st1 ∧ Ran S W m0 (bl ++ bs) st.data.dmem st1.data.dmem) st := run_kept h

omit [Host] in
theorem start_in {a : BitVec 64} {n : Nat} (hn : 0 < n) : InRange a n a := by simpa using inRange_of_lt a (j := 0) hn

omit [Host] in
/-- Two ranges of one length, one within the other, start at one byte. -/
theorem start_eq {a b : BitVec 64} {n : Nat} (hn : 0 < n) (ha : NoWrap a n) (hb : NoWrap b n) (h : ∀ q, InRange a n q → InRange b n q) : a = b := by
  obtain ⟨h1, h2⟩ := (inRange_iff hb).1 (h a (start_in hn))
  obtain ⟨h3, h4⟩ := (inRange_iff hb).1 (h _ (inRange_of_lt a (j := n - 1) (by omega)))
  unfold NoWrap at ha
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n - 1) (by omega), Nat.mod_eq_of_lt (by omega)] at h4
  exact BitVec.eq_of_toNat_eq (by omega)

variable {kb : Nat} {tb : BitVec 64} {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop}
  {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- After the first `malloc`, the claim knows the tables' block `T`. -/
@[expose] def tie1 (S : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (n : Nat) (T : BitVec 64) (σ : RtState)
    (l : List (BitVec 64 × Nat)) : Prop := σ = cst S R W m0 bs l ∧ (l ≠ [] → T ≠ 0 ∧ l.getLast? = some (T, n))

/-- After the second one, both blocks. -/
@[expose] def tie2 (n n' : Nat) (T N : BitVec 64) (_ : RtState) (l : List (BitVec 64 × Nat)) : Prop :=
  l.length = 2 → T ≠ 0 ∧ N ≠ 0 ∧ l = [(N, n'), (T, n)]

theorem rtNow_tie {t' : RtState → List (BitVec 64 × Nat) → Prop} {σ : RtState} {l : List (BitVec 64 × Nat)} {d : MachineData}
    (h : RtNow (cl t rt S S' R W m0 bs ws m) σ l d) (h' : t σ l → t' σ l) : RtNow (cl t' rt S S' R W m0 bs ws m) σ l d :=
  ⟨h.at', h.own, h.threads, h.live, h.handed, h.apart, h' h.tie⟩

/-- **`BitFold::new` in the walk of a claim that allocates**: it is two ends of segments, and the claim goes on at its return with the two new
blocks, or it stops where one of the two `malloc`s failed. The row is of one of the lengths that the function takes. -/
theorem new_go (hp : NativeRustcX64.Placed code kb) (h : CallIn rt S S' R W m0 bs ws m) (hrows : ws.length = 8 * (ws.length / 8) ∧ ws.length / 8 ∈ chunkCounts)
    (hstop : ∀ st, ClaimNull (nullCalls kb) st → stop st) (hMid : ∀ bs d, Mid bs d) {k : Nat}
    (cont : ∀ st T N, CallOut S S' R W m0 bs ws m st T N → AllocGo rt S tb R W m0 Mid stop End k
      ((N, entryBytes * (24 * (ws.length / 8))) :: (T, tableBytes * (ws.length / 8)) :: bs) st) :
    AllocGo rt S tb R W m0 Mid stop End (k + 2) bs ⟨m, Host.addrOf kb⟩ := by
  have hbud := h.budget
  -- the tables' block
  let t0 : RtState → List (BitVec 64 × Nat) → Prop := fun σ l ↦ σ = cst S R W m0 bs l
  have he0 : Entry (cl t0 rt S S' R W m0 bs ws m) := h.entry
  rw [AllocGo]
  refine (seg_of (bl := []) (entry_call hp he0 (h.inK []) (entry_at he0 rfl))).monoR fun st1 ⟨h1, hr1⟩ ↦ ?_
  rcases h1 with h1 | ⟨hM, hB⟩
  · exact absurd hrows h1.2
  refine .inr ⟨hr1, .malloc (h.heap hM) hM.pc (hM.rdi ▸ hM.pos) fun st2 bs2 hc2 hr2 ↦ ⟨hMid _ _, ?_⟩⟩
  obtain ⟨bl2, rfl, hb2, hret2⟩ := h.ret (bl := []) hM hc2 hr2 (fun _ hb ↦ (nomatch hb)) (fun _ ↦ rfl) fun _ ↦ rfl
  generalize hT : reg st2.data .rax = T at hb2 hret2
  have hk2 : ∀ q, AllocRd S R W m0 bs q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome := fun q hq hs ↦
    hc2.mapped q hq (hr1.2 q hs)
  obtain ⟨g2, hA2⟩ := hB (fun q ↦ T ≠ 0 ∧ InRange T (tabsLen (cl t0 rt S S' R W m0 bs ws m)) q) st2 hret2 fun h0 q hq ↦ ⟨hT ▸ h0, hT ▸ hq⟩
  let t1 := tie1 S R W m0 bs (tableBytes * (ws.length / 8)) T
  have he1 : Entry (cl t1 rt S S' R W m0 bs ws m) := h.entry
  have hI2 : InK (X64.Conf.claim rt (AllocRd S R W m0 (bl2 ++ bs)) (AllocWr S W m0 (bl2 ++ bs)))
      (fun q ↦ T ≠ 0 ∧ InRange T (tableBytes * (ws.length / 8)) q) (cl t1 rt S S' R W m0 bs ws m) := by
    have := h.inK (t := t1) bl2
    refine ⟨this.frame, this.out, this.w, this.got, fun q ⟨h0, hq⟩ ↦ this.blk q ?_⟩
    rcases hb2 with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd h1 h0
    · exact ⟨_, List.mem_singleton_self _, hq⟩
  have hA2' := ProverAsm.Commit.X64.Keep.At2.weaken hA2 (P' := Pa1 (fun q ↦ T ≠ 0 ∧ InRange T (tableBytes * (ws.length / 8)) q) (cl t1 rt S S' R W m0 bs ws m)) fun hP ↦ by
    obtain ⟨σ, hσ⟩ := hP.rt
    refine ⟨hP.rows, hP.g22, ⟨σ, hσ.imp (And.imp_right (And.imp_left fun hn ↦ rtNow_tie hn fun hs ↦ ⟨hs, fun h ↦ absurd rfl h⟩))
      fun ⟨h0, hn⟩ ↦ ⟨h0, rtNow_tie hn fun hs ↦ ⟨hs, fun _ ↦ ?_⟩⟩⟩, hP.df, hP.inB⟩
    have hpos : 0 < tableBytes * (ws.length / 8) := hM.pos
    have hin := hP.inB h0
    have hT0 := (hin _ (start_in hpos)).1
    rcases hb2 with ⟨h1, -⟩ | ⟨hN, -⟩
    · exact absurd h1 hT0
    have hg := (hn.handed _ (List.mem_singleton_self _)).2.1
    exact ⟨hT0, congrArg (fun y ↦ some (y, _)) (start_eq hpos hg hN.noWrap fun q hq ↦ (hin q hq).2)⟩
  -- the tables, and the nibbles' block
  rw [AllocGo]
  refine (seg_of (Eventually.bindR (tabs_run hp he1 hI2 (X64.memsetR_claim hbud) (X64.memcpyR_claim hbud) hA2')
    (Q := fun st ↦ ClaimNull (nullCalls kb) st ∨ ∃ g σ', MalAt (cl t1 rt S S' R W m0 bs ws m) σ' [(g, tableBytes * (ws.length / 8))] (nibsLen (cl t1 rt S S' R W m0 bs ws m)) st ∧
      ∀ (B' : BitVec 64 → Prop) st2, MalRet (cl t1 rt S S' R W m0 bs ws m) σ' [(g, tableBytes * (ws.length / 8))] (nibsLen (cl t1 rt S S' R W m0 bs ws m)) st st2 →
        (reg st2.data .rax ≠ 0 → ∀ q, InRange (reg st2.data .rax) (nibsLen (cl t1 rt S S' R W m0 bs ws m)) q → B' q) →
        ∃ g', At2 kb m frameSize (Out (cl t1 rt S S' R W m0 bs ws m)) NoH alloc2 (Pa2 B' (cl t1 rt S S' R W m0 bs ws m)) g' st2 (rtRel (cst S R W m0 bs []).own))
    fun st3 h3 ↦ ?_)).monoR fun st4 ⟨h4, hr4⟩ ↦ ?_
  · rcases h3 with h3 | ⟨g3, hA3⟩
    · exact .done _ (.inl h3)
    · exact (tabDone_call hp he1 hI2 hA3).monoR fun st4 ⟨σ', h4⟩ ↦ .inr ⟨_, σ', h4⟩
  rcases h4 with h4 | ⟨g, σ', hM4, hB4⟩
  · exact .inl (hstop _ h4)
  obtain ⟨rfl, hl⟩ := hM4.rt.tie
  obtain ⟨hT0, hl⟩ := hl (List.cons_ne_nil _ _)
  obtain rfl : g = T := congrArg Prod.fst (Option.some.inj hl)
  obtain ⟨h1, -⟩ | ⟨hNT, rfl⟩ := hb2
  · exact absurd h1 hT0
  replace hNT : NewBlock S R W m0 bs st2.data.dmem g (tableBytes * (ws.length / 8)) := hNT
  refine .inr ⟨hr4, .malloc (h.heap hM4) hM4.pc (hM4.rdi ▸ hM4.pos) fun st5 bs5 hc5 hr5 ↦ ⟨hMid _ _, ?_⟩⟩
  obtain ⟨bl5, rfl, hb5, hret5⟩ := h.ret (bl := [(g, tableBytes * (ws.length / 8))]) hM4 hc5 hr5
    (fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hNT.pos) (fun _ ↦ ⟨rfl, fun _ ↦ ⟨hT0, rfl⟩⟩) fun _ ↦ ⟨rfl, fun _ ↦ ⟨hT0, rfl⟩⟩
  generalize hN : reg st5.data .rax = N at hb5 hret5
  have hk5 : ∀ q, AllocRd S R W m0 ([(g, tableBytes * (ws.length / 8))] ++ bs) q → (st2.data.dmem.get? q).isSome → (st5.data.dmem.get? q).isSome :=
    fun q hq hs ↦ hc5.mapped q hq (hr4.2 q hs)
  obtain ⟨g5, hA5⟩ := hB4 (fun q ↦ N ≠ 0 ∧ InRange N (nibsLen (cl t1 rt S S' R W m0 bs ws m)) q) st5 hret5 fun h0 q hq ↦ ⟨hN ▸ h0, hN ▸ hq⟩
  let t2 := tie2 (tableBytes * (ws.length / 8)) (entryBytes * (24 * (ws.length / 8))) g N
  have he2 : Entry (cl t2 rt S S' R W m0 bs ws m) := h.entry
  have hI5 : InK (X64.Conf.claim rt (AllocRd S R W m0 (bl5 ++ bs)) (AllocWr S W m0 (bl5 ++ bs)))
      (fun q ↦ N ≠ 0 ∧ InRange N (entryBytes * (24 * (ws.length / 8))) q) (cl t2 rt S S' R W m0 bs ws m) := by
    have := h.inK (t := t2) bl5
    refine ⟨this.frame, this.out, this.w, this.got, fun q ⟨h0, hq⟩ ↦ this.blk q ?_⟩
    rcases hb5 with ⟨h1, -⟩ | ⟨-, rfl⟩
    · exact absurd h1 h0
    · exact ⟨_, List.mem_cons_self, hq⟩
  have hA5' := ProverAsm.Commit.X64.Keep.At2.weaken hA5 (P' := Pa2 (fun q ↦ N ≠ 0 ∧ InRange N (entryBytes * (24 * (ws.length / 8))) q) (cl t2 rt S S' R W m0 bs ws m)) fun hP ↦ by
    obtain ⟨σ, hσ⟩ := hP.rt
    refine ⟨hP.rows, hP.g22, hP.df, hP.t0, ⟨σ, hσ.imp (And.imp_right (And.imp_left fun hn ↦ rtNow_tie hn fun _ h ↦ absurd h (by simp)))
      fun ⟨h0, hn⟩ ↦ ⟨h0, rtNow_tie hn fun hs _ ↦ ?_⟩⟩, hP.tabs, hP.inB⟩
    have hpos : 0 < entryBytes * (24 * (ws.length / 8)) := hM4.pos
    have hin := hP.inB h0
    have hN0 := (hin _ (start_in hpos)).1
    rcases hb5 with ⟨h1, -⟩ | ⟨hN, -⟩
    · exact absurd h1 hN0
    have hg := (hn.handed _ List.mem_cons_self).2.1
    have e1 : g5 26 = N := start_eq hpos hg hN.noWrap fun q hq ↦ (hin q hq).2
    have e2 : g5 21 = g := congrArg Prod.fst (Option.some.inj (hs.2 (List.cons_ne_nil _ _)).2)
    exact ⟨hT0, hN0, congrArg₂ (fun y z ↦ [(y, entryBytes * (24 * (ws.length / 8))), (z, tableBytes * (ws.length / 8))]) e1 e2⟩
  -- the nibbles, to the return
  refine AllocGo.run ((seg_of (nibs_run hp he2 hI5 hA5')).monoR fun st6 ⟨h6, hr6⟩ ↦ ?_)
  rcases h6 with h6 | h6
  swap
  · exact .inl (hstop _ h6)
  refine .inr ⟨hr6, ?_⟩
  obtain ⟨r1, r2, r3, r4, σ', T', N', r5, r6, r7, w0, w8, w16, w24, w32, w40, w48, w49, w50⟩ := h6
  obtain ⟨-, hN0, hl⟩ := r7.tie rfl
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hl
  obtain ⟨⟨rfl, -⟩, rfl, -⟩ := hl
  obtain ⟨h1, -⟩ | ⟨hNN, rfl⟩ := hb5
  · exact absurd h1 hN0
  replace hNN : NewBlock S R W m0 ((T', tableBytes * (ws.length / 8)) :: bs) st5.data.dmem N' (entryBytes * (24 * (ws.length / 8))) := hNN
  refine cont st6 T' N' ⟨r1, r2, r5.1, r4, r3, ⟨w0, w8, w16, w24, w32, w40, w48, w49, w50⟩, { hNT with mapped := fun i hi ↦ ?_ },
    { hNN with mapped := fun i hi ↦ hr6.2 _ (hNN.mapped i hi) }, fun q hq hs hr hm ↦ r6 q ?_, fun q hq hw ↦ ?_, fun q hq hs ↦ ?_⟩
  · refine hr6.2 _ (hk5 _ ?_ (hNT.mapped i hi))
    exact .inr (.inr (.inr (.inr ⟨_, List.mem_cons_self, inRange_of_lt _ hi⟩)))
  · rintro (h1 | h1 | h1 | h1)
    · exact h1.1 hq
    · exact hs h1
    · exact hr h1
    · change (m.dmem.get? q).isNone = true at h1
      rw [Option.isNone_iff_eq_none] at h1
      rw [h1] at hm
      cases hm
  · -- a byte that the claim only reads, segment by segment
    have more : ∀ q, AllocRd S R W m0 bs q → AllocRd S R W m0 ((T', tableBytes * (ws.length / 8)) :: bs) q := fun q h ↦ h.more fun b hb ↦ List.mem_cons_of_mem _ hb
    have w4 : ¬ AllocWr S W m0 ((T', tableBytes * (ws.length / 8)) :: bs) q := by
      rintro (h1 | h1 | ⟨b, hb, h1⟩)
      · exact hw (.inl h1)
      · exact hw (.inr (.inl h1))
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hNT.off q h1 hq
        · exact hw (.inr (.inr ⟨b, hb, h1⟩))
    have w6 : ¬ AllocWr S W m0 ((N', entryBytes * (24 * (ws.length / 8))) :: (T', tableBytes * (ws.length / 8)) :: bs) q := by
      rintro (h1 | h1 | ⟨b, hb, h1⟩)
      · exact w4 (.inl h1)
      · exact w4 (.inr (.inl h1))
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hNN.off q h1 (more q hq)
        · exact w4 (.inr (.inr ⟨b, hb, h1⟩))
    have low : ∀ {st : MachineState}, HeapCall rt S S' m0 st → ¬ scratch st.data S' q := fun H hs ↦ hw (.inr (.inl (H.sub q (LibcWitness.scratch_scratchRet hs))))
    exact (hr6.1 q w6).trans ((hc5.mem q (more q hq) (low (h.heap hM4)) id).trans ((hr4.1 q w4).trans ((hc2.mem q hq (low (h.heap hM)) id).trans (hr1.1 q hw))))
  · exact hr6.2 _ (hk5 _ (hq.more fun b hb ↦ List.mem_cons_of_mem _ hb) (hk2 q hq hs))

end

#guard_axioms new_go

end

end ProverX64V3Clmul.BitFold
