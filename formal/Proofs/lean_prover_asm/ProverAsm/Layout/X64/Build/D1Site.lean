module

public import ProverAsm.Layout.X64.Build.Entry
public import ProverAsm.Layout.X64.Build.D1Open
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverX64V3Clmul.Pool.GPowers.Local
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot
public import ProverX64V3Clmul.Mle.FillTab.Claims

/-!
# `g_powers`' dispatch (D1) under the pool's contract, from its opening to the end of the wait (x86-64)

`AtOpen`: the machine at the store that opens the dispatch (directive 259): the pool in R13, the buffer in R15; the way from the fragment's
start (`CallSince`, the live blocks, the words that the pool reads); the published job; its environment in the frame; the dispatch lock held, its address at `120(%rsp)`, the result mutex free; the buffer,
a block handed out along the fragment, or empty.

`d1_dispatch`: from there, under `DrainSpecMachine`, the machine is at the locks' release (292), the wait over, in a state of the wait's
invariant, with memory as `DrainEnd` says of the sequential view `d1View` of `drain`'s call. The window is by its check
(`Open.quietOpen_view`), the wait by its check (`Quiet.quietWait_of`), the claims by the trampoline's confined walk (`gPowers_dispatch`).

`ConstOff`: the trampoline's constant `.LCPI766_0` is off the fragment's stack and frame, the workers' scratches, the GOT slots, the
threads' memory and the blocks that the fragment frees (`constOff`, from `BuildPre`). A claim reads it while the threads run.
-/

namespace ProverAsm.Layout.X64.Build.D1

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Pool.GPowers (GPowersR gWord gPowers_dispatch)
open ProverX64V3Clmul.Trace.Append.Body (stack_since slotsOk_since stopsOk_false)

@[expose] public section

/-- **The trampoline's constant in its place** at the fragment's start `m`. -/
def ConstOff [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (rs : List (BitVec 64 × Nat))
    (m : MachineData) : Prop :=
  ∀ q, InRange (addrOf gPowersConst) 16 q → ¬ scratchRet (entryM m) (S + 2880) q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
    ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem q ∧ ¬ InRegions rs q

/-- The job's environment, its pair and its chunk view in the frame at RSP `F`. -/
abbrev envA (F : BitVec 64) : BitVec 64 := F + BitVec.ofNat 64 320
abbrev pairA (F : BitVec 64) : BitVec 64 := F + BitVec.ofNat 64 2192
abbrev viewA (F : BitVec 64) : BitVec 64 := F + BitVec.ofNat 64 1344

/-- `g_powers`' job of `n` words. -/
abbrev d1Job [Kraken.Labels] (F : BitVec 64) (n : Nat) : Job := gPowersJob (envA F) (addrOf gPowersVtableLabel) n

/-- **At the store that opens the dispatch** (directive 259), the fragment entered at `m0` with the runtime at `σ`, the runtime now at `σ'`:
the buffer of `n` words at `base`. -/
structure AtOpen [Host] (k : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : BuildArgs)
    (m0 : MachineData) (σ' : RtState) (base : BitVec 64) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 259)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  r13 : reg st.data .r13 = pool
  r15 : reg st.data .r15 = base
  rt : RtAt rt σ' st.data.dmem
  tls : TlsScratch σ' T sc.tbs sc.off sc.lines st.data.dmem
  since : CallSince T pool wp a.taken σ sc.lines m0.dmem σ' sc.lines st.data.dmem
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ'.live
  fixed : ∀ q, DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q ∨
    InRange (addrOf gPowersConst) 16 q → st.data.dmem.get? q = m0.dmem.get? q
  workers : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 wp.toNat
  len : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolWorkersLen) 8 T
  shut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (pool + BitVec.ofNat 64 poolEntry) 8 v
  data : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolJob) 8 (envA (rspOf m0)).toNat
  vtable : WordAt st.data.dmem (pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf gPowersVtableLabel).toNat
  tasks : WordAt st.data.dmem (pool + BitVec.ofNat 64 (poolJob + 16)) 8 ((n + 4096 - 1) / 4096)
  counter : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt st.data.dmem (pool + BitVec.ofNat 64 poolExited) 8 0
  env : WordAt st.data.dmem (envA (rspOf m0)) 8 (pairA (rspOf m0)).toNat
  pair : WordAt st.data.dmem (pairA (rspOf m0) + 8#64) 8 (viewA (rspOf m0)).toNat
  view : WordAt st.data.dmem (viewA (rspOf m0)) 8 base.toNat ∧ WordAt st.data.dmem (viewA (rspOf m0) + 8#64) 8 4096 ∧
    WordAt st.data.dmem (viewA (rspOf m0) + 16#64) 8 n
  lock : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 1
  poison : WordAt st.data.dmem (pool + BitVec.ofNat 64 540) 1 0
  mutex : WordAt st.data.dmem (pool + BitVec.ofNat 64 544) 5 0
  payload : WordAt st.data.dmem (pool + BitVec.ofNat 64 552) 8 0
  guard : WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 120) 8 (pool + BitVec.ofNat 64 536).toNat
  panic : ∀ q, InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q = m0.dmem.get? q
  buf : n = 0 ∨ FreshK σ σ' m0 (base, 8 * n) st.data

/-- **The dispatch's job at the opening `o`**, `m` the sequential view of `drain`'s call: the dispatch for the pool's contract
(`DispatchAt`), the job's words and buffer (`GPowersInv`) off the dispatcher's `WORKER_ID`, and the job's bytes (`JobOk`). -/
def AtJob [Host] (rt : Runtime) (σ' : RtState) (T : Nat) (wp cell : BitVec 64) (sc : Scratches) (F : BitVec 64) (Sd : Nat)
    (base : BitVec 64) (n : Nat) (o : MachineState) (m : MachineData) : Prop :=
  ∃ (slot : BitVec 64 → Prop) (out : Int64) (J I : MachineState → Prop),
    DispatchAt rt Sd T sc.tbs sc.off (d1Job F n) cell σ' sc.lines wp o m slot (fun _ ↦ False) out J I (fun _ ↦ False) ∧
    GPowersInv (envA F) (pairA F) (viewA F) base n m.dmem ∧
    (∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i) ∧ ¬ GPowersR (envA F) (pairA F) (viewA F) (cell + BitVec.ofNat 64 i)) ∧
    ∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off (d1Job F n) cell σ' sc.lines 0 m slot (fun _ ↦ False) (fun _ ↦ False) stk mem)
      (GPowersJ (envA F) (pairA F) (viewA F) base n) (fun _ ↦ GPowersR (envA F) (pairA F) (viewA F)) (gPowersW base n)

/-- The site at the opening `o`, for the check of the window. -/
def openCtx [Kraken.Labels] (pool wp F : BitVec 64) (T Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := pool
  wp := wp
  F := F
  T := T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem pool 8)
  thr := thr
  C := openCert
  m := o

/-- **The sequential view of `drain`'s call** (directive 271) from the opening `o`. -/
def d1View [Host] (k : Nat) (pool wp F : BitVec 64) (T Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (openCtx pool wp F T Sd thr o).view openFin (Host.addrOf (k + 272)) o

end

public section

section
variable {F q : BitVec 64}

/-- A byte of the environment's words is in the frame, from `320(%rsp)`. -/
theorem env_byte (hF : F.toNat + 2888 ≤ 2 ^ 64) (hq : ∃ x ∈ gPowersWords (envA F) (pairA F) (viewA F), InRange x 8 q) :
    F.toNat + 320 ≤ q.toNat ∧ q.toNat < F.toNat + 2888 := by
  have key : ∀ o : Nat, 320 ≤ o → o + 8 ≤ 2888 → InRange (F + BitVec.ofNat 64 o) 8 q → F.toNat + 320 ≤ q.toNat ∧ q.toNat < F.toNat + 2888 :=
    fun o h1 h2 h ↦ by
      have e : (F + BitVec.ofNat 64 o).toNat = F.toNat + o := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e] at h
      omega
  obtain ⟨x, hx, hq⟩ := hq
  simp only [gPowersWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact key 320 (by decide) (by decide) hq
  · exact key 2200 (by decide) (by decide) (by rwa [BitVec.add_assoc] at hq)
  · exact key 1344 (by decide) (by decide) hq
  · exact key 1352 (by decide) (by decide) (by rwa [BitVec.add_assoc] at hq)
  · exact key 1360 (by decide) (by decide) (by rwa [BitVec.add_assoc] at hq)

end

/-- A byte of a word at an offset. -/
theorem in_iff {x q : BitVec 64} {c w : Nat} (h : x.toNat + c + w ≤ 2 ^ 64) (hw : 0 < w) :
    InRange (x + BitVec.ofNat 64 c) w q ↔ x.toNat + c ≤ q.toNat ∧ q.toNat < x.toNat + c + w := by
  have e : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [e]; exact h), e]

section
variable [Host] {k kt : Nat} {rt rt₀ : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {σ' : RtState} {base : BitVec 64} {n : Nat} {o : MachineState}

/-- **A byte of the buffer** is loose at the start, and at the opening it is data memory off the runtime, the scratches and the GOT. -/
theorem AtOpen.buf_byte (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) (ht : TlsScratch σ T sc.tbs sc.off sc.lines m0.dmem)
    {q : BitVec 64} (hq : InRange base (8 * n) q) :
    (σ.own q ∨ (m0.dmem.get? q).isNone) ∧ (o.data.dmem.get? q).isSome ∧ OffRt σ' T sc.tbs sc.off sc.lines q := by
  rcases h.buf with h0 | ⟨hl, hnl, hm, hnw, hbo⟩
  · subst h0
    exact absurd hq (Nat.not_lt_zero _)
  obtain ⟨hla, hld, hlm⟩ := h.rt.2.1
  obtain ⟨i, hi, rfl⟩ : ∃ i < 8 * n, q = base + BitVec.ofNat 64 i := Fragment.off_of_inRange hnw hq
  refine ⟨hbo i hi, hm i hi, hla _ hl i hi, gotApart_byte (h.rt.2.2.2.1 _ hl) hq, fun w hw hs ↦ ?_⟩
  obtain ⟨-, t2, -, -, -, -, t7⟩ := h.tls w hw
  rcases hs with hs | hs
  · exact t7 _ (.inl hs) _ hl hq
  · have hp : 0 < (sc.lines w).2 := by
      rcases Nat.eq_zero_or_pos (sc.lines w).2 with h0 | h0
      · unfold InRange lineBlock at hs
        rw [h0] at hs
        exact absurd hs (Nat.not_lt_zero _)
      · exact h0
    have hll := t2 hp
    by_cases hne : lineBlock (sc.lines w) = (base, 8 * n)
    · exact hnl (hne ▸ (ht w hw).2.1 hp)
    · exact Fragment.not_apart (hlm _ hll).2.1 hnw hs hq (live_apart hld _ hll _ hl hne)

/-- **The dispatching call's stack and the pool's bytes** at the opening: the stack's are data memory off the runtime; the pool's too, and off
the stack. -/
theorem base_facts (hT : 2 ≤ T) {mE : MachineData} (E : EntryOk rt₀ (S + 2880) σ T pool wp cell sc a.taken
    (addrOf gPowersVtableLabel) mE)
    (ed : mE.dmem = m0.dmem) (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) :
    (∀ q, scratchRet mE (S + 2880) q → (o.data.dmem.get? q).isSome ∧ OffRt σ' T sc.tbs sc.off sc.lines q) ∧
      (∀ q, scratchRet mE (S + 2880) q → (m0.dmem.get? q).isSome ∧ ¬ σ.own q) ∧
      ∀ q, PoolBytes σ T pool wp cell sc.tbs m0.dmem q → (m0.dmem.get? q).isSome ∧ ¬ scratchRet mE (S + 2880) q ∧ ¬ σ.own q ∧
        OffRt σ' T sc.tbs sc.off sc.lines q := by
  have L : CallSince T pool wp a.taken σ sc.lines mE.dmem σ' sc.lines o.data.dmem := by rw [ed]; exact h.since
  have PF := since_facts hT E L h.live
  refine ⟨fun q hq ↦ stack_since (md := o.data) E L hq, fun q hq ↦
    ⟨by rw [← ed]; exact BarFix.mapped E.rt.1.2.2 hq, E.rt.2.2.2.1 q hq⟩, fun q hq ↦ ?_⟩
  rw [← ed] at hq ⊢
  have hm := E.poolBytes_mapped hT hq
  obtain ⟨a1, a2, -⟩ := E.shared.2.2.2.1 q hq
  exact ⟨hm, a1, a2, (PF.shared q hq hm).1⟩

/-- **At the locks' release** (292): the wait over, RSP, the pool and the buffer as the site keeps them. -/
theorem wait_out (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) {m : MachineData} {st : MachineState} (h : Quiet.Inv (waitCtx pool m) (k + 272) waitTable st)
    (hpc : st.pc = Host.addrOf (k + 292)) :
    rspOf st.data = rspOf m + 8#64 ∧ reg st.data .r13 = reg m .r13 ∧ reg st.data .r15 = reg m .r15 ∧ st.data.df = false ∧
      reg st.data .r14 = BitVec.ofNat 64 (wordOf m.dmem (rspOf m + 8#64 + BitVec.ofNat 64 192) 8) := by
  have hall := List.all_eq_true.mp wait_regs
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := 20) (wait_frag hp) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) wait_last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hr : ∀ y ∈ waitRegs, y ∈ x.2.regs := fun y hy ↦
    Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy))
  have hreg := fun y hy ↦ hs.regs y (hr y hy)
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx pool m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx pool m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, hini nofun (hreg (.r13, .ini .r13 0) (by simp [waitRegs])), hini nofun (hreg (.r15, .ini .r15 0) (by simp [waitRegs])), hs.df, ?_⟩
  swap
  · obtain ⟨o, ho, h⟩ := hreg (.r14, .slot 0) (by simp [waitRegs])
    cases ho
    exact h
  have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx pool m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp, .ini .rsp 0) (by simp [waitRegs])
  rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
  exact h

/-- What the wait's end gives of the dispatch, from the opening's memory `d` with the view `m` of `drain`'s call: the view's place, and
what the dispatch leaves from there. -/
@[expose] def Out (k : Nat) (rt : Runtime) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (F : BitVec 64) (Sd : Nat) (base : BitVec 64)
    (n : Nat) (d : DataMem) (m : MachineData) (st : MachineState) : Prop :=
  (rspOf m = F - 8#64 ∧ reg m .rdi = pool ∧ (∀ q, (m.dmem.get? q).isSome = (d.get? q).isSome) ∧
    SameOutside d m.dmem fun q ↦ InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q) ∧
  st.pc = Host.addrOf (k + 292) ∧ rspOf st.data = F ∧ reg st.data .r13 = pool ∧ reg st.data .r15 = base ∧ st.data.df = false ∧
    reg st.data .r14 = BitVec.ofNat 64 (wordOf m.dmem (F + BitVec.ofNat 64 192) 8) ∧ (∃ j, Waited pool j st.data.dmem) ∧
    (∃ σ1 lines1, DrainEnd Sd T (d1Job F n) 0 (gPowersEff gWord base n) (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off sc.lines m
      { m with dmem := st.data.dmem } σ1 lines1) ∧ Woken T wp σ.thr m.dmem st.data.dmem

/-! The pool's facts at a dispatch say nothing of the runtime's invariant. -/

omit [Host] in
private theorem barFix_rt [Kraken.Labels] {rt rt₀ : Runtime} {S c0 T off : Nat} {tbs : Nat → BitVec 64} {job : Job}
    {cell : BitVec 64} {σ : RtState}
    {l : Nat → BitVec 64 × Nat} {md : MachineData} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem}
    (h : BarFix (dispOf rt₀ S T tbs off job cell σ l c0 md slot priv stop stk mem)) :
    BarFix (dispOf rt S T tbs off job cell σ l c0 md slot priv stop stk mem) := ⟨h.bar, h.fix, h.got⟩

omit [Host] in
private theorem slotsOk_rt [Kraken.Labels] {rt rt₀ : Runtime} {S c0 T off : Nat} {tbs : Nat → BitVec 64} {job : Job}
    {cell : BitVec 64} {σ : RtState}
    {l : Nat → BitVec 64 × Nat} {md : MachineData} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop}
    {stk : Nat → BitVec 64} {mem : DataMem}
    (h : (dispOf rt₀ S T tbs off job cell σ l c0 md slot priv stop stk mem).SlotsOk) :
    (dispOf rt S T tbs off job cell σ l c0 md slot priv stop stk mem).SlotsOk := h

/-- `d1_dispatch` from the entry `mE` that holds the frame. -/
theorem d1_coreB (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt) {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hT : 2 ≤ T) {mE : MachineData} (E : EntryOk rt₀ (S + 2880) σ T pool wp cell sc a.taken (addrOf gPowersVtableLabel)
    mE)
    (ed : mE.dmem = m0.dmem) (hSF : S ≤ (rspOf m0).toNat) (hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64) (h16 : (rspOf m0).toNat % 16 = 0)
    (hsc : ∀ q, scratchRet mE (S + 2880) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 2888)
    (hvo : ∀ q, InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q →
      ¬ scratchRet mE (S + 2880) q ∧ ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q)
    (hvw : VtableSlotAt m0.dmem (addrOf gPowersVtableLabel) vtableCall (Kraken.label! gPowersTrampoline))
    (hco : ∀ q, InRange (addrOf gPowersConst) 16 q → (¬ scratchRet mE (S + 2880) q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q ∧ ¬ InRegions a.taken q) ∧ (m0.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hcw : WordAt m0.dmem (addrOf gPowersConst) 16 gPowersConstWord) (hca : (addrOf gPowersConst).toNat % 16 = 0)
    (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) :
    AtJob rt σ' T wp cell sc (rspOf m0) Sd base n o (d1View k pool wp (rspOf m0) T Sd σ'.thr o.data) ∧
    Eventually (step1 Host.exe) (Out k rt σ' T pool wp sc (rspOf m0) Sd base n o.data.dmem
      (d1View k pool wp (rspOf m0) T Sd σ'.thr o.data)) o := by
  have L : CallSince T pool wp a.taken σ sc.lines mE.dmem σ' sc.lines o.data.dmem := by rw [ed]; exact h.since
  have hd128 : drainFrame = 128 := rfl
  have PF := since_facts hT E L h.live
  have PP := E.ready.1.2.1 hT
  have ht0 : TlsScratch σ T sc.tbs sc.off sc.lines m0.dmem := by rw [← ed]; exact E.ready.1.2.2.2.1
  have hpz := PP.pool
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (h.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (h.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  obtain ⟨hstk, hstk0, hpb⟩ := base_facts hT E ed h
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ T pool wp cell sc.tbs m0.dmem q := fun hq ↦ .inl (.inl ⟨hT, .inl hq⟩)
  have hro : ∀ q, ThreadRo q → (m0.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet mE (S + 2880) q ∧ ¬ InRange pool poolBytes q := fun q hq ↦ by
    obtain ⟨a1, a2, -⟩ := E.shared.2.2.2.2.1 hT q hq
    refine ⟨by rw [← ed]; exact (E.shared.2.2.2.2.2 hT).1 q (.inr hq), a2, a1, fun hin ↦ ?_⟩
    exact ((E.ready.2.2.2.1 hT).2.2 q hq).1 ⟨hT, .inl hin⟩
  -- The view of `drain`'s call.
  obtain ⟨fw, hfrag, hchk⟩ := open_frag hp
  let KO := openCtx pool wp (rspOf m0) T Sd σ'.thr o.data
  show AtJob rt σ' T wp cell sc (rspOf m0) Sd base n o (KO.view openFin (Host.addrOf (k + 272)) o.data) ∧ Eventually (step1 Host.exe) (Out k rt σ' T pool wp sc (rspOf m0) Sd base n o.data.dmem (KO.view openFin (Host.addrOf (k + 272)) o.data)) o
  obtain ⟨m, hm⟩ : ∃ m, m = KO.view openFin (Host.addrOf (k + 272)) o.data := ⟨_, rfl⟩
  rw [← hm]
  have hvr := Open.viewRegs_get (K := KO) (fin := openFin) o.data.regs
  have hrspm : rspOf m = rspOf m0 - 8#64 := by rw [hm]; exact hvr.2.1
  have hrdi : reg m .rdi = pool := by rw [hm]; exact hvr.1
  have hret1 : retOf m = Host.addrOf (k + 272) := by rw [hm]; exact Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → openFin.regs.lookup r = some v → reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    rw [hm]
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hr13m : reg m .r13 = pool := hmr .r13 (.var 1) (by simp [Open.callee]) open_fin.1
  have hr15m : reg m .r15 = base := (hmr .r15 (.var 35) (by simp [Open.callee]) open_fin.2).trans h.r15
  have hdfm : m.df = false := by rw [hm, Open.view_df]; exact h.df
  have hk1 : Kept o.data.dmem m.dmem := fun q hq ↦ by rw [hm]; exact Open.view_kept hq
  have hF8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have hW : SameOutside o.data.dmem m.dmem (fun q ↦ InRange (rspOf m0 - 8#64) 8 q ∨ InRange pool 8 q ∨
      InRange (pool + BitVec.ofNat 64 256) 8 q) := fun q hq ↦ by
    rw [hm]
    refine Open.viewMem_off fun hs ↦ ?_
    rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
    · exact absurd ho List.not_mem_nil
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · exact hq (.inl hs)
  have hrow : ∀ {q}, InRange (rspOf m0 - 8#64) 8 q → scratchRet mE (S + 2880) q ∧ q.toNat < (rspOf m0).toNat := fun {q} hq ↦ by
    rw [inRange_iff (by rw [hF8]; omega), hF8] at hq
    exact ⟨(hsc q).2 (by omega), by omega⟩
  have hWp : ∀ {q}, InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q → InRange pool poolBytes q := fun {q} hq ↦ by
    rcases hq with hq | hq
    · exact Nat.lt_of_lt_of_le hq (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have hWo : ∀ q, (InRange (rspOf m0 - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q) →
      OffRt σ' T sc.tbs sc.off sc.lines q := fun q hq ↦
    hq.elim (fun hq ↦ (hstk q (hrow hq).1).2) fun hq ↦ (hpb q (hpl (hWp hq))).2.2.2
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → (scratchRet mE (S + 2880) q → (rspOf m0).toNat ≤ q.toNat) →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ hW q fun hq ↦ hq.elim
    (fun hq ↦ by have := hrow hq; have := h2 this.1; omega) fun hq ↦ h1 (hWp hq)
  have hpw : ∀ {c w v : Nat}, 8 ≤ c → (c + w ≤ 256 ∨ 264 ≤ c) → c + w ≤ 640 → WordAt o.data.dmem (pool + BitVec.ofNat 64 c) w v →
      WordAt m.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 h3 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (pool + BitVec.ofNat 64 (c + i)).toNat = pool.toNat + (c + i) := toNat_add_ofNat _ _ (by omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 (c + i)) := inRange_ofLt (by unfold poolBytes; omega)
    refine hW _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact (hpb _ (hpl hin)).2.1 (hrow hq).1
    · rw [inRange_iff (by omega), e] at hq
      omega
    · rw [in_iff (by omega) (by decide), e] at hq
      omega
  have hfw : ∀ {c v : Nat}, c + 8 ≤ 2888 → WordAt o.data.dmem (rspOf m0 + BitVec.ofNat 64 c) 8 v →
      WordAt m.dmem (rspOf m0 + BitVec.ofNat 64 c) 8 v := fun {c v} hc hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (rspOf m0 + BitVec.ofNat 64 (c + i)).toNat = (rspOf m0).toNat + (c + i) := toNat_add_ofNat _ _ (by omega)
    exact hkeep _ (fun hin ↦ (hpb _ (hpl hin)).2.1 ((hsc _).2 (by omega))) fun _ ↦ by omega
  have hno : ∀ q, DispatchStatics cell q ∨ ThreadRo q ∨ InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q ∨
      InRange (addrOf gPowersConst) 16 q → m.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
    refine (hkeep q ?_ fun hs ↦ absurd hs ?_).trans (h.fixed q hq)
    · rcases hq with hq | hq | hq | hq
      · exact fun hin ↦ (PP.statics q ⟨hT, .inl hin⟩).1 hq
      · exact (hro q hq).2.2.2
      · exact fun hin ↦ (hvo q hq).2 (hpl hin)
      · exact fun hin ↦ (hco q hq).1.2.2.2.1 (hpl hin)
    · rcases hq with hq | hq | hq | hq
      · exact (hpb q (.inl (.inr (hq.imp_right fun hq ↦ hq.imp_right .inl)))).2.1
      · exact (hro q hq).2.2.1
      · exact (hvo q hq).1
      · exact (hco q hq).1.1
  -- `drain`'s stack.
  have hsm : ∀ q, scratchRet m (Sd + drainFrame) q ↔ (rspOf m0).toNat - 8 - (Sd + 128) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := fun q ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = (rspOf m0).toNat - 8 - (Sd + 128) := by
      rw [hrspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratchRet
    rw [inRange_iff (by rw [e]; omega), e]
    omega
  have hsub : ∀ q, scratchRet m (Sd + drainFrame) q → scratchRet mE (S + 2880) q := fun q hq ↦ by
    rw [hsm] at hq
    exact (hsc q).2 (by omega)
  have hrspn : (rspOf m).toNat = (rspOf m0).toNat - 8 := by rw [hrspm, hF8]
  have hstkm : StackOk m (Sd + drainFrame) := stackOk_of (by omega) (by omega) fun q hq ↦ hk1 q (hstk q (hsub q hq)).1
  let K := waitCtx pool m
  have hKsp : K.sp = rspOf m0 := by
    show rspOf m + 8#64 = _
    rw [hrspm, BitVec.sub_add_cancel]
  have hKs : ∀ q, K.Slot q → (rspOf m0).toNat + 192 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 200 := fun q ⟨c, hc, hq⟩ ↦ by
    have hc : c ∈ [192] := hc
    rw [List.mem_singleton] at hc
    subst hc
    rw [hKsp, in_iff (by omega) (by decide)] at hq
    exact hq
  have hSO : SiteOn mE m (S + 2880) Sd pool K.Slot (fun _ ↦ False) := ⟨hrdi, hstkm, hsub, fun q hq ↦ by
    have hq := hKs q (hq.elim id False.elim)
    exact ⟨(hsc q).2 (by omega), fun hs ↦ by rw [hsm] at hs; omega⟩⟩
  have Lm : CallSince T pool wp a.taken σ sc.lines mE.dmem σ' sc.lines m.dmem := L.trans (CallSince.write hk1 hanw (fun q hq ↦ by
    rcases hq with hq | hq
    · have e := hpw (c := poolWorkers) (w := 8) (by decide) (by decide) (by decide) h.workers
      have hb := h.workers
      have hin : (q - (pool + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
      have he := e.byte hin
      have hb' := hb.byte hin
      rw [BarFix.at_off] at he hb'
      rw [he, hb']
    · have hb : PoolBytes σ T pool wp cell sc.tbs m0.dmem q := .inl (.inl ⟨hT, .inr (.inl hq)⟩)
      refine hkeep q (fun hin ↦ ?_) fun hs ↦ absurd hs (hpb q hb).2.1
      exact Fragment.not_apart (show NoWrap pool poolBytes from hpnw) hanw hin hq PP.workers)
    fun q ⟨i, h0, hi, hx⟩ ↦ by
      -- a worker's `WORKER_ID`: late memory, off the pool, and a byte of the pool's threads, off the stack
      rw [L.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
      have hb : PoolBytes σ T pool wp cell sc.tbs m0.dmem q := .inr (.inl ⟨i, hi, .inr hx⟩)
      exact hkeep q (E.ready.2.2.1 hT q (Or.inr ⟨i, h0, hi, hx⟩)).1 fun hs ↦ absurd hs (hpb q hb).2.1)
  -- `drain`'s precondition.
  have hda : (envA (rspOf m0)).toNat = (rspOf m0).toNat + 320 := toNat_add_ofNat _ _ (by omega)
  have hDP : DrainPre Sd T (d1Job (rspOf m0) n) cell 0 0 m := by
    refine ⟨hstkm, by rw [hrspn]; omega, ?_, by rw [hrdi]; exact hpnw, by rw [hrdi]; exact hpw (by decide) (by decide) (by decide) h.counter, ?_, ?_,
      by omega, hdfm⟩
    · have ht : TopologyAt T m0.dmem := by rw [← ed]; exact E.ready.1.1
      exact ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ hno _ (.inl (.inl (inRange_ofLt hi)))
    · rw [hrdi]
      refine ⟨fun h0 ↦ ?_, hpw (by decide) (by decide) (by decide) h.data, hpw (by decide) (by decide) (by decide) h.vtable,
        hpw (by decide) (by decide) (by decide) h.tasks, ?_, hvw.2⟩
      · have := congrArg BitVec.toNat (show envA (rspOf m0) = 0 from h0)
        rw [hda] at this
        simp at this
      · exact hvw.1.of_agree fun i hi ↦ hno _ (.inr (.inr (.inl (slot_vtable (inRange_ofLt hi)))))
    · have hw : WordAt m0.dmem cell 8 0 := by rw [← ed]; exact E.ready.1.2.2.1
      exact hw.of_agree fun i hi ↦ hno _ (.inl (.inr (.inr (inRange_ofLt hi))))
  have hrt1 : RtAt rt σ' m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same h.rt hk1 hW (fun q hq ↦ (hWo q hq).1)
    fun l hl i hi hq ↦ (hWo _ hq).2.1 l hl i hi (BarFix.self _)
  have htls1 : TlsScratch σ' T sc.tbs sc.off sc.lines m.dmem := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside h.tls hk1 hW
    fun i hi q hq hw ↦ (hWo q hw).2.2 i hi (.inl hq)
  have hthere : PoolThere Sd T sc.tbs sc.off cell σ' sc.lines (d1Job (rspOf m0) n) wp m :=
    poolThere_of_since (job := d1Job (rspOf m0) n) hT E Lm hSO (fun q hq ↦ by
        have hn := (hvo q (slot_vtable hq)).2
        rw [← ed] at hn
        exact ⟨fun hm ↦ hn (.inl (.inl hm)), fun hl ↦ hn (lateMem_bytes hT hl)⟩)
      h.live (hpw (by decide) (by decide) (by decide) h.workers) (hpw (by decide) (by decide) (by decide) h.len)
      fun q hq ↦ by rw [ed]; exact hno q (.inr (.inl hq))
  -- The site at the opening.
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) h.rt hthere hrdi hrspm rfl rfl PP.workers (fun q hq ↦ (hstk q (hsub q hq)).2.2.1)
    (by show Sd + drainFrame + 8 ≤ (rspOf m0).toNat; omega) (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil)
    fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil
  have hentry1 : WordAt m.dmem (pool + BitVec.ofNat 64 poolEntry) 8 0 := by
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hMem : Open.Mem KO o.data.dmem := Open.mem_of (K := KO) (htop := fun q hq ↦ by
      have hq : InRange (rspOf m0 + BitVec.ofNat 64 0) 8 q := by rw [BitVec.add_zero]; exact hq
      rw [in_iff (by omega) (by decide)] at hq
      exact (hstk q ((hsc q).2 (by omega))).1) h.rt PF.live rfl hTb h.workers h.len (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil) fun q hq ↦ by
    have hq : InRange (rspOf m0 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
    refine (hstk q (hsub q ?_)).1
    unfold scratchRet
    rw [hrspm]
    exact hq
  have hgen : Open.Bytes o.data.dmem pool 8 KO.g0 := by
    have hw : WordAt o.data.dmem pool 8 (wordOf o.data.dmem pool 8) :=
      ⟨fun i hi ↦ (h.rt.2.1.2.2 _ PF.live.1).1 i (Nat.lt_of_lt_of_le hi (show 8 ≤ 640 by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt .r13 [] openCert) o.data :=
    Open.sat_open (K := KO) (pR := .r13) (ps := []) hMem h.rsp h.r13 rfl hgen (fun _ ho ↦ absurd ho List.not_mem_nil) (fun _ ho ↦ absurd ho List.not_mem_nil) h.df
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen openFin (Host.addrOf (k + 272)) o.data) openFin fw k openHead 60 r st'
  have hal : pool.toNat % 128 = 0 := PP.align
  have hopen : QuietOpen Host.exe rt Sd T wp σ' K.Slot (fun _ ↦ False) o m JO
      (Open.bound (KO.seen openFin (Host.addrOf (k + 272)) o.data) openFin fw k openHead 60) := by
    rw [hm]
    exact Open.quietOpen_view (K := KO) hfrag hKOk hchk open_fixed h.pc hSat rfl rfl hbud hal h16 (fun q ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil)
      (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ absurd ho List.not_mem_nil⟩) h.shut
  have hs192 : (rspOf m0 + BitVec.ofNat 64 192).toNat = (rspOf m0).toNat + 192 := toNat_add_ofNat _ _ (by omega)
  have hsl : ∀ q, InRange (rspOf m0 + BitVec.ofNat 64 192) 8 q → scratchRet mE (S + 2880) q := fun q hq ↦ by
    rw [in_iff (by omega) (by decide)] at hq
    exact (hsc q).2 (by omega)
  have hKok : K.Ok := by
    refine ⟨hr13m, show Reg64.r13 ≠ .rsp from nofun, by show pool.toNat + (poolExited + 8) ≤ 2 ^ 64; unfold poolExited; omega, ?_, ?_, ?_⟩ <;>
      (intro c hc; have hc : c ∈ [192] := hc; rw [List.mem_singleton] at hc; subst hc; rw [hKsp])
    · rw [hs192]; omega
    · exact fun i hi ↦ hk1 _ (hstk _ (hsl _ (inRange_ofLt hi))).1
    · have e : (pool + BitVec.ofNat 64 poolEntry).toNat = pool.toNat + 256 := toNat_add_ofNat _ 256 (by omega)
      have key : ∀ q, ¬ (InRange (pool + BitVec.ofNat 64 poolEntry) 8 q ∧ InRange (rspOf m0 + BitVec.ofNat 64 192) 8 q) := fun q ⟨h1, h2⟩ ↦
        (hpb q (hpl (hWp (.inr h1)))).2.1 (hsl q h2)
      show Apart (pool + BitVec.ofNat 64 poolEntry) 8 (rspOf m0 + BitVec.ofNat 64 192) 8
      unfold Apart
      rw [e, hs192]
      by_cases hle : pool.toNat + 256 ≤ (rspOf m0).toNat + 192
      · by_cases hlt : pool.toNat + 256 + 8 ≤ (rspOf m0).toNat + 192
        · exact .inl hlt
        · refine absurd ⟨?_, ?_⟩ (key (rspOf m0 + BitVec.ofNat 64 192))
          · rw [inRange_iff (by rw [e]; omega), e, hs192]; omega
          · rw [inRange_iff (by rw [hs192]; omega), hs192]; omega
      · by_cases hlt : (rspOf m0).toNat + 192 + 8 ≤ pool.toNat + 256
        · exact .inr hlt
        · refine absurd ⟨?_, ?_⟩ (key (pool + BitVec.ofNat 64 poolEntry))
          · rw [inRange_iff (by rw [e]; omega), e]; omega
          · rw [inRange_iff (by rw [hs192]; omega), hs192, e]; omega
  -- The job.
  have hbuf : ∀ q, InRange base (8 * n) q → _ := fun q hq ↦ h.buf_byte ht0 hq
  have nb : ∀ q, (m0.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange base (8 * n) q := fun q h1 h2 hq ↦
    (hbuf q hq).1.elim h2 fun hu ↦ by rw [← Option.not_isSome, h1] at hu; cases hu
  have henv : ∀ q, (∃ x ∈ gPowersWords (envA (rspOf m0)) (pairA (rspOf m0)) (viewA (rspOf m0)), InRange x 8 q) →
      scratchRet mE (S + 2880) q ∧ (rspOf m0).toNat + 320 ≤ q.toNat := fun q hq ↦ by
    have := env_byte hF hq
    exact ⟨(hsc q).2 (by omega), this.1⟩
  have hbb : base.toNat + 8 * n < 2 ^ 64 := by
    rcases h.buf with h0 | hf
    · rw [h0]; exact base.isLt
    · exact (h.rt.2.1.2.2 _ hf.1).2.2.2.2.2
  have hwn : ∀ {x : BitVec 64} {c : Nat}, x = rspOf m0 + BitVec.ofNat 64 c → c + 8 ≤ 2888 → x.toNat + 8 ≤ 2 ^ 64 := fun hx hc ↦ by
    rw [hx, toNat_add_ofNat _ _ (by omega)]
    omega
  have hinv : GPowersInv (envA (rspOf m0)) (pairA (rspOf m0)) (viewA (rspOf m0)) base n m.dmem := by
    have e2 : pairA (rspOf m0) + 8#64 = rspOf m0 + BitVec.ofNat 64 2200 := by rw [BitVec.add_assoc]; rfl
    have e3 : viewA (rspOf m0) + 8#64 = rspOf m0 + BitVec.ofNat 64 1352 := by rw [BitVec.add_assoc]; rfl
    have e4 : viewA (rspOf m0) + 16#64 = rspOf m0 + BitVec.ofNat 64 1360 := by rw [BitVec.add_assoc]; rfl
    have p := h.pair
    have v2 := h.view.2.1
    have v3 := h.view.2.2
    rw [e2] at p
    rw [e3] at v2
    rw [e4] at v3
    refine ⟨hfw (by decide) h.env, by rw [e2]; exact hfw (by decide) p, hfw (by decide) h.view.1, by rw [e3]; exact hfw (by decide) v2,
      by rw [e4]; exact hfw (by decide) v3, ?_, fun i hi ↦ hk1 _ (hbuf _ (inRange_ofNat hi (by omega))).2.1, hbb,
      hcw.of_agree fun i hi ↦ hno _ (.inr (.inr (.inr (inRange_ofLt hi)))), hca, fun x hx ↦ ⟨?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [show (viewA (rspOf m0)).toNat = (rspOf m0).toNat + 1344 from toNat_add_ofNat _ _ (by omega)]
      omega
    · simp only [gPowersWords, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hwn (c := 320) rfl (by decide)
      · exact hwn e2 (by decide)
      · exact hwn (c := 1344) rfl (by decide)
      · exact hwn e3 (by decide)
      · exact hwn e4 (by decide)
    · have := hstk0 _ (henv _ ⟨x, hx, inRange_ofLt hi⟩).1
      exact nb _ this.1 this.2
    · have := (hco _ (inRange_ofLt hi)).2
      exact nb _ this.1 this.2
  -- The job's bytes are off the pool's, the runtime's and `drain`'s stack.
  have hconstO : ∀ q, InRange (addrOf gPowersConst) 16 q → OffRt σ' T sc.tbs sc.off sc.lines q := fun q hq ↦ by
    obtain ⟨⟨a1, a2, a3, -, a5⟩, a6, a7⟩ := hco q hq
    have := PF.off q a1 a7 (by rw [ed]; exact a6) fun ⟨r, hr, hin⟩ ↦ (List.mem_append.1 hr).elim (fun hr ↦ a3 ⟨r, hr, hin⟩) fun hr ↦ a5 ⟨r, hr, hin⟩
    exact ⟨this.1, a2, this.2.1⟩
  have hJ : ∀ q, GPowersJ (envA (rspOf m0)) (pairA (rspOf m0)) (viewA (rspOf m0)) base n q →
      ¬ PoolBytes σ T pool wp cell sc.tbs mE.dmem q ∧ OffRt σ' T sc.tbs sc.off sc.lines q ∧ ¬ scratchRet m (Sd + drainFrame) q := fun q hq ↦ by
    rw [ed]
    rcases hq with hq | hq | hq
    · refine ⟨fun hb ↦ nb q (hpb q hb).1 (hpb q hb).2.2.1 hq, (hbuf q hq).2.2, fun hs ↦ ?_⟩
      have := hstk0 q (hsub q hs)
      exact nb q this.1 this.2 hq
    · have := henv q hq
      exact ⟨fun hb ↦ (hpb q hb).2.1 this.1, (hstk q this.1).2, fun hs ↦ by rw [hsm] at hs; omega⟩
    · exact ⟨(hco q hq).1.2.2.2.1, hconstO q hq, fun hs ↦ (hco q hq).1.1 (hsub q hs)⟩
  have hcellB : ∀ i < 8, PoolBytes σ T pool wp cell sc.tbs m0.dmem (cell + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (.inr (.inr (.inr (.inl (inRange_ofLt hi)))))
  have hcell : ∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i) ∧
      ¬ GPowersR (envA (rspOf m0)) (pairA (rspOf m0)) (viewA (rspOf m0)) (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hb := hcellB i hi
    refine ⟨nb _ (hpb _ hb).1 (hpb _ hb).2.2.1, fun hr ↦ ?_⟩
    rw [← ed] at hb
    exact (hJ _ (.inr hr)).1 hb
  have hroom : CounterRoom T (d1Job (rspOf m0) n).tasks 0 := by
    have h1 : (d1Job (rspOf m0) n).tasks = (n + 4096 - 1) / 4096 := rfl
    rw [h1]
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Nat.le_total T ((n + 4096 - 1) / 4096 / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hDA : DispatchAt rt Sd T sc.tbs sc.off (d1Job (rspOf m0) n) cell σ' sc.lines wp o m K.Slot (fun _ ↦ False)
      (Host.addrOf (k + 292)) JO (Quiet.Inv K (k + 272) waitTable) (fun _ ↦ False) := {
    pre := hDP
    cellEq := E.ready.1.2.2.2.2.1
    rtAt := hrt1
    tls := htls1
    cells := E.ready.2.1
    loc := fun q hq ↦ (hstk q (hsub q hq)).2
    there := hthere
    room := hroom
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hpw (by decide) (by decide) (by decide) h.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      refine Quiet.quietWait_of (K := waitCtx pool m) (o := 20) (kn := []) (wait_frag hp) hKok ?_ (fun r n h ↦ by cases h) hret1 wait_check
      have hal : (reg (KO.view openFin (Host.addrOf (k + 272)) o.data) .rdi).toNat % 128 = 0 := by
        rw [show reg (KO.view openFin (Host.addrOf (k + 272)) o.data) .rdi = pool from hvr.1]
        exact hal
      rw [hm]
      exact Open.saved_of (K := KO.seen openFin (Host.addrOf (k + 272)) o.data) hal hvr.1 hvr.2.1
    stops := stopsOk_false
    slots := fun _ _ ↦ slotsOk_rt (slotsOk_since (job := d1Job (rspOf m0) n) hT E Lm hSO)
    pool := fun _ _ ↦ barFix_rt (barFix_of_since (job := d1Job (rspOf m0) n) hT E Lm hSO) }
  have hJO : ∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off (d1Job (rspOf m0) n) cell σ' sc.lines 0 m K.Slot (fun _ ↦ False)
      (fun _ ↦ False) stk mem) (GPowersJ (envA (rspOf m0)) (pairA (rspOf m0)) (viewA (rspOf m0)) base n)
      (fun _ ↦ GPowersR (envA (rspOf m0)) (pairA (rspOf m0)) (viewA (rspOf m0))) (gPowersW base n) := by
    refine fun stk mem ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun _ q _ hq ↦ .inl (.inr hq), fun c q _ hq ↦ ?_⟩
    · rcases hq with hq | hq | hq
      · exact hk1 q (hbuf q hq).2.1
      · exact hk1 q (hstk q (henv q hq).1).1
      · show (m.dmem.get? q).isSome
        rw [hno q (.inr (.inr (.inr hq)))]
        exact (hco q hq).2.1
    · obtain ⟨b1, b2, b3⟩ := hJ q hq
      obtain ⟨h1, h2⟩ := free_byte (job := d1Job (rspOf m0) n) (S' := Sd) (c0 := 0) (stk := stk) (mem := mem) (slot := K.Slot)
        (priv := fun _ ↦ False) (stop := fun _ ↦ False) hT E Lm hSO.rdi b1 b2.2.1 not_false
      exact ⟨fun hs ↦ b3 (ProverX64V3Clmul.Trace.scratchRet_of_scratch hs), h2, h1, b2⟩
    · have hq := ProverX64V3Clmul.Pool.GPowers.inTasks_buf hq
      obtain ⟨b1, b2, b3⟩ := hJ q (.inl hq)
      refine ⟨.inl hq, free_write (rt := rt) (S' := Sd) (σ := σ') (sc := sc) (md := m) (job := d1Job (rspOf m0) n) (lines := sc.lines) (c0 := 0)
        (stk := stk) (mem := mem) (slot := K.Slot) (priv := fun _ ↦ False) (stop := fun _ ↦ False) b1 b2.2.1 (fun hv ↦ ?_) (fun hr ↦ ?_) (fun hsl ↦ ?_) fun hr ↦ ?_⟩
      · have := E.vt q hv
        rw [ed] at this
        exact nb q this.1 this.2.1 hq
      · rw [hrspm] at hr
        have := hstk0 q (hrow hr).1
        exact nb q this.1 this.2 hq
      · have := hstk0 q (hSO.slot q (.inl hsl)).1
        exact nb q this.1 this.2 hq
      · exact nb q (hro q hr).1 (hro q hr).2.1 hq
  refine ⟨⟨_, _, _, _, hDA, hinv, hcell, hJO⟩, (gPowers_dispatch hpT hd h40 hDA hinv hcell hJO).mono fun st3 h3 ↦ ?_⟩
  · rcases h3 with hstop | ⟨hpc3, hI3, hw3, hend, hwk⟩
    · exact hstop.elim
    obtain ⟨o1, o2, o3, o4, o5⟩ := wait_out hp hI3 hpc3
    refine ⟨⟨hrspm, hrdi, fun q ↦ by rw [hm]; exact Open.view_mapped hKOk hMem q, hW⟩, hpc3, by rw [o1, hrspm, BitVec.sub_add_cancel], o2.trans hr13m, o3.trans hr15m, o4,
      by rw [o5, hrspm, BitVec.sub_add_cancel], ?_, hend, hwk⟩
    rwa [hrdi] at hw3

/-- `d1_coreB` where the function is placed. -/
theorem d1_core (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt) {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hT : 2 ≤ T) {mE : MachineData} (E : EntryOk rt₀ (S + 2880) σ T pool wp cell sc a.taken (addrOf gPowersVtableLabel)
    mE)
    (ed : mE.dmem = m0.dmem) (hSF : S ≤ (rspOf m0).toNat) (hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64) (h16 : (rspOf m0).toNat % 16 = 0)
    (hsc : ∀ q, scratchRet mE (S + 2880) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 2888)
    (hvo : ∀ q, InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q →
      ¬ scratchRet mE (S + 2880) q ∧ ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q)
    (hvw : VtableSlotAt m0.dmem (addrOf gPowersVtableLabel) vtableCall (Kraken.label! gPowersTrampoline))
    (hco : ∀ q, InRange (addrOf gPowersConst) 16 q → (¬ scratchRet mE (S + 2880) q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ PoolBytes σ T pool wp cell sc.tbs m0.dmem q ∧ ¬ InRegions a.taken q) ∧ (m0.dmem.get? q).isSome ∧ ¬ σ.own q)
    (hcw : WordAt m0.dmem (addrOf gPowersConst) 16 gPowersConstWord) (hca : (addrOf gPowersConst).toNat % 16 = 0)
    (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) :
    Eventually (step1 Host.exe) (Out k rt σ' T pool wp sc (rspOf m0) Sd base n o.data.dmem
      (d1View k pool wp (rspOf m0) T Sd σ'.thr o.data)) o :=
  (d1_coreB hp hpT hd h40 hSd hbud hT E ed hSF hF h16 hsc hvo hvw hco hcw hca h).2

/-- What `BuildPre` says of the trampoline's constant: its bytes are data memory and none of the runtime's; its value; its alignment. -/
theorem const_facts (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) :
    (∀ q, InRange (addrOf gPowersConst) 16 q → (m0.dmem.get? q).isSome) ∧ (∀ q, InRange (addrOf gPowersConst) 16 q → ¬ σ.own q) ∧
      WordAt m0.dmem (addrOf gPowersConst) 16 gPowersConstWord ∧ (addrOf gPowersConst).toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, hal, -, -, -, -, -, -, -, -, hro, -⟩ := hpre
  have hrs := hro (addrOf gPowersConst, 16) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨fun q hq ↦ BarFix.mapped hrs.1 hq, fun q hq ↦ ?_, hw, hal⟩
  have := (hrs.2 _ hq).1
  rwa [BarFix.at_off] at this

/-- The job's vtable holds the trampoline. -/
theorem vtable_word (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) :
    VtableSlotAt m0.dmem (addrOf gPowersVtableLabel) vtableCall (Kraken.label! gPowersTrampoline) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := hpre
  exact hv (gPowersVtableLabel, gPowersTrampoline) List.mem_cons_self

/-- **The trampoline's constant is in its place**, one of the start's read-only regions. -/
theorem constOff (h : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) : ConstOff S σ T pool wp cell sc
    a.taken m0 := by
  have hr : (addrOf gPowersConst, 16) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  intro q hq
  obtain ⟨h1, -, h3⟩ := region_off h (List.mem_append_right _ hr) hq
  exact ⟨h1, h3, back_scratch h hr hq, back_free h hr hq, back_taken h hr hq⟩

/-- **`g_powers`' dispatch with its job**, from the store that opens it (259), from the build's entry facts. -/
theorem d1_job (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hT : 2 ≤ T) (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) :
    AtJob rt σ' T wp cell sc (rspOf m0) Sd base n o (d1View k pool wp (rspOf m0) T Sd σ'.thr o.data) ∧
    Eventually (step1 Host.exe) (Out k rt σ' T pool wp sc (rspOf m0) Sd base n o.data.dmem
      (d1View k pool wp (rspOf m0) T Sd σ'.thr o.data)) o := by
  have hv : (gPowersVtableLabel, gPowersTrampoline) ∈ buildJobVtables := List.mem_cons_self
  have hvm : (addrOf gPowersVtableLabel, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables :=
    List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)
  have hconst := constOff hpre
  have E := hpre.entryOk hv
  have ed := entryM_dmem m0
  have hsc : ∀ q, _ := fun q ↦ entry_scratch hpre (q := q)
  have hoff : ∀ q, InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q → _ := fun q hq ↦
    region_off hpre (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hvm))) hq
  have hvf : ∀ q, InRange (addrOf gPowersVtableLabel) (vtableCall + 8) q → _ := fun q hq ↦ vtable_free hpre (jobVtable_mem hv) hq
  unfold ConstOff at hconst
  generalize entryM m0 = mE at E ed hsc hoff hconst
  obtain ⟨c1, c2, c3, c4⟩ := const_facts hpre
  have h1 := hpre.rtPre.1.1
  have h2 := hpre.frame.2.1
  have h3 := hpre.2.1
  have h4 := vtable_word hpre
  clear hpre hv hvm
  exact d1_coreB hp hpT hd h40 hSd hbud hT E ed h1 h2 h3 hsc (fun q hq ↦ ⟨(hoff q hq).1, hvf q hq⟩) h4
    (fun q hq ↦ ⟨hconst q hq, c1 q hq, c2 q hq⟩) c3 c4 h

/-- **`g_powers`' dispatch**, from the store that opens it (259) to the locks' release (292), from the build's entry facts. -/
theorem d1_dispatch (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (hpre : BuildPreAt .none rt₀ S σ T pool wp cell tb sc proveBuildLoc a m0) {Sd : Nat}
    (hd : DrainSpecMachine rt Sd cell sc.off) (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hT : 2 ≤ T) (h : AtOpen k rt σ T pool wp cell sc a m0 σ' base n o) :
    Eventually (step1 Host.exe) (Out k rt σ' T pool wp sc (rspOf m0) Sd base n o.data.dmem
      (d1View k pool wp (rspOf m0) T Sd σ'.thr o.data)) o :=
  (d1_job hp hpT hpre hd h40 hSd hbud hT h).2

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D1.d1_dispatch

end ProverAsm.Layout.X64.Build.D1
