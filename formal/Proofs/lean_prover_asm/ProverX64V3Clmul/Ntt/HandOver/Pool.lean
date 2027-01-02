module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Contract.Commit.SinkPlace
public import ProverAsm.Runtime.BarFix
public import ProverX64V3Clmul.Ntt.HandOver.Call
public import ProverX64V3Clmul.Ntt.HandOver.Ends
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `hand_over`'s closure on the pool

`hoTrampOk`: the premises `TrampOk` of `codeSteps_of_sink` for `hand_over`'s closure, its walks under `RunStepIn`. A
claim has one segment of its own before each call of the sink and one after the last call:

- before the first call: the pushes, then the head of the loop to the call (`entry_walk`, `to_sink`);
- between two calls: from the return to the head, then to the call (`ret_walk`, `to_sink`);
- after the last call: from the return to the loop's exit, then the pops and the return (`ret_walk`, `exit_walk`).

A claim writes only its stack and reads its stack and the job's regions. So it leaves nothing for the end (`Left`).

- `HoAt`: what the dispatch gives, on the memory at its entry. `HoGlob`: what stays between any two moves: the job's
  regions, the workers' scratches at rest, no byte freed, and where the runtime's memory and its blocks come from.
- `HoOwn`, `HoFrm`, `HoFin`: the claim's states.

- `HoSinkRep`: what the sink's contract gives of its representation (`HoSinkRep.of_code`). `JobPlace` is where the
  sink's bytes are at the entry. So `hoTrampOk` has no premise on a state of the dispatch.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0 (code)

@[expose] public section

/-- The closure's frame, `32` bytes below RSP at the entry `m0`. -/
def hoF (m0 : MachineData) : BitVec 64 := rspOf m0 - 32#64

/-- Block `i`'s rows. -/
def HoArgs.rowAddr (x : HoArgs) (i : Nat) : BitVec 64 := x.w + BitVec.ofNat 64 (8 * (i * (x.numNtts * 2 ^ x.lr)))

/-- The loop's context of claim `c`, entered at `m0`. The lemmas of `Own` read of it the job, the claim's end, the site
and the frame. -/
def hoCtx (D : Disp) (x : HoArgs) (c : Claim) (m0 : MachineData) : Ctx :=
  { toHoArgs := x, L := site, c := c, σ0 := D.σ, lines := D.lines, m0 := m0, F := hoF m0, Stk := fun _ ↦ False,
    mf := m0.dmem, r0 := reg m0 }

/-- The claim's entry: the arguments, and its stack. -/
structure HoPre (D : Disp) (x : HoArgs) (c : Claim) (m0 : MachineData) : Prop where
  rdi : reg m0 .rdi = x.env
  lo : (reg m0 .rsi).toNat = c.start
  hi : (reg m0 .rdx).toNat = c.stop
  room : D.S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64
  align : (rspOf m0).toNat % 16 = 8
  stk : rspOf m0 = D.stk c.worker

/-- The loop's registers with the next task `i`. -/
structure HoRegs (x : HoArgs) (c : Claim) (m0 : MachineData) (i : Nat) (d : MachineData) : Prop where
  hi : reg d .rbx = BitVec.ofNat 64 c.stop
  lo : reg d .r14 = BitVec.ofNat 64 i
  re : reg d .r15 = x.e
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg d r = reg m0 r

/-- The return address of the claim is in place. -/
def HoRet (m0 : MachineData) (M : DataMem) : Prop :=
  ∀ j < 8, M.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)

/-- **The claim at its own segment before block `i`**: at the closure's entry, or after the return of the call for block
`i - 1`. -/
def HoOwn (D : Disp) (x : HoArgs) [Host] (k : Nat) (c : Claim) (m0 : MachineData) (i : Nat) (st : MachineState) :
    Prop :=
  HoPre D x c m0 ∧ HoRet m0 st.data.dmem ∧ st.data.df = false ∧
    ((i = c.start ∧ st.pc = D.job.entry ∧ ∀ r, reg st.data r = reg m0 r) ∨
      (c.start < i ∧ st.pc = Host.addrOf (k + 30) ∧ rspOf st.data = hoF m0 + 8#64 ∧ HoRegs x c m0 i st.data ∧
        PushedAt (hoF m0) (reg m0) st.data.dmem))

/-- **What the claim needs while the call for block `i`, entered at `m1`, runs**: its frame, and at the entry its
registers and the return address. -/
structure HoFrm (D : Disp) (x : HoArgs) [Host] (k : Nat) (c : Claim) (m0 : MachineData) (i : Nat) (m1 : MachineData)
    (M : DataMem) : Prop where
  pre : HoPre D x c m0
  lo : c.start ≤ i
  hi : i < c.stop
  regs : HoRegs x c m0 (i + 1) m1
  rsp : rspOf m1 = hoF m0
  back : retOf m1 = Host.addrOf (k + 30)
  pushed : PushedAt (hoF m0) (reg m0) M
  ret : HoRet m0 M

/-- The claim has returned. -/
def HoFin (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg m0 r) ∧
    st.data.df = false

/-- **What holds between any two moves of the dispatch.** -/
structure HoGlob {Loc : Type} (D : Disp) (x : HoArgs) (P : SinkParts Loc) (M : DataMem) (γ : Ghost) : Prop where
  words : ∀ q, InRegions x.rs q → M.get? q = D.mem.get? q
  loc : ∀ q, D.Local q → (M.get? q).isSome
  rest : ∀ w < D.T, AtRest D.tbs D.off γ M w
  pool : PoolSince D γ M
  same : SameOutside D.mem M (SinkFoot D P)

/-- **The closure's own code between the sink's calls.** -/
def hoTramp {Loc : Type} (D : Disp) (x : HoArgs) [Host] (k : Nat) (P : SinkParts Loc) : SinkTramp Loc where
  np _ _ := 1
  ne _ := 1
  Own c m0 i _ _ st _ := HoOwn D x k c m0 i st
  Frm c m0 i m1 _ M _ := HoFrm D x k c m0 i m1 M
  Fin _ m0 _ st _ := HoFin m0 st
  RdO _ m0 _ _ _ q := scratchRet m0 D.S q ∨ InRegions x.rs q
  WrO _ m0 _ _ _ q := scratchRet m0 D.S q
  PrO _ _ _ _ _ _ := False
  PrF _ _ _ _ _ := False
  PrE _ _ _ := False
  Ent _ m0 i _ := { m0 with regs := (m0.regs.set64 .rsp (hoF m0)).set64 .rdx (x.rowAddr i) }
  Glob M γ _ := HoGlob D x P M γ
  Keep _ _ _ := False
  Left _ _ _ _ := True

/-- **What the dispatch of the job gives**: the pool's facts at the entry, the closure's place, the job's arguments, its
regions, and the rows that the sink's calls are handed. -/
structure HoAt [Host] {Loc : Type} (D : Disp) (x : HoArgs) (k : Nat) (P : SinkParts Loc) (Bad : BitVec 64 → Prop) :
    Prop where
  entryOk : LocalJob.EntryOk D
  bar : BarFix D
  chunk : x.chunk ≠ 0
  code : NativeRustcX64.Placed code k
  entry : D.job.entry = Host.addrOf (k + 0)
  data : D.job.data = x.env
  tasks : D.job.tasks = x.held / 2 ^ x.lr
  sink : P.sink = x.s
  stack : P.S + 32 ≤ D.S
  num : x.Num
  nw : ∀ r ∈ x.rs, NoWrap r.1 r.2
  words : x.Words D.mem
  rs : ∀ q, InRegions x.rs q → ¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
    GotApart q 1 ∧ ¬ P.J q ∧ ¬ P.j.Fresh q
  first : P.first = x.firstRow
  lr : P.k = x.lr
  rows : ∀ i < D.job.tasks, (P.blk (P.first + i * 2 ^ P.k)).length = x.chunk ∧
    KsAt D.mem (x.rowAddr i) (P.blk (P.first + i * 2 ^ P.k))
  room : ∀ w < D.T, D.S ≤ (D.stk w).toNat ∧ (D.stk w).toNat + 8 ≤ 2 ^ 64
  bad : ∀ q, D.Stacks q → ¬ Bad q
  got : ∀ q, P.J q → GotApart q 1
  heap : ∀ b ∈ P.H D.mem, ∀ q, InRange b.1 b.2 q → ¬ InRegions x.rs q

/-- What the sink's contract gives of its representation. -/
structure HoSinkRep [Host] {Loc : Type} (D : Disp) (P : SinkParts Loc) : Prop where
  ghost : ∀ M γ s, P.Rep M γ s → GhostOk D.rt D.T γ M
  reads : HeapReads P.J P.H
  heap : ∀ M γ s, P.Rep M γ s → ∀ b ∈ P.H M, b ∈ P.H D.mem ∨ ∀ q, InRange b.1 b.2 q → P.j.Fresh q

end

public section

/-! ## The claim's stack -/

section
variable {D : Disp} {x : HoArgs} {c : Claim} {m0 m1 : MachineData} {q : BitVec 64}

theorem HoPre.toNat_F (h : HoPre D x c m0) (hS : 32 ≤ D.S) : (hoF m0).toNat = (rspOf m0).toNat - 32 := by
  have h1 := h.room.1
  unfold hoF
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

theorem hoF_add (m0 : MachineData) : rspOf m0 = hoF m0 + 32#64 := by
  unfold hoF
  rw [BitVec.sub_add_cancel]

/-- The claim's stack, as an interval. -/
theorem HoPre.stk_iff (h : HoPre D x c m0) :
    scratchRet m0 D.S q ↔ (rspOf m0).toNat - D.S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff' h.room.1 h.room.2

/-- The frame is on the claim's stack. -/
theorem HoPre.frame (h : HoPre D x c m0) (hS : 32 ≤ D.S) {i : Nat} (hi : i < 40) :
    scratchRet m0 D.S (hoF m0 + BitVec.ofNat 64 i) := by
  have h1 := h.room.1; have h2 := h.room.2; have h3 := h.toNat_F hS
  rw [h.stk_iff, toNat_add_ofNat _ _ (by omega)]
  omega

theorem HoPre.ret_stack (h : HoPre D x c m0) {j : Nat} (hj : j < 8) :
    scratchRet m0 D.S (rspOf m0 + BitVec.ofNat 64 j) := by
  have h1 := h.room.1; have h2 := h.room.2
  rw [h.stk_iff, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A stack of the sink's call is on the claim's stack, below the frame's byte `8`. -/
theorem sink_stack {S S' : Nat} (h1 : S ≤ (rspOf m0).toNat) (h2 : (rspOf m0).toNat + 8 ≤ 2 ^ 64) (hS : S' + 32 ≤ S)
    (hr : rspOf m1 = hoF m0) (hq : scratchRet m1 S' q) : scratchRet m0 S q ∧ q.toNat < (hoF m0).toNat + 8 := by
  have h3 : (hoF m0).toNat = (rspOf m0).toNat - 32 := by
    unfold hoF
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m0).isLt
    omega
  rw [scratchRet_iff' (by rw [hr]; omega) (by rw [hr]; omega), hr] at hq
  rw [scratchRet_iff' h1 h2]
  omega

theorem HoPre.sink (h : HoPre D x c m0) {S : Nat} (hS : S + 32 ≤ D.S) (hr : rspOf m1 = hoF m0)
    (hq : scratchRet m1 S q) : scratchRet m0 D.S q ∧ q.toNat < (hoF m0).toNat + 8 :=
  sink_stack h.room.1 h.room.2 hS hr hq

/-- The bytes that the claim keeps in its frame: the pushed registers and the return address. -/
theorem HoPre.top (h : HoPre D x c m0) (hS : 32 ≤ D.S) {M M' : DataMem} (hp : PushedAt (hoF m0) (reg m0) M)
    (hr : HoRet m0 M) (he : ∀ q, scratchRet m0 D.S q → (hoF m0).toNat + 8 ≤ q.toNat → M'.get? q = M.get? q) :
    PushedAt (hoF m0) (reg m0) M' ∧ HoRet m0 M' := by
  have h1 := h.room.1; have h2 := h.room.2; have h3 := h.toNat_F hS
  refine ⟨hp.of_agree fun i h8 h32 ↦ he _ (h.frame hS (by omega)) (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    fun j hj ↦ (he _ ?_ ?_).trans (hr j hj)⟩
  · rw [h.stk_iff, toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [toNat_add_ofNat _ _ (by omega)]
    omega

end

theorem ksAt_of_agree {d d' : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs)
    (ha : ∀ i < 8 * xs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : KsAt d' a xs :=
  ⟨h.1, fun i hi ↦ by
    rw [ha i (by rwa [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hi)]
    exact h.2 i hi⟩

/-- Block `i`'s bytes are in the window. -/
theorem HoArgs.Num.row {x : HoArgs} (hn : x.Num) {i j : Nat} (hi : i < x.held / 2 ^ x.lr) (hj : j < 8 * x.chunk) :
    InRegions x.rs (x.rowAddr i + BitVec.ofNat 64 j) := by
  refine ⟨winRegion x.w x.numNtts x.held, by simp [HoArgs.rs], ?_⟩
  unfold HoArgs.rowAddr
  rw [Sym.addr_add]
  have hc : x.chunk = 2 ^ x.lr * x.numNtts := Nat.mul_comm _ _
  have h1 := HoArgs.rowIdx_lt (x := x) hn.dvd hi (y := 2 ^ x.lr * x.numNtts - 1) (by omega)
  exact inRange_add' (by show _ < 8 * (x.held * x.numNtts); omega)

/-! ## The state between two moves -/

section
variable [Host] {Loc : Type} {D : Disp} {x : HoArgs} {k : Nat} {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {Q : DataMem × (Claim → Loc) → Prop} {c c' : Claim} {m0 m1 : MachineData} {i e : Nat} {γ γ' : Ghost}
  {st : MachineState} {s s' : DataMem × (Claim → Loc)} {M M' : DataMem} {q : BitVec 64}

theorem HoAt.stk (o : HoAt D x k P Bad) (g : HoGlob D x P M γ) {w : Nat} (hw : w < D.T) (hq : D.Stk w q) :
    ¬ D.Fixed q ∧ Plain D M γ q := by
  have hs : D.Stacks q := .inl ⟨w, hw, hq⟩
  have hl : D.Local q := .inl hs
  obtain ⟨h1, h2, h3, h4⟩ := g.pool.plain (o.entryOk.loc_src hl) (o.entryOk.loc q hl).2
  exact ⟨fun h ↦ (o.entryOk.fix q h).1 hs, h1, h2, h3, fun h ↦ (o.entryOk.bar q h).1 hs, h4⟩

theorem HoAt.got_slot (o : HoAt D x k P Bad) (g : HoGlob D x P M γ) (hq : SinkGot q) :
    ¬ D.Local q ∧ D.Fixed q ∧ Plain D M γ q := by
  obtain ⟨l, hl, hin⟩ := hq
  have hs : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
  obtain ⟨e, hi⟩ := inRange_base hin
  have hn : ¬ GotApart q 1 := fun h ↦ h l hs.1 _ hi (by rw [e]; exact inRange_one.mpr rfl)
  have hf : D.Fixed q := .inr (.inr (.inr (.inr (.inr (.inl hn)))))
  have hm : (D.mem.get? q).isSome := by
    rw [← e]
    exact (o.entryOk.rt.2.2.1 l hs.1).1.1 _ hi
  obtain ⟨h1, h2, h3, h4⟩ := g.pool.plain (fun h ↦ (o.entryOk.fix q hf).2.1 (src_iff.1 h)) hm
  exact ⟨fun h ↦ hn (o.entryOk.loc q h).1.2.1, hf, h1, h2, h3, o.bar.got l hs.1 hs.2 q hin, h4⟩

/-- **A change of the bytes that each worker has for itself** keeps what holds between two moves. -/
theorem HoGlob.local_move (o : HoAt D x k P Bad) (g : HoGlob D x P M γ) (hG : GhostOk D.rt D.T γ M)
    (hl : ∀ q, ¬ D.Local q → M'.get? q = M.get? q) (hk : Kept M M') : HoGlob D x P M' γ ∧ GhostOk D.rt D.T γ M' := by
  have E := o.entryOk
  have hG' : GhostOk D.rt D.T γ M' := LocalJob.ghostOk_congr hG
    (fun q hq ↦ hl q fun h ↦ E.loc_src h (g.pool.since.own q hq)) hk
    fun l h i hi ↦ hl _ fun h' ↦ (E.loc _ h').1.2.1 l h i hi (inRange_one.mpr rfl)
  refine ⟨⟨fun q hq ↦ (hl q (o.rs q hq).1).trans (g.words q hq), fun q hq ↦ hk q (g.loc q hq), fun w hw ↦ ?_,
    g.pool.view fun q ↦ ?_, fun q hq ↦ (hl q fun h ↦ hq (.inl h)).trans (g.same q hq)⟩, hG'⟩
  · obtain ⟨line, h1, h2⟩ := g.rest w hw
    exact ⟨line, LocalJob.scratchAt_congr h1 (fun q hq ↦ hl q (E.cell_loc hw hq))
      (LocalJob.mapped_line (γ := γ) (w := w) h2 fun b hb ↦ (hG'.1.2.1.2.2 b (hG'.2.1 w hw b hb)).1), h2⟩
  · by_cases h : D.Local q
    · rw [g.loc q h, hk q (g.loc q h)]
    · rw [hl q h]

/-- **A change on the claim's own stack** is a step of its worker. -/
theorem HoGlob.own_move (o : HoAt D x k P Bad) (g : HoGlob D x P M γ) (hG : GhostOk D.rt D.T γ M)
    (hcl : ClaimOf D.T D.job.tasks c) (hrsp : rspOf m0 = D.stk c.worker)
    (hs : SameOutside M M' (scratchRet m0 D.S)) (hk : Kept M M') :
    HoGlob D x P M' γ ∧ GhostOk D.rt D.T γ M' ∧ GhostStep c.worker γ γ M M' := by
  obtain ⟨h1, h2⟩ := g.local_move o hG (fun q hq ↦ hs q fun h ↦ hq (LocalJob.scratch_local hrsp hcl h)) hk
  exact ⟨h1, h2, fun q _ h ↦ hk q h, fun _ _ ↦ rfl, fun b hb ↦ .inl hb, fun q hq ↦ .inl hq,
    fun b hb hn ↦ absurd hb hn, fun b hb ↦ .inl hb, fun q hq ↦ .inl hq, rfl, rfl⟩

/-- The heap's blocks are off the job's regions. -/
theorem HoAt.heap_rs (o : HoAt D x k P Bad) (r : HoSinkRep D P) (hR : P.Rep M γ s) {b : BitVec 64 × Nat}
    (hb : b ∈ P.H M) (hq : InRange b.1 b.2 q) : ¬ InRegions x.rs q := fun h ↦
  (r.heap M γ s hR b hb).elim (fun hb ↦ o.heap b hb q hq h) fun hf ↦ (o.rs q h).2.2.2.2.2.2 (hf q hq)

theorem HoAt.job_rs (o : HoAt D x k P Bad) (r : HoSinkRep D P) (hR : P.Rep M γ s) (hq : InRegions x.rs q) :
    ¬ JobByte P.J P.H M q := by
  rintro (h | ⟨b, hb, hin⟩)
  · exact (o.rs q hq).2.2.2.2.2.1 h
  · exact o.heap_rs r hR hb hin hq

/-! ## The walks -/

/-- The bytes of the own segments. -/
theorem HoAt.own (o : HoAt D x k P Bad) (hp : HoPre D x c m0) :
    (hoCtx D x c m0).Own (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S) := by
  have hS : 32 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) o.stack
  refine ⟨fun q hq i hi ↦ ?_, fun i hi ↦ hp.frame hS hi⟩
  rw [regionsH_eq] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact .inl (hp.frame hS hi)
  · exact .inr (inRegions_of_tail ⟨q, (regionsH_tail q hq).1, inRange_add' hi⟩)

/-- The site's facts name no stop, and no cause of a refused request. -/
theorem HoAt.because (h : HoAt D x k P Bad) (short : Prop) (stop : MachineState → Prop) : @HoAt (Host.because short) Loc { D with stop } x k P Bad := by
  have a := h.entryOk.toStop stop
  have b := h.bar.toStop stop
  because_of h at short

theorem HoSinkRep.because (h : HoSinkRep D P) (short : Prop) (stop : MachineState → Prop) : @HoSinkRep (Host.because short) Loc { D with stop } P := by
  because_of h at short

/-- **The sink's contract gives `HoSinkRep`.** -/
theorem HoSinkRep.of_code {n : Nat} {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
    {Pre : DataMem → Prop} {Same : DataMem → DataMem → Prop}
    {Base : BitVec 64 × Nat → Prop} {H0 : List (BitVec 64 × Nat)}
    {StpS : MachineState → Prop}
    (h : SinkCodeStepsOnceTo StpS Bad Base H0 Host.exe D.rt P.S P.sink P.j P.J P.H D.T n P.first P.k P.blk P.L P.W steps
      P.bsteps l0 P.Op Pre Same P.Rep P.Bl P.Rd P.Wr P.Priv P.segs P.At) (hr : HeapReads P.J P.H) : HoSinkRep D P :=
  ⟨h.ghost, hr, fun M γ s hR b hb ↦ (h.heap M D.mem γ s hR b hb).imp_right (·.2)⟩

variable (J : JobPlace D P)
include J

/-- Where the job's bytes are in a state of the dispatch. -/
theorem ho_byte (o : HoAt D x k P Bad) (r : HoSinkRep D P) (hR : poolRep D P (hoTramp D x k P) Q M γ s)
    (hq : JobByte P.J P.H M q) : (¬ D.Local q ∧ Plain D M γ q) ∧
      (∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ ((P.J q → ¬ P.Ro q) → ¬ D.Fixed q) :=
  J.byte o.entryOk (show HoGlob D x P M γ from hR.2.2.2).pool (r.ghost _ _ _ hR.1) (r.heap M γ s hR.1) hR.2.1 hq

/-- **From the loop's head to the sink's call for block `i`**, the state `d` at the head reached from `st` by changes of
the claim's stack. -/
theorem ho_call (o : HoAt D x k P Bad) (r : HoSinkRep D P) (hcl : ClaimOf D.T D.job.tasks c)
    (hrsp : rspOf m0 = D.stk c.worker) (hR : poolRep D P (hoTramp D x k P) Q st.data.dmem γ s) (hp : HoPre D x c m0)
    (hlo : c.start ≤ i) (hi : i < c.stop) {d : MachineState} (hpc : d.pc = Host.addrOf (k + 32))
    (hsp : reg d.data .rsp = hoF m0 + 8#64) (hrg : HoRegs x c m0 i d.data) (hdf : d.data.df = false)
    (hpush : PushedAt (hoF m0) (reg m0) d.data.dmem) (hret : HoRet m0 d.data.dmem)
    (hsame : SameOutside st.data.dmem d.data.dmem (scratchRet m0 D.S)) (hkept : Kept st.data.dmem d.data.dmem) :
    Eventually (RunStepIn Host.exe D.rt.loose (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S))
      (fun st₁ ↦ D.stop st₁ ∨ OwnNext D P (hoTramp D x k P) Bad c m0 i e γ st s (fun _ ↦ False) none st₁) d := by
  have hS : 32 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) o.stack
  have h1 := hp.room.1; have h2 := hp.room.2; have h3 := hp.toNat_F hS
  have E := o.entryOk
  have hG := r.ghost _ _ _ hR.1
  have g : HoGlob D x P st.data.dmem γ := hR.2.2.2
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq ↦ LocalJob.scratch_local hrsp hcl hq
  obtain ⟨gd, -, -⟩ := g.own_move o hG hcl hrsp hsame hkept
  have ht : i < x.held / 2 ^ x.lr := by have := hcl.2.1; rw [o.tasks] at this; omega
  have hF : (hoF m0).toNat + 40 ≤ 2 ^ 64 := by omega
  have hw : x.Words d.data.dmem := o.words.of_agree gd.words
  have hrm : ∀ q ∈ x.rs, Mapped d.data.dmem q.1 q.2 := fun q hq j hj ↦ by
    have hin : InRegions x.rs (q.1 + BitVec.ofNat 64 j) := ⟨q, hq, inRange_add' hj⟩
    rw [gd.words _ hin]
    exact (o.rs _ hin).2.1
  have hfm : Mapped d.data.dmem (hoF m0) 40 := fun j hj ↦ gd.loc _ (hloc _ (hp.frame hS hj))
  have hwf : ((hoCtx D x c m0).headEnv k d.data).WFRo := (hoCtx D x c m0).headEnv_wfRo (by decide : 0 < 40) hfm hF hrm
    o.nw fun j hj h ↦ (o.rs _ (inRegions_of_tail h)).1 (hloc _ (hp.frame hS hj))
  have hlift : ∀ s P, step1Acc (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S) Host.exe s P →
      Eventually (RunStepIn Host.exe D.rt.loose (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S)) P s :=
    fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))
  refine (to_sink (x := hoCtx D x c m0) (t := i) hlift hoCode o.code (o.own hp) o.num hF hfm hw hwf ht hrg.lo hsp hrg.re
    hpc).monoR fun d' h' ↦ ?_
  rcases h' with ⟨hc0, -⟩ | ⟨hc0, h'⟩
  · exact absurd hc0 o.chunk
  obtain ⟨hpc', hback, ha⟩ := h'.regs o.num (by decide : 8 ≤ 40) hF hw hwf ht hrg.lo
  obtain ⟨m1, pc'⟩ := d'
  change pc' = x.s.entry at hpc'
  subst hpc'
  have ha : AtSink (hoCtx D x c m0) i d.data m1 := ha
  -- memory from the segment's start
  have hF8 : ∀ q, InRange (hoF m0) 8 q → scratchRet m0 D.S q ∧ q.toNat < (hoF m0).toNat + 8 := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    rw [hp.stk_iff]
    omega
  have hsame1 : SameOutside st.data.dmem m1.dmem (scratchRet m0 D.S) := fun q hq ↦
    (ha.same q fun h ↦ hq (hF8 q h).1).trans (hsame q hq)
  have hkept1 : Kept st.data.dmem m1.dmem := fun q hq ↦ ha.kept q (hkept q hq)
  obtain ⟨g1, hG1, hgs⟩ := g.own_move o hG hcl hrsp hsame1 hkept1
  obtain ⟨hpush1, hret1⟩ := hp.top hS hpush hret (M' := m1.dmem) fun q _ h8 ↦ ha.same q fun h ↦ by
    have := (hF8 q h).2
    omega
  have hsp1 : rspOf m1 = hoF m0 := ha.rsp
  have hrows := o.rows i (by rw [o.tasks]; exact ht)
  have hrdx : reg m1 .rdx = x.rowAddr i := ha.rdx
  -- the job's bytes
  have hjobL : ∀ q, JobByte P.J P.H st.data.dmem q → ¬ D.Local q := fun q hq ↦ (ho_byte J o r hR hq).1.1
  have hjs : ∀ q, JobByte P.J P.H st.data.dmem q → m1.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hsame1 q fun h ↦ hjobL q hq (hloc q h)
  have hH : P.H m1.dmem = P.H st.data.dmem := (jobByte_same r.reads hjs).1
  have hstk : ∀ q, scratchRet m1 P.S q → D.Local q := fun q hq ↦ hloc q (hp.sink o.stack hsp1 hq).1
  have hrow : ∀ j < 8 * (P.blk (P.first + i * 2 ^ P.k)).length, InRegions x.rs (x.rowAddr i + BitVec.ofNat 64 j) :=
    fun j hj ↦ o.num.row ht (by rw [← hrows.1]; exact hj)
  have hks : KsAt m1.dmem (x.rowAddr i) (P.blk (P.first + i * 2 ^ P.k)) :=
    ksAt_of_agree hrows.2 fun j hj ↦ g1.words _ (hrow j hj)
  have hpos : 0 < 8 * (P.blk (P.first + i * 2 ^ P.k)).length := by
    rw [hrows.1]
    have := Nat.pos_of_ne_zero hc0
    have e1 : (hoCtx D x c m0).chunk = x.chunk := rfl
    omega
  have hst1 : ∀ j < P.S + 8, scratchRet m1 P.S (rspOf m1 - BitVec.ofNat 64 P.S + BitVec.ofNat 64 j) := fun j hj ↦
    inRange_add' hj
  have hsS := o.stack
  have hcall : SinkCallAt D.rt P.S P.sink P.J P.H γ.rt (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m1 := by
    refine ⟨⟨⟨by rw [hsp1]; omega, by rw [hsp1]; omega, fun j hj ↦ g1.loc _ (hstk _ (hst1 j hj))⟩, hG1.1.1, hG1.1.2.1,
        fun q hq ho ↦ E.loc_src (hstk q hq) (g1.pool.since.own q ho), hG1.1.2.2,
        fun l hl j hj hq ↦ (E.loc _ (hstk _ hq)).1.2.1 l hl j hj (inRange_one.mpr rfl)⟩,
      ?_, ?_, ?_, ?_, ha.df.trans hdf, by rw [hsp1]; have := hp.align; omega,
      fun q hq hj ↦ hjobL q (.inl hj) (hstk q hq), fun q hj ↦ ⟨(ho_byte J o r hR (.inl hj)).1.2.2.1, o.got q hj⟩,
      fun b hb ↦ (hR.2.1 b (hH ▸ hb)).1, ?_, ?_, ?_, ?_, ?_, fun b hb q hq h ↦
        hjobL q (.inr ⟨b, hH ▸ hb, hq⟩) (hstk q h)⟩
    · rw [o.sink]; exact ha.rdi
    · rw [show reg m1 .rsi = BitVec.ofNat 64 (x.first i) from ha.rsi, BitVec.toNat_ofNat, o.first, o.lr]
      have := o.num.mul_lt_held ht
      have := o.num.fh
      exact Nat.mod_eq_of_lt (by unfold HoArgs.first; omega)
    · rw [show reg m1 .rcx = BitVec.ofNat 64 x.chunk from ha.rcx, BitVec.toNat_ofNat, hrows.1]
      exact Nat.mod_eq_of_lt o.num.chunk
    · rw [hrdx]; exact hks
    · rw [hrdx]
      refine ⟨hks.1, apart_of_ne hks.1 hpos (by omega) fun j hj j' hj' he ↦ ?_⟩
      exact (o.rs _ (hrow j hj)).1 (he ▸ hstk _ (hst1 j' hj'))
    · rw [hrdx]
      exact fun j hj ho ↦ (o.rs _ (hrow j hj)).2.2.1 (g1.pool.since.own _ ho)
    · rw [hrdx]
      intro l hl j hj hin
      obtain ⟨e1, hb⟩ := inRange_base hin
      exact (o.rs _ (hrow _ hb)).2.2.2.2.1 l hl j hj (inRange_one.mpr e1.symm)
    · rw [hrdx]
      exact fun j hj ↦ (o.rs _ (hrow j hj)).2.2.2.2.2.1
    · unfold RowsOffHeap
      rw [hrdx, hH]
      exact fun j hj b hb hin ↦ o.heap_rs r hR.1 hb hin (hrow j hj)
  refine .inr ?_
  unfold OwnNext
  have hN : nextPos (hoTramp D x k P).np (hoTramp D x k P).ne (fun c i ↦ (P.segs c i).length) c (.own i e) =
      some (.call i 0) := by
    show (if i < c.stop then (if e + 1 < 1 then some (SinkPos.own i (e + 1)) else some (.call i 0))
      else if e + 1 < 1 then some (.own i (e + 1)) else none) = _
    rw [ite_eq_left hi, ite_eq_right (by omega)]
  rw [hN]
  have hent : EntOk (hoTramp D x k P) c m0 i γ m1 := by
    refine ⟨hsp1.trans ?_, hrdx.trans ?_⟩
    · show _ = ((m0.regs.set64 .rsp (hoF m0)).set64 .rdx (x.rowAddr i)).get64 .rsp
      rw [get64_set64_ne _ _ (by decide), get64_set64_self]
    · show _ = ((m0.regs.set64 .rsp (hoF m0)).set64 .rdx (x.rowAddr i)).get64 .rdx
      rw [get64_set64_self]
  have hfr : RtFresh P.j γ.rt m1.dmem := fun q hq ↦ by
    refine (J.fresh g.pool).1 q (hq.imp_right (Or.imp_left fun h ↦ ?_))
    cases e1 : st.data.dmem.get? q with
    | none => rfl
    | some v =>
      have h' := hkept1 q (by rw [e1]; rfl)
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at h'
      cases h'
  have hfrm : HoFrm D x k c m0 i m1 m1.dmem :=
    { pre := hp
      lo := hlo
      hi := hi
      regs := ⟨(ha.regs .rbx (by simp [hoCtx, site])).trans hrg.hi, ha.rc, ha.re, fun r hr ↦ (ha.regs r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp)).trans (hrg.regs r hr)⟩
      rsp := hsp1
      back := hback
      pushed := hpush1
      ret := hret1 }
  have hnext : ∃ m2, (⟨m1, x.s.entry⟩ : MachineState) = ⟨m2, P.sink.entry⟩ ∧
      EntOk (hoTramp D x k P) c m0 i γ m2 ∧
      SinkCallAt D.rt P.S P.sink P.J P.H γ.rt (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m2 ∧
      RtFresh P.j γ.rt m2.dmem ∧ (∀ q, scratchRet m2 P.S q → ¬ Bad q) ∧
      (hoTramp D x k P).Frm c m0 i m2 γ m2.dmem s :=
    ⟨m1, by rw [o.sink], hent, hcall, hfr,
      fun q hq ↦ o.bad q (.inl ⟨_, hcl.2.2, LocalJob.scratch_stk hrsp (hp.sink o.stack hsp1 hq).1⟩), hfrm⟩
  exact ⟨rfl, γ, hgs, fun _ h ↦ h, fun _ h ↦ h.elim, fun w hw _ _ ↦ g1.rest w hw, hG1, g1,
    fun q hq ↦ hsame1 q fun h ↦ hq (.inl h), hnext⟩

/-- **The own segments.** -/
theorem ho_walk (o : HoAt D x k P Bad) (r : HoSinkRep D P) (hcl : ClaimOf D.T D.job.tasks c)
    (hrsp : rspOf m0 = D.stk c.worker) (hlo : c.start ≤ i) (hhi : i ≤ c.stop)
    (hR : poolRep D P (hoTramp D x k P) Q st.data.dmem γ s) (hO : HoOwn D x k c m0 i st) :
    Eventually (RunStepIn Host.exe D.rt.loose (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S))
      (fun st₁ ↦ D.stop st₁ ∨ OwnNext D P (hoTramp D x k P) Bad c m0 i e γ st s (fun _ ↦ False) none st₁) st := by
  have hS : 32 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) o.stack
  obtain ⟨hp, hret, hdf, hO⟩ := hO
  have h1 := hp.room.1; have h2 := hp.room.2; have h3 := hp.toNat_F hS
  have hG := r.ghost _ _ _ hR.1
  have g : HoGlob D x P st.data.dmem γ := hR.2.2.2
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq ↦ LocalJob.scratch_local hrsp hcl hq
  have hF : (hoF m0).toNat + 40 ≤ 2 ^ 64 := by omega
  have hfm : Mapped st.data.dmem (hoF m0) 40 := fun j hj ↦ g.loc _ (hloc _ (hp.frame hS hj))
  have hw : x.Words st.data.dmem := o.words.of_agree g.words
  have hlift : ∀ s P, step1Acc (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S) Host.exe s P →
      Eventually (RunStepIn Host.exe D.rt.loose (fun q ↦ scratchRet m0 D.S q ∨ InRegions x.rs q) (scratchRet m0 D.S)) P s :=
    fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))
  rcases hO with ⟨rfl, hpc, hregs⟩ | ⟨hgt, hpc, hsp, hrg, hpush⟩
  · -- the closure's entry
    have hmem : (x.env, 8) ∈ x.rs := List.mem_cons_self
    have hen : ∀ j < 8, InRegions x.rs (x.env + BitVec.ofNat 64 j) := fun j hj ↦ ⟨_, hmem, inRange_add' hj⟩
    obtain ⟨md, pc⟩ := st
    change pc = _ at hpc
    rw [o.entry] at hpc
    subst hpc
    have hregs : ∀ r, reg md r = reg m0 r := hregs
    have hE : reg md = reg m0 := funext hregs
    refine (entry_walk (F := hoF m0) (env := x.env) (e := x.e) hlift o.code ((hregs .rsp).trans (hoF_add m0)) hF hfm
      (fun j hj ↦ ?_) (o.nw _ hmem) (fun j hj hin ↦ ?_) ((hregs .rdi).trans hp.rdi) hw.1.1 ?_
      (fun j hj ↦ .inl (hp.frame hS hj)) (fun j hj ↦ .inr (hen j hj)) fun j hj ↦ hp.frame hS hj).bindR
      fun d ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ ↦ ?_
    · exact (congrArg Option.isSome (g.words _ (hen j hj))).trans (o.rs _ (hen j hj)).2.1
    · exact (o.rs _ ⟨(x.env, 8), hmem, hin⟩).1 (hloc _ (hp.frame hS hj))
    · rw [hregs, hregs, hp.lo, hp.hi]
      exact hcl.1
    rw [hE] at d7
    refine ho_call J o r hcl hrsp hR hp hlo hcl.1 d1 d2 ⟨?_, ?_, d5, fun r hr ↦ (d6 r hr).trans (hregs r)⟩
      (d10.trans hdf) d7 (fun j hj ↦ (d8 _ fun h ↦ ?_).trans (hret j hj)) (fun q hq ↦ d8 q fun h ↦ hq ?_) d9
    · rw [d4, hregs, ← hp.hi, ofNat_toNat']
    · rw [d3, hregs, ← hp.lo, ofNat_toNat']
    · obtain ⟨h4, h5⟩ := h
      rw [toNat_add_ofNat _ _ (by omega)] at h4 h5
      omega
    · obtain ⟨h4, h5⟩ := h
      rw [hp.stk_iff]
      omega
  · -- after the return of the sink's call
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    have hstop : c.stop < 2 ^ 64 := by
      have := hcl.2.1; rw [o.tasks] at this
      have := Nat.div_le_self x.held (2 ^ x.lr); have := o.num.fh; omega
    refine (ret_walk (x := hoCtx D x c m0) (t := t) hlift hoCode o.code (o.own hp) hF hfm hpc hsp hrg.hi hrg.lo hstop
      (by omega)).bindR fun d ⟨d1, d2, d3, d4, d5, d6⟩ ↦ ?_
    have hpush' : PushedAt (hoF m0) (reg m0) d.data.dmem := by rw [d1]; exact hpush
    have hret' : HoRet m0 d.data.dmem := by rw [d1]; exact hret
    have hrg' : HoRegs x c m0 (t + 1) d.data := ⟨(d3 .rbx (by simp [hoCtx, site])).trans hrg.hi, d4,
      (d3 .r15 (by simp [hoCtx, site])).trans hrg.re, fun r hr ↦ (d3 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp)).trans (hrg.regs r hr)⟩
    rcases d6 with ⟨hlast, d6⟩ | ⟨hmore, d6⟩
    · -- the closure's return
      have hlast : c.stop = t + 1 := hlast
      refine (exit_walk (m := m0) (F := hoF m0) hlift o.code (hoF_add m0) hF (by rw [d1]; exact hfm) d6 d2 hrg'.regs
        hpush' hret' (fun j hj ↦ .inl (hp.frame hS hj)) fun j hj ↦ hp.frame hS hj).monoR
        fun d' ⟨e1, e2, e3, e4, e5⟩ ↦ .inr ?_
      have hm : d'.data.dmem = st.data.dmem := e4.trans d1
      obtain ⟨g1, hG1, hgs⟩ := g.own_move o hG hcl hrsp (M' := d'.data.dmem) (fun q _ ↦ by rw [hm]) fun q hq ↦ by
        rw [hm]; exact hq
      unfold OwnNext
      have hN : nextPos (hoTramp D x k P).np (hoTramp D x k P).ne (fun c i ↦ (P.segs c i).length) c
          (.own (t + 1) e) = none := by
        show (if t + 1 < c.stop then (if e + 1 < 1 then some (SinkPos.own (t + 1) (e + 1)) else some (.call (t + 1) 0))
          else if e + 1 < 1 then some (.own (t + 1) (e + 1)) else none) = _
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hN]
      exact ⟨rfl, γ, hgs, fun _ h ↦ h, fun _ h ↦ h.elim, fun w hw _ _ ↦ g1.rest w hw, hG1, g1,
        fun q _ ↦ by rw [hm], (show HoFin m0 d' from ⟨e1, e2, e3, e5.trans (d5.trans hdf)⟩)⟩
    · have hmore : c.stop ≠ t + 1 := hmore
      exact ho_call J o r hcl hrsp hR hp hlo (by omega) d6 d2 hrg' (d5.trans hdf) hpush' hret'
        (fun q _ ↦ by rw [d1]) fun q hq ↦ by rw [d1]; exact hq

/-! ## The premises of `codeSteps_of_sink` -/

omit J in
/-- RSP and RDX of the call's record. -/
theorem ho_ent {l : List (BitVec 64 × Nat)} :
    rspOf ((hoTramp D x k P).Ent c m0 i l) = hoF m0 ∧ reg ((hoTramp D x k P).Ent c m0 i l) .rdx = x.rowAddr i := by
  constructor
  · show ((m0.regs.set64 .rsp (hoF m0)).set64 .rdx (x.rowAddr i)).get64 .rsp = hoF m0
    exact (get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
  · show ((m0.regs.set64 .rsp (hoF m0)).set64 .rdx (x.rowAddr i)).get64 .rdx = x.rowAddr i
    exact get64_set64_self _ _ _

/-- **`TrampOk` for `hand_over`'s closure.** -/
theorem hoTrampOk {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
    {Same : DataMem → DataMem → Prop} (o : HoAt D x k P Bad) (r : HoSinkRep D P)
    (hlen : ∀ c i, 0 < (P.segs c i).length) (hwords : ∀ d, AlignedWords (P.L d)) :
    TrampOk D P (hoTramp D x k P) Q Bad steps l0 Same (SinkEnd D P steps l0 Same) := by
  have hS : 32 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) o.stack
  have E := o.entryOk
  have glob : ∀ {M γ s}, poolRep D P (hoTramp D x k P) Q M γ s → HoGlob D x P M γ := fun h ↦ h.2.2.2
  have rsAt : ∀ {M γ s q}, poolRep D P (hoTramp D x k P) Q M γ s → InRegions x.rs q →
      (M.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ γ.gone q ∧ (∀ w < D.T, ¬ InWords (γ.tok w) q) ∧ ¬ D.Barred q ∧
        ¬ D.Local q ∧ ¬ P.j.Fresh q := fun hR hq ↦ by
    obtain ⟨h1, h2, h3, h4, -, -, h7⟩ := o.rs _ hq
    obtain ⟨a1, a2, a3, a4⟩ := (glob hR).pool.plain h3 h2
    exact ⟨a1, a2, a3, a4, h4, h1, h7⟩
  have rowRs : ∀ {c m0 i l q}, i < x.held / 2 ^ x.lr → RowAt P i ((hoTramp D x k P).Ent c m0 i l) q →
      InRegions x.rs q := fun {c m0 i l q} hi hq ↦ by
    have hq : InRange (reg ((hoTramp D x k P).Ent c m0 i l) .rdx) _ q := hq
    rw [ho_ent.2, (o.rows i (by rw [o.tasks]; exact hi)).1] at hq
    obtain ⟨e, h⟩ := inRange_base hq
    rw [← e]
    exact o.num.row hi h
  exact
    { np_pos := fun _ _ ↦ Nat.one_pos
      ne_pos := fun _ ↦ Nat.one_pos
      len_pos := hlen
      words := hwords
      reads := r.reads
      loc := fun M γ s q hR hq ↦ (glob hR).loc q hq
      job := fun M γ s q hR hq ↦ (ho_byte J o r hR hq).1
      fix := fun M γ s q hR hq ↦ (ho_byte J o r hR hq).2.2
      got := fun M γ s q hR hq ↦ o.got_slot (glob hR) hq
      stk := fun M γ s w q hR hw hq ↦ o.stk (glob hR) hw hq
      ent := fun c m0 i l q hcl hrsp hq ↦ by
        have hroom := o.room _ hcl.2.2
        rw [← hrsp] at hroom
        exact LocalJob.scratch_stk hrsp (sink_stack hroom.1 hroom.2 o.stack ho_ent.1 hq).1
      fresh := fun M γ s hR ↦ J.fresh (glob hR).pool
      rows := fun M γ s c m0 i m1 q hR hcl hF hE hq ↦ by
        have hF : HoFrm D x k c m0 i m1 M := hF
        have ht : i < x.held / 2 ^ x.lr := by have := hF.hi; have := hcl.2.1; rw [o.tasks] at this; omega
        have hq' : RowAt P i ((hoTramp D x k P).Ent c m0 i (γ.tok c.worker)) q := by
          unfold RowAt at hq ⊢
          rw [← hE.2]
          exact hq
        obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := rsAt hR (rowRs ht hq')
        exact ⟨a1, a2, a3, a5, a6, fun h ↦ absurd h a7⟩
      ownFoot := fun c m0 i e γ st s q hcl hrsp hR _ hq ↦ by
        rcases (show (scratchRet m0 D.S q ∨ InRegions x.rs q) ∨ scratchRet m0 D.S q from hq) with (hq | hq) | hq
        · obtain ⟨b1, b2, b3, b4, b5, -⟩ := o.stk (glob hR) hcl.2.2 (LocalJob.scratch_stk hrsp hq)
          exact ⟨b2, b3, b4, b5, fun _ ↦ .inl (LocalJob.scratch_stk hrsp hq), fun _ ↦ b1⟩
        · obtain ⟨a1, a2, a3, -, a5, a6, -⟩ := rsAt hR hq
          refine ⟨a1, a2, a3, a5, fun h ↦ absurd h a6, fun h ↦ absurd (LocalJob.scratch_local hrsp hcl h) a6⟩
        · obtain ⟨b1, b2, b3, b4, b5, -⟩ := o.stk (glob hR) hcl.2.2 (LocalJob.scratch_stk hrsp hq)
          exact ⟨b2, b3, b4, b5, fun _ ↦ .inl (LocalJob.scratch_stk hrsp hq), fun _ ↦ b1⟩
      ownJob := fun c m0 i e γ st s q hcl hR hO hq ↦ by
        have hO : HoOwn D x k c m0 i st := hO
        have hstk : scratchRet m0 D.S q → ¬ JobByte P.J P.H st.data.dmem q := fun hq hj ↦
          (ho_byte J o r hR hj).1.1 (LocalJob.scratch_local hO.1.stk hcl hq)
        rcases (show (scratchRet m0 D.S q ∨ InRegions x.rs q) ∨ scratchRet m0 D.S q from hq) with (hq | hq) | hq
        · exact hstk hq
        · exact o.job_rs r hR.1 hq
        · exact hstk hq
      ownFresh := fun c m0 i e γ st s q hcl _ hO hw hl _ ↦
        absurd (LocalJob.scratch_local (show HoOwn D x k c m0 i st from hO).1.stk hcl hw) hl
      excl := fun c c' m0 m0' i i' e e' γ st st' s q _ hcl _ _ hO _ hw hl ↦
        absurd (LocalJob.scratch_local (show HoOwn D x k c m0 i st from hO).1.stk hcl hw) hl
      need := fun c c' M γ s q hcl _ hR _ hn ↦ by
        rcases hn with ⟨-, m0, e, p, on, st, hp, hat, -, hq⟩ | hq
        swap
        · exact absurd hq fun h ↦ h.elim id fun h ↦ h.2.2
        have hcl' := hat.1
        cases p with
        | own i k => exact absurd hq fun h ↦ h
        | call i b =>
          have hb := sinkPoss_mem (Nat.le_of_lt hcl'.1) hp
          have ht : i < x.held / 2 ^ x.lr := by
            have := hb.2.1; have := hcl'.2.1; rw [o.tasks] at this; omega
          have hrs := rowRs ht ((show RowAt P i ((hoTramp D x k P).Ent c' m0 i (γ.tok c'.worker)) q ∨ False from
            hq).resolve_right id)
          obtain ⟨a1, a2, -, a4, -, a6, -⟩ := rsAt hR hrs
          exact ⟨a1, a2, a4 _ hcl.2.2, o.job_rs r hR.1 hrs, fun m0 i e st _ hO hw ↦
            a6 (LocalJob.scratch_local (show HoOwn D x k c m0 i st from hO).1.stk hcl hw)⟩
      start := fun c m0 γ s _ _ hpre hrsp _ _ _ _ ↦ by
        obtain ⟨p1, p2, p3, p4, p5, -, -, -, -, p6⟩ := hpre
        exact (show HoOwn D x k c m0 c.start ⟨m0, D.job.entry⟩ from
          ⟨⟨p1.trans o.data, p2, p3, ⟨p4.1, p4.2.1⟩, p5, hrsp⟩, fun _ _ ↦ rfl, p6, .inl ⟨rfl, rfl, fun _ ↦ rfl⟩⟩)
      walk := fun c m0 i e γ st s held Sh oR oW hcl hrsp hpos hR _ hO ↦
        (ho_walk (e := e) J o r hcl hrsp hpos.1
          (hpos.2.elim (fun h ↦ Nat.le_of_lt h.1) fun h ↦ Nat.le_of_eq h.1) hR hO).monoR
          fun _ h ↦ h.imp_right fun h ↦ .inl h
      back := fun c m0 i m1 γ st s _ _ _ _ _ _ hF hpc hsp hs hdf ↦ by
        have hF : HoFrm D x k c m0 i m1 st.data.dmem := hF
        have hsv : ∀ r, calleeSaved r = true → reg st.data r = reg m1 r := hs.1
        refine (show HoOwn D x k c m0 (i + 1) st from ⟨hF.pre, hF.ret, hdf, .inr ⟨Nat.lt_succ_of_le hF.lo,
          hpc.trans hF.back, by rw [hsp, hF.rsp], ⟨(hsv _ rfl).trans hF.regs.hi, (hsv _ rfl).trans hF.regs.lo,
            (hsv _ rfl).trans hF.regs.re, fun r hr ↦ (hsv r ?_).trans (hF.regs.regs r hr)⟩, hF.pushed⟩⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> rfl
      fin := fun c m0 γ st s hcl _ hR hF ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := (show HoFin m0 st from hF)
        exact ⟨⟨h1, h2, h3, h4, (glob hR).rest _ hcl.2.2⟩, trivial⟩
      pool := fun M M' γ s hR hv ↦ by
        have hsome := view_isSome hv fun q hq ↦ (glob hR).loc q hq
        obtain ⟨h1, h2⟩ := (glob hR).local_move o (r.ghost _ _ _ hR.1) (fun q hq ↦ (hv q).1 hq)
          fun q hq ↦ by rw [hsome]; exact hq
        exact ⟨h2, h1, fun w hw _ ↦ h1.rest w hw⟩
      frame := fun c m0 i m1 γ γ' M M' s s' hcl hrsp hR _ hF hRep _ hg htok hgone hhole hsame _ ↦ by
        have hF : HoFrm D x k c m0 i m1 M := hF
        have g := glob hR
        have hG' := r.ghost _ _ _ hRep
        have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq ↦ LocalJob.scratch_local hrsp hcl hq
        have hnn : ∀ {q}, (M.get? q).isSome → ¬ (M.get? q).isNone := fun h1 h2 ↦ by
          rw [Option.isNone_iff_eq_none] at h2
          rw [h2] at h1
          cases h1
        have hsrc : ∀ q, (γ.rt.own q ∨ (M.get? q).isNone ∨ InWords (γ.tok c.worker) q) → LocalJob.S0 D q := by
          rintro q (h | h | h)
          · exact g.pool.since.own q h
          · by_cases h0 : LocalJob.S0 D q
            · exact h0
            · cases e : D.mem.get? q with
              | none => exact .inr (.inl (by rw [e]; rfl))
              | some v => exact absurd h (hnn (g.pool.since.kept q h0 (by rw [e]; rfl)))
          · exact g.pool.tok _ hcl.2.2 q h
        have hkept : ∀ q, ¬ LocalJob.S0 D q → (M.get? q).isSome → (M'.get? q).isSome := fun q h0 hm ↦
          hg.1 q (fun h ↦ h0 (hsrc q (h.imp_right .inr))) hm
        have heq : ∀ q, ¬ LocalJob.S0 D q → (M.get? q).isSome → ¬ JobByte P.J P.H M q → ¬ scratchRet m1 P.S q →
            M'.get? q = M.get? q := fun q h0 hm hj hs ↦
          hsame q fun h ↦ h.elim hj fun h ↦ h.elim hs fun h ↦
            h.elim (fun h ↦ h0 (g.pool.since.own q h)) fun h ↦ hnn hm h
        have hfoot : ∀ q, (JobByte P.J P.H M q ∨ scratchRet m1 P.S q ∨ γ.rt.own q ∨ (M.get? q).isNone) →
            SinkFoot D P q := by
          rintro q ((h | ⟨b, hb, hin⟩) | h | h | h)
          · exact .inr (.inr (.inl h))
          · exact (r.heap M γ s hR.1 b hb).elim (fun hb ↦ .inr (.inr (.inr (.inr (.inl ⟨b, hb, hin⟩))))) fun hf ↦
              .inr (.inr (.inr (.inl (hf q hin))))
          · exact .inl (hloc q (hF.pre.sink o.stack hF.rsp h).1)
          · exact .inr (.inl (hsrc q (.inl h)))
          · exact .inr (.inl (hsrc q (.inr (.inl h))))
        have g' : HoGlob D x P M' γ' :=
          { words := fun q hq ↦ (heq q (o.rs q hq).2.2.1 (rsAt hR hq).1 (o.job_rs r hR.1 hq) fun h ↦
              (o.rs q hq).1 (hloc q (hF.pre.sink o.stack hF.rsp h).1)).trans (g.words q hq)
            loc := fun q hq ↦ hkept q (E.loc_src hq) (g.loc q hq)
            rest := fun w hw ↦ by
              obtain ⟨line, h1, h2⟩ := g.rest w hw
              have h2' : γ'.tok w = lineTok line := by rw [htok]; exact h2
              refine ⟨line, LocalJob.scratchAt_congr h1 (fun q hq ↦ heq q (E.cell_src hw hq)
                (g.pool.since.kept q (E.cell_src hw hq) (E.cell_mapped hw hq))
                (fun h ↦ (ho_byte J o r hR h).2.1 w hw hq) fun h ↦
                  E.cell_loc hw hq (hloc q (hF.pre.sink o.stack hF.rsp h).1)) ?_, h2'⟩
              exact LocalJob.mapped_line (γ := γ') (w := w) h2' fun b hb ↦
                (hG'.1.2.1.2.2 b (hG'.2.1 w hw b hb)).1
            pool := g.pool.step (r.ghost _ _ _ hR.1) hG' hcl.2.2 hg htok hgone hhole
            same := fun q hq ↦ (hsame q fun h ↦ hq (hfoot q h)).trans (g.same q hq) }
        obtain ⟨h1, h2⟩ := hF.pre.top hS hF.pushed hF.ret (M' := M') fun q hq h8 ↦
          heq q (E.loc_src (hloc q hq)) (g.loc q (hloc q hq)) (fun h ↦ (ho_byte J o r hR h).1.1 (hloc q hq)) fun h ↦ by
            have := (hF.pre.sink o.stack hF.rsp h).2
            omega
        exact ⟨g', (show HoFrm D x k c m0 i m1 M' from { hF with pushed := h1, ret := h2 }),
          fun w hw _ _ ↦ g'.rest w hw⟩
      stableO := fun c c' m0 i e γ γ' st s s' M' hcl _ _ _ hO _ _ heq ↦ by
        obtain ⟨hp, hret, hdf, h⟩ := (show HoOwn D x k c m0 i st from hO)
        have he : ∀ q, scratchRet m0 D.S q → M'.get? q = st.data.dmem.get? q := fun q hq ↦
          heq q (.inl (LocalJob.scratch_local hp.stk hcl hq))
        refine (show HoOwn D x k c m0 i ⟨{ st.data with dmem := M' }, st.pc⟩ from
          ⟨hp, fun j hj ↦ (he _ (hp.ret_stack hj)).trans (hret j hj), hdf, h.imp (fun h ↦ h) ?_⟩)
        exact fun ⟨h1, h2, h3, h4, h5⟩ ↦
          ⟨h1, h2, h3, ⟨h4.hi, h4.lo, h4.re, h4.regs⟩, (hp.top hS h5 hret fun q hq _ ↦ he q hq).1⟩
      stableF := fun c c' m0 i m1 γ γ' M s s' M' hcl _ _ _ hF _ _ heq ↦ by
        have hF : HoFrm D x k c m0 i m1 M := hF
        obtain ⟨h1, h2⟩ := hF.pre.top hS hF.pushed hF.ret (M' := M') fun q hq _ ↦
          heq q (.inl (LocalJob.scratch_local hF.pre.stk hcl hq))
        exact (show HoFrm D x k c m0 i m1 M' from { hF with pushed := h1, ret := h2 })
      stableE := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hF _ _ _ ↦ hF
      leftView := fun _ _ _ _ _ _ _ _ ↦ trivial
      leftStable := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ trivial
      init := ⟨(J.init E).1, (J.init E).2, (show HoGlob D x P D.mem (entGhost D) from
        { words := fun _ _ ↦ rfl
          loc := fun q hq ↦ (E.loc q hq).2
          rest := fun w hw ↦ ⟨_, (E.tls w hw).1, rfl⟩
          pool := PoolSince.refl D
          same := fun _ _ ↦ rfl })⟩
      final := fun M γ s cs hR hd hknown hold hrest hid ht _ _ hran ↦ ⟨cs, s,
        { tiles := ht
          ran := hran
          model := hd
          heap := fun x hx ↦ ⟨hR.2.1 x hx, r.heap M γ s hR.1 x hx⟩
          old := hold
          known := hknown
          since := (glob hR).pool
          ghost := r.ghost _ _ _ hR.1
          rest := hrest
          ids := hid
          same := (glob hR).same }⟩ }

end

end

#guard_axioms ho_walk
#guard_axioms hoTrampOk

end ProverX64V3Clmul.Ntt.HandOver
