module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.OnceJob

/-!
# A dispatch whose claims allocate, keep blocks, and share a `Once` cell

- `OnceCall`: the end of a segment: an allocator call or a pause (`AllocCall`), or an end at the cell (`CellCall`): the atomic load of its word, the call
  of `Once::call`, or the return of the initializer (the publication).
- `OnceGo`: the confined walk of such a claim, a segment for each `OnceCall`; `AllocGo.once`: a walk that does not touch the cell is one.
- `ClaimRunOnce`: the walk of each claim of the job. `ClaimRunOnce.dispatch`: what its dispatch leaves.

**The call of `Once::call`** (`CellCall.call`) has two continuations and no premise on the word. On an INCOMPLETE word the claim gets the call open
(`begin`); on a COMPLETE word, found at once or after a wait, it returns with the published value (`done`). A RUNNING word gives the claim
nothing to prove: it stays at the call, the machine's wait, until the claim that has the call open publishes. A poisoned word (`2`) does not occur: the word is
INCOMPLETE or COMPLETE at the dispatch's start, and an initializer that panics stops.

**Ownership.** The blocks that the initializer allocates are its claim's own (`bs`) up to the publication. There the blocks `hs` of the value leave `bs`: from then
on every claim that sees the word COMPLETE may read them, and no claim writes or frees them. -/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **The claim is at the entry of `Once::call`** at `st`, for the cell `O`, with the closure `f` and `S'` bytes of its stack for the closure: the claim's part of
`OncePre`. -/
structure OnceEntry [Kraken.Labels] (O : OnceCell) (rt : Runtime) (S S' : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat))
    (f : Int64) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! onceCallLabel
  budget : rt.budget ≤ S'
  stack : StackOk st.data (S' + onceFrame)
  sub : ∀ q, scratchRet st.data (S' + onceFrame) q → scratchRet m S q
  df : st.data.df = false
  align : (rspOf st.data).toNat % 16 = 8
  cell : reg st.data .rdi = O.a
  vt : WordAt st.data.dmem (reg st.data .rdx + 32#64) 8 f.toBitVec.toNat
  vtNoWrap : NoWrap (reg st.data .rdx + 32#64) 8
  vtOwn : ∀ q, InRange (reg st.data .rdx + 32#64) 8 q → AllocRd S R W m bs q ∧ ¬ scratchRet st.data (S' + onceFrame) q

/-- **The closure's entry**, in the call `o` that has just begun, in a state `st` whose own bytes are as `o.m1` has them (other claims may have run): the claim's
part of `OnceCallback`. -/
structure OnceBegun [Kraken.Labels] (O : OnceCell) (S S' : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat))
    (f : Int64) (o : OnceRun) (st st' : MachineState) : Prop where
  size : o.S = S'
  entry : o.m = st.data
  pc : st'.pc = f
  regs : st'.data = { o.m1 with dmem := st'.data.dmem }
  agree : ∀ q, AllocRd S R W m bs q ∨ O.V q → st'.data.dmem.get? q = o.m1.dmem.get? q
  rsp : ∃ j, j ≤ onceFrame ∧ rspOf o.m1 = rspOf st.data - BitVec.ofNat 64 j
  align : (rspOf o.m1).toNat % 16 = 8
  rdi : reg o.m1 .rdi = reg st.data .rsi
  df : o.m1.df = false
  mem : ∀ q, AllocRd S R W m bs q → ¬ onceFrameAt st.data q → o.m1.dmem.get? q = st.data.dmem.get? q
  mapped : ∀ q, AllocRd S R W m bs q ∨ O.V q → (o.m1.dmem.get? q).isSome
  stack : StackOk o.m1 S'

/-- **The initializer's return**, in the open call `o`, with the value built and its blocks `hs` in the claim's hands: the claim's part of `OnceEndIn`. -/
structure OnceRet [Kraken.Labels] (O : OnceCell) (rt : Runtime) (S : Nat) (m : MachineData) (bs hs : List (BitVec 64 × Nat)) (o : OnceRun)
    (st : MachineState) : Prop where
  budget : rt.budget ≤ o.S
  pc : st.pc = retOf o.m1
  rsp : rspOf st.data = rspOf o.m1 + 8#64
  regs : ∀ g, calleeSaved g = true → st.data.regs.get64 g = o.m1.regs.get64 g
  df : st.data.df = false
  frame : ∀ q, InRange (rspOf o.m1) ((rspOf o.m - rspOf o.m1).toNat + 8) q → st.data.dmem.get? q = o.m1.dmem.get? q
  sub : ∀ q, scratchRet o.m (o.S + onceFrame) q → scratchRet m S q
  blocks : O.H st.data.dmem = hs
  value : O.I st.data.dmem
  mine : ∀ b ∈ hs, b ∈ bs

/-- **`Once::call` has published and returned** to `st'`, from the initializer's return at `st`. -/
structure OncePub [Kraken.Labels] (O : OnceCell) (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs hs : List (BitVec 64 × Nat)) (o : OnceRun)
    (st st' : MachineState) : Prop where
  pc : st'.pc = retOf o.m
  rsp : rspOf st'.data = rspOf o.m + 8#64
  regs : ∀ g, calleeSaved g = true → st'.data.regs.get64 g = o.m.regs.get64 g
  df : st'.data.df = false
  mem : ∀ q, AllocRd S R W m bs q ∨ O.V q → ¬ scratch o.m (o.S + onceFrame) q → st'.data.dmem.get? q = st.data.dmem.get? q
  mapped : ∀ q, AllocRd S R W m bs q ∨ O.V q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome
  built : O.Built hs st'.data.dmem

/-- **The published blocks `hs` are apart from what is the claim's own**, its blocks `bs` among it: data memory in `d`, off the hole
and the runtime's GOT slots, and none of the job's bytes `O.Z`. The cell's bytes are data memory too. -/
structure SeenOk [Kraken.Labels] (O : OnceCell) (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs hs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  off : ∀ q, InWords hs q → ¬ AllocRd S R W m bs q
  hole : ∀ q, InWords hs q → ¬ InHole q
  mapped : ∀ q, InWords hs q → (d.get? q).isSome
  got : ∀ b ∈ hs, GotApart b.1 b.2
  cell : ∀ q, O.A q → (d.get? q).isSome
  other : ∀ q, InWords hs q → ¬ O.Z q

/-- **The end of a segment at the cell**, at `st`, of a claim that holds the blocks `bs`, in the mode `md`: the atomic load of the word, the call of
`Once::call`, or the initializer's return; each way on reaches `G` with the blocks and the mode that the claim then has. `R` and `W` are the claim's own bytes
without the cell's. After it the walk goes on from every state that agrees on the bytes that are then the claim's. The load may take the cell's bytes as data memory. -/
inductive CellCall [Host] (O : OnceCell) (rt : Runtime) (S : Nat) (R W : BitVec 64 → Prop) (m : MachineData) (bs : List (BitVec 64 × Nat)) :
    OnceMode → MachineState → (List (BitVec 64 × Nat) → OnceMode → MachineState → Prop) → Prop where
  | load {st : MachineState} {G : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop} (at_ : AtomicAt Host.exe [(O.a, 4)] st)
      (step : (∀ q, O.A q → (st.data.dmem.get? q).isSome) → step1In Host.exe (fun q ↦ AllocRd S R W m bs q ∨ InRange O.a 4 q) (AllocWr S W m bs) st fun st' ↦
        st'.data.dmem = st.data.dmem ∧
        (∀ v, (v = 3 ∨ v = 1 ∨ v = 5) → WordAt st.data.dmem O.a 4 v → ∀ d', (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) →
          G bs .closed ⟨{ st'.data with dmem := d' }, st'.pc⟩) ∧
        (∀ hs, O.Built hs st.data.dmem → ∀ d', (∀ q, AllocRd S R W m bs q → d'.get? q = st.data.dmem.get? q) → O.Built hs d' →
          SeenOk O S R W m bs hs d' →
          G bs (.seen hs) ⟨{ st'.data with dmem := d' }, st'.pc⟩)) : CellCall O rt S R W m bs .closed st G
  | call {st : MachineState} {G : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop} {S' : Nat} {f : Int64}
      (h : OnceEntry O rt S S' R W m bs f st)
      (begin : ∀ o st', OnceBegun O S S' R W m bs f o st st' → G bs (.run o) st')
      (done : ∀ hs st', CallBack S (S' + onceFrame) R W m bs (fun _ ↦ False) st st' → O.Built hs st'.data.dmem →
        SeenOk O S R W m bs hs st'.data.dmem → G bs (.seen hs) st') :
      CellCall O rt S R W m bs .closed st G
  | publish {o : OnceRun} {st : MachineState} {G : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop} {hs : List (BitVec 64 × Nat)}
      (h : OnceRet O rt S m bs hs o st)
      (back : ∀ st', OncePub O S R W m bs hs o st st' → G (bs.filter fun b ↦ decide (b ∉ hs)) (.seen hs) st') : CellCall O rt S R W m bs (.run o) st G

/-- The blocks `bs` are off the cell and the job's bytes `O.Z`. -/
def OnceCell.Off (O : OnceCell) (bs : List (BitVec 64 × Nat)) : Prop := ∀ q, InWords bs q → ¬ O.B q

/-- **Each live block that this runtime handed out has fewer than `2 ^ 62` bytes.** A bound on lengths, not on addresses, and no contract says it: a proof that needs it
names it. On x86-64 Linux it holds of each process: the user's part of the address space has at most `2 ^ 56` bytes (`2 ^ 47` with four levels of page tables). -/
def SmallLive (rt : Runtime) : Prop := ∀ σ d, rt.Inv σ d → LiveApart σ d → ∀ b ∈ σ.live, b.2 < 2 ^ 62

/-- **No `2 ^ 56` consecutive bytes are all in live blocks of this runtime**: `SmallLive` for blocks that touch. The reason is the same. -/
def ShortRuns (rt : Runtime) : Prop :=
  ∀ σ d, rt.Inv σ d → LiveApart σ d → ∀ a n, NoWrap a n → (∀ i < n, InWords σ.live (a + BitVec.ofNat 64 i)) → n < 2 ^ 56

/-- If the runtime hands out no block of `2 ^ 62` bytes (`SmallLive`), the blocks `bs` have fewer. -/
def ShortFor (rt : Runtime) (bs : List (BitVec 64 × Nat)) : Prop := SmallLive rt → ∀ b ∈ bs, b.2 < 2 ^ 62

/-- **The end of a segment**: an allocator call or a pause, in any mode (the cell's bytes that the mode gives are then the claim's), or an end at the cell. The
blocks that the claim holds after an allocator call are off the cell and the job's bytes `O.Z`, and the runtime handed them out (`ShortFor`). -/
inductive OnceCall [Host] (O : OnceCell) (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData)
    (bs : List (BitVec 64 × Nat)) (md : OnceMode) (st : MachineState) (G : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop) : Prop where
  | alloc (h : AllocCall rt S tb (O.Rd md R) (O.Wr md W) m bs st fun bs' st' ↦ O.Off bs' → ShortFor rt bs' → G bs' md st')
  | cell (h : CellCall O rt S R W m bs md st G)

/-- **The walk of a claim entered at `m`**, that holds the blocks `bs`, is in the mode `md` and has `k` more segment ends before its last segment, from `st`,
to `End` with the blocks that it then keeps, no call of `Once::call` open. -/
def OnceGo [Host] (O : OnceCell) (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) (stop : MachineState → Prop)
    (End : List (BitVec 64 × Nat) → MachineState → Prop) : Nat → List (BitVec 64 × Nat) → OnceMode → MachineState → Prop
  | 0, bs, md, st => Eventually (RunStepIn Host.exe rt (AllocRd S (O.Rd md R) (O.Wr md W) m bs) (AllocWr S (O.Wr md W) m bs))
      (fun st1 ↦ stop st1 ∨ Ran S (O.Wr md W) m bs st.data.dmem st1.data.dmem ∧ md.open? = none ∧ End bs st1) st
  | k + 1, bs, md, st => Eventually (RunStepIn Host.exe rt (AllocRd S (O.Rd md R) (O.Wr md W) m bs) (AllocWr S (O.Wr md W) m bs))
      (fun st1 ↦ stop st1 ∨ Ran S (O.Wr md W) m bs st.data.dmem st1.data.dmem ∧ OnceCall O rt S tb R W m bs md st1 fun bs' md' st' ↦
        OnceGo O rt S tb R W m stop End k bs' md' st') st

/-- **The return of claim `c`**, entered at `m`, which keeps the blocks `bs`: its fact `Q`. -/
def OnceEnd [Kraken.Labels] (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (c : Claim) (m : MachineData) (bs : List (BitVec 64 × Nat))
    (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧
    st.data.df = false ∧ Q c bs st.data.dmem

/-- **The confined walk of each claim of the job**, with `N c` segment ends before the last, or to a stop. Its bytes are as in the memory `e` at the dispatch's
start; of the cell it knows nothing at its entry. No byte of the hole is data memory there. -/
def ClaimRunOnce [Host] (O : OnceCell) (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (ids : Prop) (job : Job) (cell : BitVec 64)
    (J : BitVec 64 → Prop) (R W : Claim → BitVec 64 → Prop) (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (N : Claim → Nat)
    (stop : MachineState → Prop) (e : DataMem) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ m, ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m → GotSeen m S →
    (ids → NumSeen S J (tbs c.worker) c.worker m) → (∀ q, J q → (m.dmem.get? q).isSome) → HoleUnmapped m.dmem → (∀ q, R c q ∨ W c q → m.dmem.get? q = e.get? q) →
    OnceGo O rt S (tbs c.worker) (RdNum ids (tbs c.worker) (R c)) (W c) m stop (OnceEnd Q c m) (N c) [] .closed ⟨m, job.entry⟩

/-- What such a job shows of its bytes and of the cell (`OnceShape`'s fields that do not follow from the pool's facts), `e` the memory at the dispatch's start: the
claims' bytes are apart, `Q c` reads the claim's bytes and the blocks that it keeps, and the cell is among the job's bytes `J`, off the claims' own. -/
structure OnceUse [Kraken.Labels] (T n : Nat) (J : BitVec 64 → Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (e : DataMem) : Prop where
  apart : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q
  frame : ∀ c bs d d', ClaimOf T n c → Q c bs d → (∀ q, R c q ∨ W c q ∨ InWords bs q → d'.get? q = d.get? q) → Q c bs d'
  cell : ∀ q, O.A q → J q
  off : ∀ c q, ClaimOf T n c → R c q ∨ W c q → ¬ O.A q
  word : ∀ q, InRange O.a 4 q → ¬ O.V q
  noWrap : NoWrap O.a 4
  align : O.a.toNat % 4 = 0
  read : ∀ d d', (∀ q, O.V q ∨ InWords (O.H d) q → d'.get? q = d.get? q) → O.H d' = O.H d ∧ (O.I d → O.I d')
  entry : WordAt e O.a 4 3 ∨ O.Built (O.H e) e ∧ ∀ q, InWords (O.H e) q → J q ∧ GotApart q 1 ∧
    ∀ c, ClaimOf T n c → ¬ W c q ∧ ¬ R c q
  other : ∀ q, O.Z q → J q
  valueOff : O.Built (O.H e) e → ∀ q, InWords (O.H e) q → ¬ O.Z q

/-- **The boundaries of such a claim**: its entry; the end of each segment but the last, with the rest of the walk; and its return. -/
structure OnceB [Host] (D : Disp) (U ids : Prop) (O : OnceCell) (R W : Claim → BitVec 64 → Prop)
    (Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop) (N : Claim → Nat) (c : Claim) (m0 : MachineData) (i : Nat)
    (tk : List (BitVec 64 × Nat)) (md : OnceMode) (st : MachineState) : Prop where
  stk : rspOf m0 = D.stk c.worker
  pre : ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0
  num : ids → WordAt m0.dmem (D.idAt c.worker) 8 c.worker
  out : ∀ q, R c q ∨ W c q → m0.dmem.get? q = D.mem.get? q
  held : ∃ bs line, ClaimHeld D U c bs line tk st.data.dmem ∧
    ((i = 0 ∧ bs = [] ∧ md = .closed ∧ st.pc = D.job.entry ∧ (∃ d, st.data = { m0 with dmem := d }) ∧
        ∀ q, D.Local q ∨ R c q ∨ W c q → st.data.dmem.get? q = m0.dmem.get? q) ∨
      (0 < i ∧ i ≤ N c ∧ ∃ d, (∀ q, D.Local q ∨ R c q ∨ W c q → d.get? q = m0.dmem.get? q) ∧
        ∀ d', (∀ q, AllocRd D.S (O.Rd md (RdNum ids (D.tbs c.worker) (R c))) (O.Wr md (W c)) m0 bs q → d'.get? q = st.data.dmem.get? q) →
          O.Off bs → ShortFor D.rt bs → OnceGo O D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (W c) { m0 with dmem := d } D.stop (OnceEnd Q c { m0 with dmem := d })
            (N c - i) bs md ⟨{ st.data with dmem := d' }, st.pc⟩) ∨
      (N c < i ∧ bs = [] ∧ md.open? = none ∧ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false))

end

public section

theorem ShortRuns.small {rt : Runtime} (h : ShortRuns rt) : SmallLive rt := fun σ d hi hl b hb ↦
  Nat.lt_trans (h σ d hi hl b.1 b.2 (hl.2.2 b hb).2.1 fun _ hj ↦ ⟨b, hb, by
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj⟩) (by decide)


theorem CellCall.mono [Host] {O : OnceCell} {rt : Runtime} {S : Nat} {R W : BitVec 64 → Prop} {m : MachineData} {bs : List (BitVec 64 × Nat)}
    {md : OnceMode} {st : MachineState} {G G' : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop} (h : CellCall O rt S R W m bs md st G)
    (hG : ∀ bs' md' st', G bs' md' st' → G' bs' md' st') : CellCall O rt S R W m bs md st G' := by
  cases h with
  | load at_ step => exact .load at_ fun hm ↦ (allIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ ⟨h.1, fun v hv hw d' hd ↦ hG _ _ _ (h.2.1 v hv hw d' hd),
      fun hs hb d' hd hb' hs' ↦ hG _ _ _ (h.2.2 hs hb d' hd hb' hs')⟩) _ (step hm))
  | call h k1 k2 => exact .call h (fun o st' h ↦ hG _ _ _ (k1 o st' h)) fun hs st' h h' hs' ↦ hG _ _ _ (k2 hs st' h h' hs')
  | publish h k => exact .publish h fun st' h ↦ hG _ _ _ (k st' h)

section
variable [Host] {O : OnceCell} {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}
  {stop : MachineState → Prop} {End End' : List (BitVec 64 × Nat) → MachineState → Prop}

theorem OnceGo.mono (hE : ∀ bs st, End bs st → End' bs st) : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (md : OnceMode) (st : MachineState),
    OnceGo O rt S tb R W m stop End k bs md st → OnceGo O rt S tb R W m stop End' k bs md st
  | 0, bs, md, st, h => by
    rw [OnceGo] at *
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right (And.imp_right (hE bs st1)))
  | k + 1, bs, md, st, h => by
    rw [OnceGo] at *
    refine Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ ?_)
    cases h2 with
    | alloc h => exact .alloc (h.mono fun bs' st' h3 ho hb ↦ OnceGo.mono hE k bs' md st' (h3 ho hb))
    | cell h => exact .cell (h.mono fun bs' md' st' h3 ↦ OnceGo.mono hE k bs' md' st' h3)

/-- **A run inside a segment, then the rest of the walk.** -/
theorem OnceGo.run {k : Nat} {bs : List (BitVec 64 × Nat)} {md : OnceMode} {st : MachineState}
    (h : Eventually (RunStepIn Host.exe rt (AllocRd S (O.Rd md R) (O.Wr md W) m bs) (AllocWr S (O.Wr md W) m bs))
      (fun st1 ↦ stop st1 ∨ Ran S (O.Wr md W) m bs st.data.dmem st1.data.dmem ∧ OnceGo O rt S tb R W m stop End k bs md st1) st) :
    OnceGo O rt S tb R W m stop End k bs md st := by
  cases k <;> rw [OnceGo] at * <;> refine eventually_trans _ _ _ _ h fun st1 h1 ↦ ?_ <;> rcases h1 with h1 | ⟨hr, h1⟩
  all_goals first
    | exact .done _ (.inl h1)
    | (rw [OnceGo] at h1
       exact Eventually.monoR h1 fun _ h2 ↦ h2.imp_right fun h2 ↦ ⟨hr.trans h2.1, h2.2⟩)

/-- **A walk of allocator calls that leaves the mode**, then the rest: at its end the walk goes on in the same segment. -/
theorem AllocGo.once {md : OnceMode} {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {j : Nat} : ∀ (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState),
    AllocGo rt S tb (O.Rd md R) (O.Wr md W) m Mid stop (fun bs' st' ↦ OnceGo O rt S tb R W m stop End j bs' md st') k bs st →
      OnceGo O rt S tb R W m stop End (k + j) bs md st
  | 0, bs, st, h => by
    rw [AllocGo] at h
    rw [Nat.zero_add]
    exact OnceGo.run h
  | k + 1, bs, st, h => by
    rw [AllocGo] at h
    rw [show k + 1 + j = (k + j) + 1 by omega, OnceGo]
    exact Eventually.monoR h fun st1 h1 ↦ h1.imp_right (And.imp_right fun h2 ↦ .alloc (h2.mono fun bs' st' h3 _ _ ↦ AllocGo.once k bs' st' h3.2))

end

section
variable [Host] {D : Disp} {U ids : Prop} {J : BitVec 64 → Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop}
  {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}

/-- The blocks in a worker's hands in another memory with the same scratch. -/
theorem ClaimHeld.at {c : Claim} {bs : List (BitVec 64 × Nat)} {line : BitVec 64 × Nat} {tk : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : ClaimHeld D U c bs line tk d) (he : ∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → d'.get? q = d.get? q)
    (hm : ∀ b ∈ tk, Mapped d' b.1 b.2) : ClaimHeld D U c bs line tk d' :=
  ⟨LocalJob.scratchAt_congr h.scr he (LocalJob.mapped_line (γ := ⟨D.σ, fun _ ↦ lineTok line, fun _ ↦ False⟩) (w := 0) rfl fun b hb ↦
    hm b (h.tok ▸ List.mem_append_right _ hb)), h.tok, h.nodup, h.apart⟩

/-- **The end of a segment at the cell, as `OnceJob.walk` asks for it.** `hown`: the claim's bytes; `noA`: they are off the cell. -/
theorem CellCall.at (hJ : OnceUse D.T D.job.tasks J O R W Q D.m.dmem) {c : Claim} {m0 : MachineData} {d0 : DataMem} {γ : Ghost}
    {st st1 : MachineState} {bs : List (BitVec 64 × Nat)} {line : BitVec 64 × Nat} {md : OnceMode} {Rd Wr Rn Wn : BitVec 64 → Prop}
    {Seen : List (BitVec 64 × Nat) → Prop}
    {G : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop} {next : List (BitVec 64 × Nat) → OnceMode → MachineState → Prop}
    (h : CellCall O D.rt D.S Rn Wn { m0 with dmem := d0 } bs md st1 G)
    (hran : Ran D.S (O.Wr md Wn) m0 bs st.data.dmem st1.data.dmem) (hh : ClaimHeld D U c bs line (γ.tok c.worker) st.data.dmem)
    (hRd : ∀ q, AllocRd D.S Rn Wn m0 bs q → Rd q) (hWr : ∀ q, scratchRet m0 D.S q → Wr q) (hWr' : ∀ q, AllocWr D.S Wn m0 bs q → Wr q)
    (hmap : ∀ q, AllocRd D.S Rn Wn m0 bs q ∨ O.A q → (st.data.dmem.get? q).isSome) (noA : ∀ q, AllocRd D.S Rn Wn m0 bs q → ¬ O.A q)
    (hcell : ∀ q, AllocWr D.S (O.Wr md Wn) m0 bs q ∨ InRange O.a 4 q ∨ scratchRet m0 D.S q → ¬ InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q)
    (htk : ∀ b ∈ γ.tok c.worker, Mapped st.data.dmem b.1 b.2)
    (hnext : ∀ bs' tk' md' st', ClaimHeld D U c bs' line tk' st'.data.dmem →
      (∀ d', (∀ q, AllocRd D.S (O.Rd md' Rn) (O.Wr md' Wn) m0 bs' q → d'.get? q = st'.data.dmem.get? q) → G bs' md' ⟨{ st'.data with dmem := d' }, st'.pc⟩) →
      next tk' md' st')
    (hseen : ∀ hs, Seen hs → SeenOk O D.S Rn Wn m0 bs hs st.data.dmem) : OnceAt D O U c m0 (γ.tok c.worker) Seen Rd Wr next st1 md := by
  have built : ∀ {hs d d' bs'}, O.Built hs d → (∀ q, AllocRd D.S (O.Rd (.seen hs) Rn) (O.Wr (.seen hs) Wn) m0 bs' q → d'.get? q = d.get? q) → O.Built hs d' := by
    rintro hs d d' bs' ⟨h1, rfl, h3⟩ he
    obtain ⟨e1, e2⟩ := hJ.read d d' fun q hq ↦ he q (.inl (.inr (.inr hq)))
    exact ⟨LocalJob.wordAt_congr h1 fun i hi ↦ he _ (.inl (.inr (.inl (inRange_ofNat hi (by decide))))), e1, e2 h3⟩
  have seenAt : ∀ {hs d d' bs'}, Seen hs → Kept st1.data.dmem d → (∀ q, AllocRd D.S (O.Rd (.seen hs) Rn) (O.Wr (.seen hs) Wn) m0 bs' q → d'.get? q = d.get? q) →
      SeenOk O D.S Rn Wn { m0 with dmem := d0 } bs hs d' := fun hs hk he ↦
    ⟨fun q hq h ↦ (hseen _ hs).off q hq h, (hseen _ hs).hole, fun q hq ↦ by rw [he q (.inl (.inr (.inr (.inr hq))))]; exact hk q (hran.2 q ((hseen _ hs).mapped q hq)),
      (hseen _ hs).got, fun q hq ↦ by
        rw [he q (.inl (.inr (hq.imp_right .inl)))]
        exact hk q (hran.2 q ((hseen _ hs).cell q hq)), (hseen _ hs).other⟩
  -- The claim's own bytes are among those that it may touch in each mode.
  have sub : ∀ md' bs' q, AllocRd D.S Rn Wn m0 bs' q → AllocRd D.S (O.Rd md' Rn) (O.Wr md' Wn) m0 bs' q := fun md' bs' q hq ↦
    hq.imp .inl (Or.imp_left .inl)
  have cell1 : ∀ q, InRange (scratchCell (D.tbs c.worker) D.off) scratchCellBytes q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hran.1 q fun h' ↦ hcell q (.inl h') hq
  have held : ∀ {d'}, Kept st1.data.dmem d' → SameOutside st1.data.dmem d' (fun q ↦ InRange O.a 4 q ∨ scratchRet m0 D.S q) →
      ClaimHeld D U c bs line (γ.tok c.worker) d' := fun hk hs ↦
    hh.at (fun q hq ↦ (hs q fun h' ↦ hcell q (.inr h') hq).trans (cell1 q hq)) fun b hb i hi ↦ hk _ (hran.2 _ (htk b hb i hi))
  cases h with
  | load at_ step =>
    refine .load at_ (allIn_mono (fun q hq ↦ hq.imp_left (hRd q)) hWr' (fun st' ⟨hd, h1, h2⟩ ↦ ⟨hd, fun v hv hw ↦ ?_, fun hs hsn hb ↦ ?_⟩) _ (step fun q hq ↦ hran.2 q (hmap q (.inr hq))))
    · exact hnext _ _ _ _ (held (by rw [hd]; exact fun _ h ↦ h) (by rw [hd]; exact fun _ _ ↦ rfl)) fun d' he ↦ h1 v hv hw d' fun q hq ↦
        (he q (sub _ _ q hq)).trans (by rw [hd])
    · exact hnext _ _ _ _ (held (by rw [hd]; exact fun _ h ↦ h) (by rw [hd]; exact fun _ _ ↦ rfl)) fun d' he ↦ h2 hs hb d' (fun q hq ↦
        (he q (sub _ _ q hq)).trans (by rw [hd])) (built hb fun q hq ↦ (he q hq).trans (by rw [hd])) (seenAt hsn (by rw [hd]; exact fun _ h ↦ h) he)
  | call h k1 k2 =>
    refine .call h.pc h.budget h.stack h.sub h.df h.align h.cell h.vt h.vtNoWrap (fun q hq ↦ ⟨hRd q (h.vtOwn q hq).1, (h.vtOwn q hq).2, fun h' ↦
      noA q (h.vtOwn q hq).1 (.inl h')⟩) (fun q hq ↦ ⟨hRd q (.inr (.inr (.inl hq))), hWr q hq⟩) (fun σ m1 hcb ↦ ?_) fun hs st' hsn hb hret ↦ ?_
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hcb
      rw [h.cell] at a6
      refine hnext _ _ _ _ (held a5 fun q hq ↦ a6 q fun h' ↦ hq (h'.symm.imp_right fun h' ↦ h.sub q (onceFrame_sub h'))) fun d' he ↦
        k1 _ _ ⟨rfl, rfl, rfl, rfl, fun q hq ↦ he q ?_, a1, a2, a3, a4, fun q hq hf ↦ a6 q fun h' ↦ h'.elim hf fun h' ↦ noA q hq (.inl h'),
          fun q hq ↦ a5 q (hran.2 q (hmap q (hq.imp_right .inr))), a7.1⟩
      exact hq.elim (sub _ _ q) fun hq ↦ .inl (.inr hq)
    · obtain ⟨b1, b2, b3, b4, b5, b6, -⟩ := hret
      refine hnext _ _ _ _ (held b5 fun q hq ↦ b6 q fun h' ↦ hq (.inr (h.sub q (BarFix.toRet h')))) fun d' he ↦ ?_
      exact k2 hs _ ⟨b1, b2, b3, b4, fun q hq hs' _ ↦ (he q (sub _ _ q hq)).trans (b6 q hs'), fun q hq hm ↦ by
        show (d'.get? q).isSome
        rw [he q (sub _ _ q hq)]; exact b5 q hm⟩ (built hb he) (seenAt hsn b5 he)
  | publish h k =>
    rename_i o hs
    refine .publish h.budget h.pc h.rsp h.regs h.df h.frame h.sub (fun q hq ↦ ⟨hRd q (.inr (.inr (.inl hq))), hWr q hq⟩) h.blocks h.value
      (fun b hb ↦ ⟨hh.tok ▸ List.mem_append_left _ (h.mine b hb), (hh.apart b (h.mine b hb)).2⟩) fun st' a1 a2 a3 a4 a5 a6 a7 ↦ ?_
    have h1 := held a5 fun q hq ↦ a7 q fun h' ↦ hq (h'.imp_right fun h' ↦ h.sub q (BarFix.toRet h'))
    have f2 : (lineTok line).filter (fun b ↦ decide (b ∉ hs)) = lineTok line :=
      List.filter_eq_self.2 fun b hb ↦ decide_eq_true fun h' ↦ (hh.apart b (h.mine b h')).1 hb
    -- The value's blocks stay among the bytes that the claim may read.
    have cover : ∀ q, AllocRd D.S Rn Wn m0 bs q ∨ O.V q → AllocRd D.S (O.Rd (.seen hs) Rn) (O.Wr (.seen hs) Wn) m0 (bs.filter fun b ↦ decide (b ∉ hs)) q := by
      rintro q ((hq | hq | hq | hq | ⟨b, hb, hq⟩) | hq)
      · exact .inl (.inl hq)
      · exact .inr (.inl (.inl hq))
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · by_cases hbs : b ∈ hs
        · exact .inl (.inr (.inr (.inr ⟨b, hbs, hq⟩)))
        · exact .inr (.inr (.inr (.inr ⟨b, List.mem_filter.2 ⟨hb, decide_eq_true hbs⟩, hq⟩)))
      · exact .inl (.inr (.inr (.inl hq)))
    refine hnext _ _ _ _ ⟨h1.scr, by rw [h1.tok, List.filter_append, f2], h1.nodup.filter _, fun b hb ↦ h1.apart b (List.mem_filter.1 hb).1⟩ fun d' he ↦
      k _ ⟨a1, a2, a3, a4, fun q hq hs' ↦ (he q (cover q hq)).trans (a7 q fun h' ↦ h'.elim (fun h' ↦ ?_) hs'), fun q hq hm ↦ by
        show (d'.get? q).isSome
        rw [he q (cover q hq)]; exact a5 q hm, built a6 he⟩
    exact hq.elim (fun hq ↦ noA q hq (.inl h')) (hJ.word q h')

/-- **A job of such claims is an `OnceJob`** of `N c + 1` segments. -/
theorem ClaimRunOnce.onceJob (E : LocalJob.EntryOk D) (hJ : ClaimBytes D J R W) (hU : OnceUse D.T D.job.tasks J O R W Q D.m.dmem)
    (hfix : ∀ q, O.A q → ¬ D.Fixed q) (hrun : ClaimRunOnce O D.rt D.S D.T D.tbs ids D.job D.cell J R W Q N D.stop D.m.dmem)
    (herr : Mapped D.mem (gotAddr "__errno_location") 8 ∧ NoWrap (gotAddr "__errno_location") 8 ∧ Apart O.a 4 (gotAddr "__errno_location") 8 ∧
      ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ D.Stacks q ∧ ¬ RtMem D.σ D.T D.lines D.mem q)
    (hhu : HoleUnmapped D.mem) (hids : ids → D.idsOk ∧ ∀ w < D.T, D.idAt w = D.tbs w + addrOf workerIdDtpoffLabel ∧ NoWrap (D.idAt w) 8) :
    OnceJob D U False O (RdGot R) W Q (fun c ↦ N c + 1) (OnceB D U ids O R W Q N) where
  pos _ := Nat.succ_pos _
  apart c c' h h' ha q hq hq' := by
    rcases hq' with h1 | h1 | h1
    · exact absurd h1 (hU.apart c c' h h' ha q hq).1
    · exact absurd h1 (hU.apart c c' h h' ha q hq).2
    · exact absurd h1.fixed (hJ.fixed c q h hq)
  mine _ _ _ _ _ _ h := h.elim
  bytes c q hco hq := by
    rcases hq with (hq | hq) | hq
    · exact (hJ.use c q hco (.inl hq)).2
    · exact hJ.got q hq
    · exact (hJ.use c q hco (.inr hq)).2
  slot _ _ _ h := h.elim
  fixed := hJ.fixed
  frame c bs d d' hc h he := hU.frame c bs d d' hc h fun q hq ↦ he q (by
    rcases hq with h | h | ⟨b, hb, h⟩
    · exact .inl ⟨.inl (.inl h), id⟩
    · exact .inl ⟨.inr h, id⟩
    · exact .inr ⟨b, hb, List.not_mem_nil, h⟩)
  blocks _ _ _ _ := rfl
  keep _ _ _ _ _ _ := trivial
  init _ _ := ⟨rfl, trivial⟩
  cell q hq := (hJ.job q (hU.cell q hq)).2
  cellFixed := hfix
  cellOff c q hc hq hA := by
    rcases hq with (hq | hq) | hq
    · exact hU.off c q hc (.inl hq) hA
    · exact hfix q hA hq.fixed
    · exact hU.off c q hc (.inr hq) hA
  word := hU.word
  noWrap := hU.noWrap
  align := hU.align
  errno := herr
  read := hU.read
  entry := by
    have eq : ∀ q, J q → D.mem.get? q = D.m.dmem.get? q := fun q hq ↦ (hJ.job q hq).1
    have word : ∀ {v}, WordAt D.m.dmem O.a 4 v → WordAt D.mem O.a 4 v := fun h ↦ LocalJob.wordAt_congr h fun i hi ↦
      eq _ (hU.cell _ (.inl (inRange_ofNat hi (by decide))))
    refine hU.entry.imp word fun ⟨⟨h1, _, h3⟩, h4⟩ ↦ ?_
    obtain ⟨e1, e2⟩ := hU.read D.m.dmem D.mem fun q hq ↦ eq q (hq.elim (fun hq ↦ hU.cell q (.inr hq)) fun hq ↦ (h4 q hq).1)
    refine ⟨⟨word h1, rfl, e2 h3⟩, fun q hq ↦ ?_⟩
    obtain ⟨a1, a2, a3⟩ := h4 q (e1 ▸ hq)
    refine ⟨(hJ.job q a1).2, a2, fun c hc ↦ ⟨(a3 c hc).1, fun h ↦ h.elim (a3 c hc).2 fun ⟨l, hl, _, h⟩ ↦ ?_⟩⟩
    exact a2 l hl (q - gotAddr l).toNat h (by rw [BarFix.at_off]; exact BarFix.self q)
  other q hq := (hJ.job q (hU.other q hq)).2
  entryOff hb q hq := by
    have eq : ∀ q, J q → D.mem.get? q = D.m.dmem.get? q := fun q hq ↦ (hJ.job q hq).1
    rcases hU.entry with h | ⟨h1, h4⟩
    · have h' : WordAt D.mem O.a 4 3 := LocalJob.wordAt_congr h fun i hi ↦ eq _ (hU.cell _ (.inl (inRange_ofNat hi (by decide))))
      have := h'.2.symm.trans hb.1.2
      omega
    · obtain ⟨e1, -⟩ := hU.read D.m.dmem D.mem fun q hq ↦ eq q (hq.elim (fun hq ↦ hU.cell q (.inr hq)) fun hq ↦ (h4 q hq).1)
      exact hU.valueOff h1 q (e1 ▸ hq)
  start c m0 tk hco hcp hsp hid ho _ hline := by
    obtain ⟨line, hl, ht⟩ := hline
    exact ⟨hsp, hcp, fun h ↦ hid (hids h).1, fun q hq ↦ ho q (hq.imp_left .inl), [], line,
      ⟨hl, ht, List.nodup_nil, fun _ h ↦ (nomatch h)⟩, .inl ⟨rfl, rfl, rfl, rfl, ⟨_, rfl⟩, fun _ _ ↦ rfl⟩⟩
  stable c m0 i tk md st M' hco hb hmt _ hag := by
    obtain ⟨hstk, hcp, hnum, hout, bs, line, hh, hbd⟩ := hb
    have hag' : ∀ q, D.Local q ∨ R c q ∨ W c q → M'.get? q = st.data.dmem.get? q := fun q hq ↦ hag q (hq.imp_right (Or.imp .inl .inl))
    refine ⟨hstk, hcp, hnum, hout, bs, line, hh.at (fun q hq ↦ hag q (.inr (.inr (.inr (.inl (.inl hq)))))) hmt, ?_⟩
    have ht := hh.tok
    rcases hbd with ⟨h0, hbs, hmd, hpc, ⟨d, hd⟩, h⟩ | ⟨h0, hi, d, h1, h2⟩ | h
    · refine .inl ⟨h0, hbs, hmd, hpc, ⟨M', ?_⟩, fun q hq ↦ (hag' q hq).trans (h q hq)⟩
      show { st.data with dmem := M' } = _
      rw [hd]
    · refine .inr (.inl ⟨h0, hi, d, h1, fun d' hd' ↦ h2 d' fun q hq ↦ (hd' q hq).trans ?_⟩)
      have cellB : O.Rd md (fun _ ↦ False) q → M'.get? q = st.data.dmem.get? q := fun hq ↦ hag q (.inr (.inr (.inr (.inr hq))))
      rcases hq with (((hq | ⟨hid, hq⟩) | hq) | (hq | ⟨hmd, hq⟩) | hq | hq | ⟨b, hb, hq⟩)
      · exact hag' q (.inr (.inl hq))
      · refine hag' q (.inl (.inr (.inl (.inr ⟨(hids hid).1, c.worker, hco.2.2, ?_⟩))))
        rw [((hids hid).2 _ hco.2.2).1]; exact hq
      · exact cellB (.inr hq)
      · exact hag' q (.inr (.inr hq))
      · cases md with
        | run o => exact cellB (.inr hq)
        | _ => cases hmd
      · exact hag' q (.inl (LocalJob.scratch_local hstk hco hq))
      · exact hag q (.inr (.inl (.inr hq)))
      · exact hag q (.inr (.inr (.inr (.inl (.inr ⟨b, ht ▸ List.mem_append_left _ hb, hq⟩)))))
    · exact .inr (.inr h)
  walk c m0 i γ md st R' W' hco hi hb hg _ hpl hsrc htok hhole hR hW hsee := by
    obtain ⟨hstk, hcp, hnum, hout, bs, line, hh, hbd⟩ := hb
    have hw := hco.2.2
    have loc_rt : ∀ q, D.Local q → ¬ RtMem D.σ D.T D.lines D.mem q := fun q h h' ↦ E.loc_src h (src_iff.2 h')
    have hstl : ∀ q, scratchRet m0 D.S q → D.Local q := fun q h ↦ LocalJob.scratch_local hstk hco h
    have num_loc : ∀ q, ids ∧ Num (D.tbs c.worker) q → D.Id q := fun q ⟨hid, hq⟩ ↦ .inr ⟨(hids hid).1, c.worker, hw, by
      rw [((hids hid).2 _ hw).1]; exact hq⟩
    have stat : ∀ q, (D.mem.get? q).isSome → ¬ RtMem D.σ D.T D.lines D.mem q →
        (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧ ¬ InWords (γ.tok c.worker) q := fun q h1 h2 ↦
      ⟨(hpl q h1 h2).1, (hpl q h1 h2).2.1, fun h ↦ h2 (hsrc q h)⟩
    have wrV : ∀ q, md.open?.isSome ∧ O.V q → O.Rd md (fun _ ↦ False) q := fun q ⟨h1, h2⟩ ↦ by
      cases md with
      | run o => exact .inr h2
      | _ => cases h1
    have hown : OwnOk D U R' W' (O.Rd md (RdNum ids (D.tbs c.worker) (R c))) (O.Wr md (W c)) c m0 γ st.data.dmem := by
      refine ⟨?_, ?_, ?_, fun q h ↦ .inl (hW q h)⟩
      · rintro q (((h | h) | h) | (h | h) | h | h | ⟨b, h, -⟩)
        · exact stat q (hJ.use c q hco (.inl h)).2.2.1 (hJ.use c q hco (.inl h)).2.2.2.1
        · have hl : D.Local q := .inr (.inl (num_loc q h))
          exact stat q (E.loc q hl).2 (loc_rt q hl)
        · exact hsee q (.inr h)
        · exact stat q (hJ.use c q hco (.inr h)).2.2.1 (hJ.use c q hco (.inr h)).2.2.2.1
        · exact hsee q (wrV q h)
        · exact stat q (E.loc q (hstl q h)).2 (loc_rt q (hstl q h))
        · exact stat q (hJ.got q h).2.1 (hJ.got q h).2.2.1
        · cases h
      · rintro q ((h | ⟨-, h⟩) | h)
        · obtain ⟨-, h1, -, -, -, h2⟩ := hJ.use c q hco (.inr h)
          exact ⟨fun hid ↦ h1 (.inr (.inl hid)), h2 _ hw, got_of_free (hJ.fixed c q hco h)⟩
        · obtain ⟨-, h1, -, -, -, h2⟩ := hJ.job q (hU.cell q (.inr h))
          exact ⟨fun hid ↦ h1 (.inr (.inl hid)), h2 _ hw, got_of_free (hfix q (.inr h))⟩
        · exact ⟨fun hid ↦ E.cell q hid (.inl ⟨_, hw, LocalJob.scratch_stk hstk h⟩), fun hc ↦ E.cell_loc hw hc (hstl q h), (E.loc q (hstl q h)).1.2.1⟩
      · have up : ∀ q, O.Rd md (RdGot R c) q → jRd D U R' W' c m0 γ q := fun q h ↦ (hR q h).elim .inl fun h ↦ .inr (.inr (.inl h))
        rintro q (((h | h) | h) | h | h)
        · exact up q (.inl (.inl h))
        · exact .inr (.inl ⟨(hids h.1).1, by rw [((hids h.1).2 _ hw).1]; exact h.2⟩)
        · exact up q (.inr h)
        · exact .inr (.inr (.inl (hW q h)))
        · exact up q (.inl (.inr h))
    -- The walk from here.
    obtain ⟨d, hloc, hgo⟩ : ∃ d, (∀ q, D.Local q ∨ R c q ∨ W c q → d.get? q = m0.dmem.get? q) ∧
        OnceGo O D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (W c) { m0 with dmem := d } D.stop (OnceEnd Q c { m0 with dmem := d })
          (N c - i) bs md st := by
      rcases hbd with ⟨rfl, rfl, rfl, hpc, ⟨d, hd⟩, h⟩ | ⟨-, -, d, h1, h2⟩ | ⟨h, -⟩
      · obtain ⟨m, pc⟩ := st
        simp only at hpc hd h
        subst hpc hd
        obtain ⟨p1, p2, p3, p4, p5, -, p7, -, -, p10⟩ := hcp
        have hroom : D.S + 8 ≤ 2 ^ 64 := by have := p4.1; have := p4.2.1; omega
        exact ⟨d, h, hrun c hco { m0 with dmem := d } ⟨p1, p2, p3, ⟨p4.1, p4.2.1, fun j hj ↦
              (hown.rd _ (.inr (.inr (.inl (inRange_ofNat hj hroom))))).1⟩, p5, fun p h1 h2 ↦ (hJ.job p h2).2.1 (hstl p h1),
            LocalJob.wordAt_congr p7 fun j hj ↦ h _ (.inl (.inr (.inl (.inl (inRange_ofNat hj (by decide)))))), trivial, trivial, p10⟩
          ⟨fun l hl ↦ ⟨(hg.1.2.2.1 l hl).1, (hg.1.2.2.1 l hl).2.1⟩, fun q hq ↦ (E.loc q (hstl q hq)).1.2.1⟩
          (fun hid ↦ by
            obtain ⟨h1, h2⟩ := (hids hid).2 _ hw
            rw [h1] at h2
            have hn := hnum hid
            rw [h1] at hn
            exact ⟨LocalJob.wordAt_congr hn fun j hj ↦ h _ (.inl (.inr (.inl (num_loc _ ⟨hid, inRange_ofNat hj (by decide)⟩)))), h2,
              fun q h3 h4 ↦ E.cell q (num_loc q ⟨hid, h3⟩) (.inl ⟨_, hw, LocalJob.scratch_stk hstk h4⟩),
              fun q h3 h4 ↦ (hJ.job q h4).2.1 (.inr (.inl (num_loc q ⟨hid, h3⟩)))⟩)
          (fun q hq ↦ (hpl q (hJ.job q hq).2.2.1 (hJ.job q hq).2.2.2.1).1) (fun p hp ↦ hhole p hp (hhu p hp))
          (fun q hq ↦ ((h q (.inr hq)).trans (hout q hq)).trans (hJ.use c q hco hq).1)⟩
      · exact ⟨d, h1, h2 _ (fun _ _ ↦ rfl) (fun q ⟨b, hb, hq⟩ hA ↦
          (hJ.job q (hA.elim (hU.cell q) (hU.other q))).2.2.2.1 (hsrc q ⟨b, hh.tok ▸ List.mem_append_left _ hb, hq⟩))
          fun hsl b hb ↦ hsl _ _ hg.1.1 hg.1.2.1 b (hg.2.1 _ hw b (hh.tok ▸ List.mem_append_left _ hb))⟩
      · omega
    have hhu' : ∀ p, InHole p → (st.data.dmem.get? p).isNone := fun p hp ↦ hhole p hp (hhu p hp)
    obtain ⟨k, hk⟩ : ∃ k, k = N c - i := ⟨_, rfl⟩
    rw [← hk] at hgo
    -- The next boundary.
    have hnext : ∀ k', k = k' + 1 → ∀ bs' tk' md' st', ClaimHeld D U c bs' line tk' st'.data.dmem →
        (∀ d', (∀ q, AllocRd D.S (O.Rd md' (RdNum ids (D.tbs c.worker) (R c))) (O.Wr md' (W c)) m0 bs' q → d'.get? q = st'.data.dmem.get? q) →
          O.Off bs' → ShortFor D.rt bs' → OnceGo O D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (W c) { m0 with dmem := d } D.stop (OnceEnd Q c { m0 with dmem := d })
            k' bs' md' ⟨{ st'.data with dmem := d' }, st'.pc⟩) → OnceB D U ids O R W Q N c m0 (i + 1) tk' md' st' := fun k' hk' bs' tk' md' st' hh' hn ↦
      ⟨hstk, hcp, hnum, hout, bs', line, hh', .inr (.inl ⟨Nat.succ_pos i, by omega, d, hloc, by rw [show N c - (i + 1) = k' by omega]; exact hn⟩)⟩
    cases k with
    | zero =>
      rw [OnceGo] at hgo
      refine Eventually.monoR (AllocCall.seg (Q' := Q) (n := fun c ↦ N c + 1) (B := fun c m0 i tk ↦ OnceB D U ids O R W Q N c m0 i tk md) (i := i) (d0 := d)
        (last := True) (G := fun _ _ ↦ True) (X := fun _ ↦ False) (End := fun bs st ↦ md.open? = none ∧ OnceEnd Q c { m0 with dmem := d } bs st) E hco
        (Eventually.monoR hgo fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, .inl ⟨trivial, h.2⟩⟩) hh hown hg hpl hsrc htok hhu' (fun h ↦ absurd trivial h)
        fun _ st' he hh' ↦ ?_) fun _ h ↦ h.imp_right fun h ↦ .inr (h.resolve_left And.right)
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := he
      have hroom : D.S + 8 ≤ 2 ^ 64 := by have := hcp.2.2.2.1.1; have := hcp.2.2.2.1.2.1; omega
      have hret : retOf { m0 with dmem := d } = retOf m0 := ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ hloc _ (.inl (hstl _ (by
        have := inRange_ofNat (a := rspOf m0 - BitVec.ofNat 64 D.S) (i := D.S + j) (n := D.S + 8) (by omega) hroom
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this)))
      exact ⟨by show i + 1 = N c + 1; omega, ⟨hstk, hcp, hnum, hout, [], line, hh', .inr (.inr ⟨by omega, rfl, e0, e1.trans hret, e2, e3, e4⟩)⟩, e5⟩
    | succ k =>
      rw [OnceGo] at hgo
      refine Eventually.monoR (AllocCall.seg (Q' := Q) (n := fun c ↦ N c + 1) (B := fun c m0 i tk ↦ OnceB D U ids O R W Q N c m0 i tk md) (i := i) (d0 := d)
        (last := False) (G := fun bs' st' ↦ O.Off bs' → ShortFor D.rt bs' → OnceGo O D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (W c) { m0 with dmem := d } D.stop
          (OnceEnd Q c { m0 with dmem := d }) k bs' md st')
        (X := fun st1 ↦ CellCall O D.rt D.S (RdNum ids (D.tbs c.worker) (R c)) (W c) { m0 with dmem := d } bs md st1 fun bs' md' st' ↦
          OnceGo O D.rt D.S (D.tbs c.worker) (RdNum ids (D.tbs c.worker) (R c)) (W c) { m0 with dmem := d } D.stop (OnceEnd Q c { m0 with dmem := d }) k bs' md' st')
        (End := fun _ _ ↦ False) E hco (Eventually.monoR hgo fun _ h ↦ h.imp_right fun h ↦ ⟨h.1, .inr ?_⟩) hh hown hg hpl hsrc htok hhu'
        (fun _ ↦ ⟨by show i + 1 ≠ N c + 1; omega, fun bs' tk' st' hh' hn ↦ hnext k rfl bs' tk' md st' hh' hn⟩) False.elim) fun st1 h ↦ h.imp_right fun h ↦ ?_
      · cases h.2 with
        | alloc h => exact .inl ⟨id, h⟩
        | cell h => exact .inr h
      rcases h with ⟨hran, hcall⟩ | h
      · have hbt : ∀ b ∈ bs, b ∈ γ.tok c.worker := fun b hb ↦ hh.tok ▸ List.mem_append_left _ hb
        have rtB : ∀ q, InWords bs q → RtMem D.σ D.T D.lines D.mem q := fun q ⟨b, hb, hq⟩ ↦ hsrc q ⟨b, hbt b hb, hq⟩
        have live : ∀ b ∈ γ.tok c.worker, Mapped st.data.dmem b.1 b.2 := fun b hb ↦ (hg.1.2.1.2.2 b (hg.2.1 _ hw b hb)).1
        have wrJ : ∀ q, AllocWr D.S (O.Wr md (W c)) m0 bs q → jWr D U W' c m0 γ q := by
          rintro q (h | h | ⟨b, h, h'⟩)
          · exact hown.jwr q h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inr ⟨b, hbt b h, (hh.apart b h).2, h'⟩))
        have wrId : ∀ q, AllocWr D.S (O.Wr md (W c)) m0 bs q → ¬ D.Id q := by
          rintro q (h | h | h) hid
          · exact (hown.wr q (.inl h)).1 hid
          · exact (hown.wr q (.inr h)).1 hid
          · exact loc_rt q (.inr (.inl hid)) (rtB q h)
        refine .inl ⟨⟨fun q hq ↦ hran.1 q fun h' ↦ hq ⟨wrJ q h', wrId q h'⟩, hran.2⟩, by show i + 1 < N c + 1; omega,
          hcall.at hU hran hh (fun q hq ↦ ?_) (fun q hq ↦ .inr (.inl hq)) (fun q hq ↦ wrJ q (hq.imp_left .inl)) (fun q hq ↦ ?_) (fun q hq hA ↦ ?_)
            (fun q hq hc ↦ ?_) live (fun bs' tk' md' st' hh' hn ↦ hnext k rfl bs' tk' md' st' hh' fun d' hd' _ _ ↦ hn d' hd') fun hs hsn ↦ ⟨fun q hq h ↦ ?_, fun q hq h ↦ ?_, fun q hq ↦ (hsn q hq).1,
              fun b hb l hl j hj hin ↦ (hsn _ ⟨b, hb, hin⟩).2.2.2.2.2.1 l hl j hj (BarFix.self _),
              fun q hq ↦ (hpl q (hJ.job q (hU.cell q hq)).2.2.1 (hJ.job q (hU.cell q hq)).2.2.2.1).1, fun q hq ↦ (hsn q hq).2.2.2.2.2.2⟩⟩
        · rcases hq with h | h | h | h | ⟨b, h, h'⟩
          · exact hown.jrd q (.inl (.inl h))
          · exact hown.jrd q (.inr (.inl (.inl h)))
          · exact .inr (.inr (.inr (.inl h)))
          · exact hown.jrd q (.inr (.inr h))
          · exact .inr (.inr (wrJ q (.inr (.inr ⟨b, h, h'⟩))))
        · rcases hq with (h | h | h | h | ⟨b, h, h'⟩) | h
          · exact (hown.rd q (.inl (.inl h))).1
          · exact (hown.rd q (.inr (.inl (.inl h)))).1
          · exact (hown.rd q (.inr (.inr (.inl h)))).1
          · exact (hown.rd q (.inr (.inr (.inr (.inl h))))).1
          · exact LocalJob.mapped_at (live b (hbt b h)) h'
          · obtain ⟨-, -, h1, h2, -⟩ := hJ.job q (hU.cell q h)
            exact (hpl q h1 h2).1
        · obtain ⟨-, a1, -, a3, -⟩ := hJ.job q (hU.cell q hA)
          rcases hq with (h | h) | h | h | h | h
          · exact hU.off c q hco (.inl h) hA
          · exact a1 (.inr (.inl (num_loc q h)))
          · exact hU.off c q hco (.inr h) hA
          · exact a1 (hstl q h)
          · exact hfix q hA h.fixed
          · exact a3 (rtB q h)
        · rcases hq with (h | h | h) | h | h
          · exact (hown.wr q (.inl h)).2.1 hc
          · exact (hown.wr q (.inr h)).2.1 hc
          · exact E.cell_src hw hc (src_iff.2 (rtB q h))
          · exact (hJ.job q (hU.cell q (.inl h))).2.2.2.2.2 _ hw hc
          · exact (hown.wr q (.inr h)).2.1 hc
        · obtain ⟨-, a1, a2, a3, a4, -⟩ := hsn q hq
          rcases h with (h | h) | h | h | h | ⟨b, h, h'⟩
          · exact a2 (.inl h)
          · exact a1 (.inr (.inl (num_loc q h)))
          · exact a3 h
          · exact a1 (hstl q h)
          · exact a2 (.inr h)
          · exact a4 ⟨b, hbt b h, h'⟩
        · have := hhu' q h
          rw [← Option.not_isSome, (hsn q hq).1] at this
          cases this
      · exact .inr h
  done c m0 tk md st _ hb := by
    obtain ⟨-, -, -, -, bs, line, ⟨hl, ht, -, -⟩, hbd⟩ := hb
    rcases hbd with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, rfl, h0, h1, h2, h3, h4⟩
    · exact absurd h (Nat.succ_ne_zero _)
    · exact absurd h (Nat.not_succ_le_self _)
    · exact ⟨h0, h1, h2, h3, h4, line, hl, ht⟩

end

/-- The GOT slot that `Once::call`'s prologue loads, at a dispatch of the pool: the pool's threads read it, so it is data memory that no claim writes. -/
theorem EntryAt.errno [Host] {D : Disp} (E : EntryAt D) (P : Placed D.S D.T D.stk D.σ D.m D.mem) (hnw : NoWrap (gotAddr "__errno_location") 8) {a : BitVec 64}
    (ha : NoWrap a 4) (hfix : ∀ q, InRange a 4 q → ¬ D.Fixed q) :
    Mapped D.mem (gotAddr "__errno_location") 8 ∧ NoWrap (gotAddr "__errno_location") 8 ∧ Apart a 4 (gotAddr "__errno_location") 8 ∧
      ∀ q, InRange (gotAddr "__errno_location") 8 q → ¬ D.Stacks q ∧ ¬ RtMem D.σ D.T D.lines D.mem q := by
  have ro : ∀ q, InRange (gotAddr "__errno_location") 8 q → ThreadRo q := fun q hq ↦ .inl (.inl ⟨_, by simp [threadSyms], hq⟩)
  have fx : ∀ q, InRange (gotAddr "__errno_location") 8 q → D.Fixed q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨E.there.two, ro q hq⟩))))))
  refine ⟨fun i hi ↦ P.mapped ((E.there.start E.there.two).1 _ (.inr (ro _ (inRange_ofNat hi (by decide))))), hnw, ?_, fun q hq ↦
    ⟨((E.ok P).fix q (fx q hq)).1, ((E.ok P).fix q (fx q hq)).2.1⟩⟩
  refine Classical.byContradiction fun hn ↦ ?_
  unfold Apart at hn
  unfold NoWrap at ha hnw
  by_cases h : a.toNat ≤ (gotAddr "__errno_location").toNat
  · exact hfix (gotAddr "__errno_location") (by unfold InRange; bv_omega) (fx _ (by unfold InRange; bv_omega))
  · exact hfix a (by unfold InRange; bv_omega) (fx _ (by unfold InRange; bv_omega))

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- **A dispatch of claims that allocate, keep blocks and share an `Once` cell**, from the opening of the dispatch to the end of the site's wait: a claim stops, or the
site is at `out` in a state of `I`, the wait over, and memory is as `CellReal` says. Premises of the entry: no byte of the hole is data memory (`hhu`), and the GOT
slot of `__errno_location` does not wrap around (`hew`). -/
theorem ClaimRunOnce.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {ids : Prop}
    {J : BitVec 64 → Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : ClaimRunOnce O rt S T tbs ids job cell J R W Q N stop m.dmem) (hU : OnceUse T job.tasks J O R W Q m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hfix : ∀ stk mem q, O.A q → ¬ (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem).Fixed q) (hhu : HoleUnmapped m.dmem)
    (hew : NoWrap (gotAddr "__errno_location") 8) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, CellReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False O W Q γ st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ CellReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False O
    W Q γ d) slot out priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet hA.stops fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · have E := hA.entry stk mem
    obtain ⟨X, Inv, fp, h⟩ := OnceJob.dispatch E P (ClaimRunOnce.onceJob (U := False)
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (E.ok P) ((hJ stk mem).bytes E (hA.pool stk mem) P) hU (hfix stk mem) hrun
      (E.errno P hew hU.noWrap fun q hq ↦ hfix stk mem q (.inl hq)) (E.hole P hhu) fun hid ↦ ⟨E.idsOk, fun w hw ↦ ⟨rfl, hnw hid w hw⟩⟩)
    exact ⟨X, Inv, fp, h⟩
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

#guard_axioms ClaimRunOnce.onceJob
#guard_axioms ClaimRunOnce.dispatch

end

end

end ProverAsm.Runtime
