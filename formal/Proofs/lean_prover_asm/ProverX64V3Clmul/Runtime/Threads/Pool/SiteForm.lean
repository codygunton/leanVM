import ProverX64V3Clmul.Runtime.Threads.Pool.ReplFeet
import ProverX64V3Clmul.Runtime.Threads.Pool.ReplSite
import ProverX64V3Clmul.Runtime.Threads.Pool.NextOpen
import ProverX64V3Clmul.Runtime.Threads.Pool.Openings
import ProverAsm.Runtime.X64.NoStop

/-!
# A dispatch site's form: its row, its state at the opening in two halves, and the one adapter (threads, step 2)

A site's dispatch theorem is a function of the pool's state at its
opening, `PoolAtOpen → SiteAtOpen → DispatchAt`; the window theorem (`Pool/WindowThm.lean`) supplies `PoolAtOpen`.

- `openVisits`, `SiteRow`, `SiteRow.Ok`: a site's row, read from its code. The directives the opening's checker visits
  (`SiteRow.visits`, the checker's own ways, `Open.ok`) are the one output with two uses: each is near an instruction
  (the opening's states off the library, `SeqOffLib.Open` as a row) and the only lock on the generation among them is
  the tail's (`OpenOnceGen`). Also the opening's tail and the wait off the library;
- `PoolAtOpen`, `SiteAtOpen`: the two halves of a site's state at its opening, the pool's (the window gives it) and the
  function's (the site gives it);
- `Open.dispatchAt_of`: **the one adapter** for the landed sites, the common body of each kit's `AtOpen.dispatchAtTo`
  (`ctx_ok_of`, `mem_of`, `sat_open`, `quietOpen_view`, `quietWait_of`) once, over the row: from the row's landed
  checks (`SiteRow.KitOk`, one `decide`: `open_check`, `open_fixed`, `open_pool`, the wait's known registers from the
  opening's finals, `wait_check`; no own slot), the two halves give `DispatchAt` at the row's view of the call
  (`SiteRow.view`).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.Site ProverAsm.Threads.DrainWalk ProverAsm.Threads.Start

/-! ## A site's row of code -/

/-- A locked instruction on `(%pR)`, the pool's base with no displacement: the generation (`lockGen` at `pR`). -/
def lockGenR (pR : Reg64) : Directive → Bool
  | .instr (.regular _ _ (.lock _ a)) => decide (a = { base := some (.reg pR), idx := none, disp := .int64 0 })
  | _ => false

/-- **The directives the opening's checker visits** from `(i, s)` within `n` steps: `Open.ok`'s ways, each directive
on them (with repeats), up to `drain`'s call or the loop's cut. -/
def openVisits (C : Open.Cert) (fin : Open.Vals) (f : List Directive) (h : Open.St) :
    Nat → Nat × Open.St → List Nat
  | 0, _ => []
  | n + 1, (i, s) =>
    if i = C.head ∧ s.ph ≠ .loop then [i]
    else i :: match Open.step C fin f i s with
      | .next l => l.flatMap (openVisits C fin f h n)
      | _ => []

/-- **A dispatch site's row**, read from its code: the function's code, the store of `0` to the entry word (`o`,
`QuietOpen`'s opening; the opening's tail starts at `o - 2`), the pool's register, the directive after `drain`'s call
(`ret`), the wait's length (`n`), the site's slots and the registers of known value at the wait (as SiteEnds'
`waitChecks`), the opening checker's certificate `C`, the slots holding the pool (`ps`) and its bound `M` (as the
site's `open_check`). -/
structure SiteRow where
  code : List Directive
  o : Nat
  pR : Reg64
  ret : Nat
  n : Nat
  offs : List Nat
  kn : List (Reg64 × Nat)
  C : Open.Cert
  ps : List Nat
  M : Nat

/-- The opening checker's state at the opening. -/
def SiteRow.start (P : SiteRow) : Open.St := Open.openSt P.pR P.ps P.C

/-- The checker's state at the wake loop's cut. -/
def SiteRow.head (P : SiteRow) : Open.St := Open.cutOf P.C P.code P.M P.o P.start

/-- The callee-saved registers at `drain`'s call. -/
def SiteRow.fin (P : SiteRow) : Open.Vals := Open.finalsOf P.C P.code P.M [] P.head

/-- **The directives the opening's checker visits**: the opening, the ways from it and from the loop's cut. -/
def SiteRow.visits (P : SiteRow) : List Nat :=
  P.o :: ((match Open.opening P.code P.o P.start with
    | some s₁ => openVisits P.C P.fin P.code P.head P.M (P.o + 1, s₁)
    | none => []) ++ openVisits P.C P.fin P.code P.head P.M (P.C.head, P.head))

/-- The directive past the wait. -/
def SiteRow.out (P : SiteRow) : Nat := P.ret + P.n

/-- The wait's directives. -/
def SiteRow.wait (P : SiteRow) : List Directive := (P.code.drop P.ret).take (P.n + 1)

/-- The checker's states of the wait. -/
def SiteRow.table (P : SiteRow) : List (Nat × Quiet.AS) :=
  Quiet.table P.pR P.offs P.wait P.n (Quiet.start P.kn)

/-- **A site's row checks**, one `decide` per site: the opening's tail at `o - 2` (`OpeningShape`); each directive the
opening's checker visits within two directives of an instruction (`SeqOffLib.Open`'s row), and no locked instruction
on the generation among them but the tail's at `o + 1` (`OpenOnceGen`'s row, `repl_lockGen` at any site); each state
of the wait within two directives of an instruction (`site0_q`'s `hIl`, `repl_wait_notLib` at any site). -/
def SiteRow.Ok (P : SiteRow) : Bool :=
  decide (OpeningShape P.code (P.o - 2) P.pR) &&
    P.visits.all (fun i ↦ instrNear P.code i &&
      (!lockGenR P.pR (P.code[i]?.getD (.label "")) || i == P.o + 1)) &&
    P.table.all fun x ↦ instrNear P.code (P.ret + x.1)

/-- The callee-saved registers (`Open.callee`) as a test. -/
def calleeB : Reg64 → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

theorem mem_callee {r : Reg64} (h : calleeB r = true) : r ∈ Open.callee := by
  cases r <;> simp_all [calleeB, Open.callee]

/-- **A site's kit checks**, one `decide` per site (each kit's `open_check`, `open_fixed`, `open_pool`,
`open_bit`, `wait_check`): `drain`'s call just before `ret`, no slot that the window uses and none holding the pool, the
opening's check from the row's start, its finals fixed, the pool one more in its register at the call, each register of
known value at the wait callee-saved and that value at the call, and the wait's check. The wait may read own slots. -/
def SiteRow.KitSlotsOk (P : SiteRow) : Bool :=
  P.ret == P.C.call + 1 && P.ps.isEmpty && P.C.rd.isEmpty && P.C.wr.isEmpty &&
    Open.check P.C P.fin P.code P.head P.M P.o P.start && P.fin.fixed P.C &&
    calleeB P.pR && decide (P.fin.regs.lookup P.pR = some (.var 1)) &&
    Sym.allRegs.all (fun r ↦ match P.kn.lookup r with
      | some v => calleeB r && decide (P.fin.regs.lookup r = some (.lit v))
      | none => true) &&
    Quiet.check P.pR P.offs P.wait P.n (Quiet.start P.kn)

/-- **A landed site's kit checks**: those, and no own slot. -/
def SiteRow.KitOk (P : SiteRow) : Bool := P.offs.isEmpty && P.KitSlotsOk

/-- The opening checker's context at the opening `o`: the pool `p`, the workers' array `wp`, the frame `F`, `S` bytes
of stack for the claims (each landed kit's `openCtx`). -/
def SiteRow.ctx [Kraken.Labels] (P : SiteRow) (S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64)
    (o : MachineData) : Open.Ctx where
  p := p
  wp := wp
  F := F
  T := T
  N := S + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem p 8)
  thr := thr
  C := P.C
  m := o

/-- **The sequential view of `drain`'s call** from the opening `o`: the generation one more, `Pool::entry` `0`, the
call's return address (each landed kit's `view`). -/
def SiteRow.view [Host] (P : SiteRow) (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData) :
    MachineData :=
  (P.ctx S T p wp F thr o).view P.fin (Host.addrOf (k + P.ret)) o

/-- The site's states between the opening and the call (each landed kit's `JO`). -/
def SiteRow.JO [Host] (P : SiteRow) (k S T : Nat) (p wp F : BitVec 64) (thr : Nat → BitVec 64) (o : MachineData)
    (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((P.ctx S T p wp F thr o).seen P.fin (Host.addrOf (k + P.ret)) o) P.fin P.code k P.head P.M r st

/-- The wait's context: the call entered at `m`, for the pool at `p`. -/
abbrev SiteRow.waitCtx (P : SiteRow) (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, P.pR, P.offs⟩

/-! ## The site's state at its opening, in two halves -/

/-- **The job's bytes apart from the dispatch's**: off `drain`'s stack, the numbers, the barred bytes and the runtime,
and the bytes its claims write (`Z`) none that the pool fixes (`SiteBytes` at any job). -/
structure JobBytes [Kraken.Labels] (J Z : BitVec 64 → Prop) (D : Disp) : Prop where
  off : ∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  fixed : ∀ q, Z q → ¬ D.Fixed q

/-- **The pool's half of a site's state at its opening** `o`, with `m` the sequential view of `drain`'s call: the
pool's and the runtime's state, which the window theorem gives (from `WinStart`, `WinSetup` and the `Late` change to
the real opening), not the site: the entry word closed and `exited` `0` at `o`, the runtime and the pool's blocks
there, the array's words, the pool not wrapping, the dispatcher's cell and the cells' GOT, and at `m` the runtime, the
scratches, `drain`'s stack off the runtime, `PoolThere`, `BarFix` and the job's bytes apart (`JobBytes`). These are
the 14 fields of the landed kits' `AtOpen` that are not the function's. -/
structure PoolAtOpen [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (p wp : BitVec 64) (job : Job) (J Z : BitVec 64 → Prop)
    (o : MachineState) (m : MachineData) : Prop where
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 v
  exited : WordAt o.data.dmem (p + BitVec.ofNat 64 poolExited) 8 0
  rtO : RtAt rt σ o.data.dmem
  live : PoolLive σ p wp T o.data.dmem
  array : WordAt o.data.dmem (p + BitVec.ofNat 64 poolWorkers) 8 wp.toNat ∧
    WordAt o.data.dmem (p + BitVec.ofNat 64 poolWorkersLen) 8 T
  poolN : NoWrap p poolBytes ∧ NoWrap wp (workerBytes * T) ∧ Apart p poolBytes wp (workerBytes * T)
  cellEq : cell = tbs 0 + addrOf workerIdDtpoffLabel
  cells : CellsGot T tbs off
  rtAt : RtAt rt σ m.dmem
  tls : TlsScratch σ T tbs off lines m.dmem
  loc : ∀ q, scratchRet m (S + drainFrame) q → OffRt σ T tbs off lines q ∧ GotApart q 1
  there : PoolThere S T tbs off cell σ lines job wp m
  bar : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    BarFix (dispOf rt S T tbs off job cell σ lines 0 m slot (fun _ ↦ False) AtStop stk mem)
  bytes : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem,
    JobBytes J Z (dispOf rt S T tbs off job cell σ lines 0 m slot (fun _ ↦ False) AtStop stk mem)

/-- **The function's half of a site's state at its opening** `o` (the row's `o`), with `m` the sequential view of
`drain`'s call: what the site's sequential proof up to its opening gives. Its place, its frame `F` in RSP and room
below it, the pool `p` in the row's register, DF clear, the runtime's budget within the claims' stack, room on the
counter (`CounterRoom`), `drain`'s precondition at `m`, its stack and frame mapped, and the job's memory at `m`
(`JobAt`). These are the 12 fields of the landed kits' `AtOpen` that are the function's. -/
structure SiteAtOpen [Host] (P : SiteRow) (k : Nat) (rt : Runtime) (S T : Nat) (cell p F : BitVec 64) (job : Job)
    (JobAt : DataMem → Prop) (o : MachineState) (m : MachineData) : Prop where
  pc : o.pc = Host.addrOf (k + P.o)
  rsp : reg o.data .rsp = F
  pool : reg o.data P.pR = p
  df : o.data.df = false
  room : S + drainFrame + 8 ≤ F.toNat
  budget : rt.budget ≤ S + drainFrame
  tasks : CounterRoom T job.tasks 0
  pre : DrainPre S T job cell 0 0 m
  stk : ∀ q, InRange (F - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q → (o.data.dmem.get? q).isSome
  top : ∀ q, InRange F 8 q → (o.data.dmem.get? q).isSome
  jobAt : JobAt m.dmem

/-- `SiteRow.KitSlotsOk`'s parts. -/
structure SiteRow.Kit (P : SiteRow) : Prop where
  ret : P.ret = P.C.call + 1
  ps : P.ps = []
  rd : P.C.rd = []
  wr : P.C.wr = []
  check : Open.check P.C P.fin P.code P.head P.M P.o P.start = true
  fixed : P.fin.fixed P.C = true
  callee : P.pR ∈ Open.callee
  pool : P.fin.regs.lookup P.pR = some (.var 1)
  kn : ∀ r v, P.kn.lookup r = some v → r ∈ Open.callee ∧ P.fin.regs.lookup r = some (.lit v)
  quiet : Quiet.check P.pR P.offs P.wait P.n (Quiet.start P.kn) = true

theorem SiteRow.kit_of {P : SiteRow} (h : P.KitSlotsOk = true) : P.Kit := by
  simp only [SiteRow.KitSlotsOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hret, hps⟩, hrd⟩, hwr⟩, hc⟩, hfix⟩, hcal⟩, hpool⟩, hkn⟩, hq⟩ := h
  refine ⟨hret, hps, hrd, hwr, hc, hfix, mem_callee hcal, hpool, fun r v hv ↦ ?_, hq⟩
  have := List.all_eq_true.mp hkn r (Sym.mem_allRegs r)
  rw [hv] at this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨mem_callee this.1, this.2⟩

end ProverAsm.Threads.Pool

namespace ProverAsm.Runtime.Open

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads.Pool

section
variable [Host] {P : SiteRow} {k : Nat} {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {cell : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {p wp F : BitVec 64} {job : Job}
  {J Z : BitVec 64 → Prop} {JobAt : DataMem → Prop} {o : MachineState}

omit [Host] in
/-- **The pool's bytes with the site's own slots**: a slot that the site keeps (`Disp.SlotsOk`) is one more byte that no
claim writes, and it is off `drain`'s stack and the runtime. -/
theorem barFix_slots [Kraken.Labels] {m : MachineData} {slot none : BitVec 64 → Prop} {st₁ st₂ : MachineState → Prop} {stk : Nat → BitVec 64} {mem : DataMem}
    (h : BarFix (dispOf rt S T tbs off job cell σ lines 0 m none (fun _ ↦ False) st₁ stk mem))
    (hs : (dispOf rt S T tbs off job cell σ lines 0 m slot (fun _ ↦ False) st₂ stk mem).SlotsOk) :
    BarFix (dispOf rt S T tbs off job cell σ lines 0 m slot (fun _ ↦ False) st₂ stk mem) := by
  refine ⟨h.bar, ?_, h.got⟩
  rintro q (h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1)
  · exact h.fix q (.inl h1)
  · exact h.fix q (.inr (.inl h1))
  · exact h.fix q (.inr (.inr (.inl h1)))
  · exact h.fix q (.inr (.inr (.inr (.inl h1))))
  · exact h.fix q (.inr (.inr (.inr (.inr (.inl h1)))))
  · exact h.fix q (.inr (.inr (.inr (.inr (.inr (.inl h1))))))
  · exact h.fix q (.inr (.inr (.inr (.inr (.inr (.inr (.inl h1)))))))
  · obtain ⟨a, b, -, -, ⟨c, -, d⟩, -⟩ := hs q (.inl h1)
    refine ⟨fun hx ↦ b ?_, fun hx ↦ ?_, fun w hw hx ↦ d w hw (.inl hx)⟩
    · unfold scratch at hx; unfold scratchRet; unfold InRange at hx ⊢; omega
    · rcases hx with hx | hx | ⟨w, hw, hx⟩
      · exact c hx
      · have a : (m.dmem.get? q).isSome := a
        have hx : (m.dmem.get? q).isNone := hx
        rw [← Option.not_isSome, a] at hx
        cases hx
      · exact d w hw (.inr hx)

/-- **The one adapter**: a site, its row's kit checks holding (`SiteRow.KitSlotsOk`), is a dispatch for the pool's
contract from its opening to the end of its wait, for any set of stops `Stp` a dispatch may have, given the pool's
half (`PoolAtOpen`, the window's) and the function's half (`SiteAtOpen`, the site's) at the row's view of the call.
The common body of each kit's `AtOpen.dispatchAtTo`. Where the site's wait reads own slots, they are in the frame (`hfr`) and the site
keeps them (`hsl`). -/
theorem dispatchAt_slots {Stp : MachineState → Prop} (hStp : StopsOk Stp) (hP : P.KitSlotsOk = true)
    (hp : NativeRustcX64.Placed P.code k) (hfr : ∀ x ∈ P.offs, F.toNat + x + 8 ≤ 2 ^ 64)
    (hsl : ∀ stk mem, (dispOf rt S T tbs off job cell σ lines 0 (P.view k S T p wp F σ.thr o.data)
      (P.waitCtx p (P.view k S T p wp F σ.thr o.data)).Slot (fun _ ↦ False) Stp stk mem).SlotsOk)
    (hA : PoolAtOpen rt S T tbs off cell σ lines p wp job J Z o (P.view k S T p wp F σ.thr o.data))
    (h : SiteAtOpen P k rt S T cell p F job JobAt o (P.view k S T p wp F σ.thr o.data)) :
    DispatchAt rt S T tbs off job cell σ lines wp o (P.view k S T p wp F σ.thr o.data)
      (P.waitCtx p (P.view k S T p wp F σ.thr o.data)).Slot (fun _ ↦ False) (Host.addrOf (k + P.out))
      (P.JO k S T p wp F σ.thr o.data) (Quiet.Inv (P.waitCtx p (P.view k S T p wp F σ.thr o.data)) (k + P.ret) P.table)
      Stp := by
  have hk := SiteRow.kit_of hP
  let KO := P.ctx S T p wp F σ.thr o.data
  let m := P.view k S T p wp F σ.thr o.data
  have hvr := Open.viewRegs_get (K := KO) (fin := P.fin) o.data.regs
  have hdi : reg m .rdi = p := hvr.1
  have hsp : rspOf m = F - 8#64 := hvr.2.1
  have hret : retOf m = Host.addrOf (k + P.ret) := Open.view_ret
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → P.fin.regs.lookup r = some v →
      reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hpR : reg m P.pR = p := hmr P.pR (.var 1) hk.callee hk.pool
  have hal : p.toNat % 128 = 0 := by rw [← hdi]; exact hA.there.align
  obtain ⟨hpn, hwn, hap⟩ := hA.poolN
  have hown0 : KO.C.own = [] := by
    show P.C.rd ++ P.C.wr = []
    rw [hk.rd, hk.wr]; rfl
  have hno : ∀ o, ¬ o ∈ KO.C.own := fun o ho ↦ by rw [hown0] at ho; cases ho
  have hown : ∀ q, ¬ KO.In .own q := fun q ⟨_, ho, _⟩ ↦ hno _ ho
  have hK : KO.Ok := Open.ctx_ok_of (K := KO) hA.rtO hA.there hdi hsp rfl rfl hap (fun q hq ↦ (hA.loc q hq).2) h.room
    (fun _ ho ↦ (hno _ ho).elim) (fun _ ho ↦ (hno _ ho).elim) fun q hq ↦ absurd hq (hown q)
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hwn; omega
  have hMem : Open.Mem KO o.data.dmem :=
    Open.mem_of hA.rtO hA.live rfl hTb hA.array.1 hA.array.2 (fun q hq ↦ absurd hq (hown q)) h.stk h.top
  have hgen : Open.Bytes o.data.dmem p 8 KO.g0 := by
    have hw : WordAt o.data.dmem p 8 (wordOf o.data.dmem p 8) :=
      ⟨fun i hi ↦ hMem.map .pool _ (inRange_ofNat (n := 640) (by omega) (by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hrd : ∀ o, ¬ o ∈ KO.C.rd := fun o ho ↦ by
    rw [show KO.C.rd = [] from hk.rd] at ho; cases ho
  have hwr : ∀ o, ¬ o ∈ KO.C.wr := fun o ho ↦ by
    rw [show KO.C.wr = [] from hk.wr] at ho; cases ho
  have hSat : Open.Sat KO 0 1#64 P.start o.data := by
    unfold SiteRow.start
    rw [hk.ps]
    exact Open.sat_open (K := KO) (pR := P.pR) (ps := []) hMem h.rsp h.pool rfl hgen (fun _ ho ↦ (hrd _ ho).elim)
      (fun _ ho ↦ absurd ho List.not_mem_nil) h.df
  have hfrag : Quiet.Frag P.code k := by
    have := Quiet.Frag.of_placed hp 0 P.code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  have hKF : (P.waitCtx p m).sp = F := by
    show rspOf m + 8#64 = F
    rw [hsp, BitVec.sub_add_cancel]
  have hin : ∀ x ∈ P.offs, ∀ i < 8, (P.waitCtx p m).Slot (F + BitVec.ofNat 64 x + BitVec.ofNat 64 i) := fun x hx i hi ↦
    ⟨x, hx, by rw [hKF]; exact inRange_ofNat hi (by decide)⟩
  have hF16 : KO.F.toNat % 16 = 0 := by
    have h1 := h.pre.2.1
    have h2 := h.room
    rw [hsp, BitVec.toNat_sub] at h1
    show F.toNat % 16 = 0
    simp only [BitVec.toNat_ofNat] at h1
    omega
  have hcall : k + KO.C.call + 1 = k + P.ret := by
    show k + P.C.call + 1 = k + P.ret
    rw [hk.ret, Nat.add_assoc]
  have hopen := Open.quietOpen_view (K := KO) (σ := σ) (slot := (P.waitCtx p m).Slot) (priv := fun _ ↦ False) hfrag hK
    hk.check hk.fixed h.pc hSat rfl rfl h.budget hal hF16 (fun q ⟨_, ho, _⟩ ↦ (hrd _ ho).elim)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ (hwr _ ho).elim⟩) hA.shut
  rw [hcall] at hopen
  have hpne : P.pR ≠ .rsp := fun e ↦ by
    have := hk.callee
    rw [e] at this
    simp [Open.callee] at this
  have hKok : (P.waitCtx p m).Ok := ⟨hpR, hpne, by
    show p.toNat + (poolExited + 8) ≤ 2 ^ 64
    unfold NoWrap poolBytes at hpn
    unfold poolExited
    omega, fun x hx ↦ ?_, fun x hx i hi ↦ ?_, fun x hx ↦ ?_⟩
  rotate_left
  · have hx : x ∈ P.offs := hx
    have := hfr x hx
    rw [hKF, show (F + BitVec.ofNat 64 x).toNat = F.toNat + x from Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hKF]
    exact (hsl (fun _ ↦ 0) ∅ _ (.inl (hin x hx i hi))).1
  · rw [hKF]
    refine ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hx' ↦ ?_)
    refine (hsl (fun _ ↦ 0) ∅ _ (.inl ⟨x, hx, by rw [hKF]; exact hx'⟩)).2.2.2.1 (.inl ?_)
    show InRange (reg m .rdi) poolBytes _
    rw [hdi, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_ofNat (by have : poolEntry = 256 := rfl; unfold poolBytes; omega) (by decide)
  have hquiet : QuietWait Host.exe p (P.waitCtx p m).Slot m (P.JO k S T p wp F σ.thr o.data)
      (Host.addrOf (k + P.out)) (Quiet.Inv (P.waitCtx p m) (k + P.ret) P.table) := by
    rw [show k + P.out = k + P.ret + P.n from (Nat.add_assoc _ _ _).symm]
    refine Quiet.quietWait_of (K := P.waitCtx p m) (o := P.n) (kn := P.kn) (Quiet.Frag.of_placed hp P.ret (P.n + 1))
      hKok (Open.saved_of (K := KO.seen P.fin (Host.addrOf (k + P.ret)) o.data) (by
        show (reg m .rdi).toNat % 128 = 0
        rw [hdi]; exact hal) hvr.1 hvr.2.1) (fun r v hv ↦ ?_) hret hk.quiet
    obtain ⟨hr, hl⟩ := hk.kn r v hv
    exact hmr r (.lit v) hr hl
  exact {
    pre := h.pre
    cellEq := hA.cellEq
    rtAt := hA.rtAt
    tls := hA.tls
    cells := hA.cells
    loc := fun q hq ↦ (hA.loc q hq).1
    there := hA.there
    room := h.tasks
    entry0 := by rw [hdi]; exact (Open.view_entry hK).wordAt (by decide)
    exited0 := by
      rw [hdi]
      refine hA.exited.of_agree fun i hi ↦ Open.viewMem_off fun hs ↦ ?_
      have hin : KO.In .pool (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := by
        show InRange p poolBytes _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_ofNat (by unfold poolExited poolBytes; omega) (by decide)
      rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
      · exact (hwr _ ho).elim
      · have hs : InRange (p + BitVec.ofNat 64 256) 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := hs
        unfold NoWrap poolBytes at hpn; unfold InRange poolExited at hs; bv_omega
      · have hs : InRange p 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := hs
        unfold NoWrap poolBytes at hpn; unfold InRange poolExited at hs; bv_omega
      · refine (hA.there.far (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i)
          (.inl ⟨hA.there.two, .inl (by rw [hdi]; exact hin)⟩)).2 ?_
        have hs : InRange (F - 8#64) 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := hs
        have hr := h.room
        unfold scratchRet; rw [hsp]
        unfold InRange at hs ⊢
        have := F.isLt
        bv_omega
    opened := ⟨_, hopen⟩
    quiet := by rw [hdi]; exact hquiet
    stops := hStp
    slots := hsl
    pool := fun stk mem ↦ barFix_slots (hA.bar (fun _ ↦ False) (fun _ ↦ id) stk mem) (hsl stk mem) }

/-- `dispatchAt_slots` for a site with no own slot (`SiteRow.KitOk`). -/
theorem dispatchAt_of {Stp : MachineState → Prop} (hStp : StopsOk Stp) (hP : P.KitOk = true)
    (hp : NativeRustcX64.Placed P.code k)
    (hA : PoolAtOpen rt S T tbs off cell σ lines p wp job J Z o (P.view k S T p wp F σ.thr o.data))
    (h : SiteAtOpen P k rt S T cell p F job JobAt o (P.view k S T p wp F σ.thr o.data)) :
    DispatchAt rt S T tbs off job cell σ lines wp o (P.view k S T p wp F σ.thr o.data)
      (P.waitCtx p (P.view k S T p wp F σ.thr o.data)).Slot (fun _ ↦ False) (Host.addrOf (k + P.out))
      (P.JO k S T p wp F σ.thr o.data) (Quiet.Inv (P.waitCtx p (P.view k S T p wp F σ.thr o.data)) (k + P.ret) P.table)
      Stp := by
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp hP
  have h0 := List.isEmpty_iff.mp h0
  have hn : ∀ x, ¬ x ∈ P.offs := fun x hx ↦ by rw [h0] at hx; cases hx
  exact dispatchAt_slots hStp h1 hp (fun x hx ↦ (hn x hx).elim)
    (fun _ _ q hq ↦ hq.elim (fun ⟨_, hx, _⟩ ↦ (hn _ hx).elim) False.elim) hA h

end

end ProverAsm.Runtime.Open
