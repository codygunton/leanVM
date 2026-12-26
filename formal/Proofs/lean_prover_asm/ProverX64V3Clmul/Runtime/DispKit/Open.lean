module

public import ProverX64V3Clmul.Runtime.DispKit.Inl
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# Inline pool dispatches: up to the opening store (x86-64)

`drain`'s contract (`DrainSpecMachine`) starts at the instruction that opens the dispatch, `movq $0, 256(pool)`, and ends where
the site's wait for the workers ends. This module takes a site to that instruction.

From `POOL`'s test (`AtPool`, two tasks and two threads) a site's code takes the dispatch lock and writes the job's words,
the counter and `exited` `0`, and all its frame's slots, before it opens the dispatch. So the walk (`lockS`) stops at the
opening store `op`: its leaves pass `leavesOk (openGood …) lockBad`, and `open_step` gives `AtOpenK`. What the site does from
there to the end of its wait is the window's (`QuietOpen`, `QuietWait`), not the kit's.

`OpenCode` is a site's data on the pool's path: this walk and the release from the end of the wait (`un`) to `K.done`. It takes
the place of `DispCode`'s lock, wake loop, call and `CLOSED` loop.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten apart_of_not_inRange apart_symm)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

/-- The `Pool`'s offsets that a site writes before it opens the dispatch: the counter, `exited`, the job's words and the
dispatch lock's futex word. -/
def OpenOff (i : Nat) : Prop := (128 ≤ i ∧ i < 136) ∨ (384 ≤ i ∧ i < 392) ∨ (512 ≤ i ∧ i < 540)

/-- **The walk's good leaf**, at the opening store `op`: RSP region `0`'s `16`; `pR` the `Pool`; writes in the frame and the
`Pool` only; in the `Pool` only at `OpenOff`, the job's words, the counter and `exited` `0` and the lock `1`; in the frame only
the calls' slot and the slots the head did not write, those with their values (`lockSlotOk`); the head's slots unwritten; the
registers `kr` kept but the lock's (`DispSite.lockRegs`), which hold the lock's address. -/
def openGood (K : DispSite) (rs : List (Reg64 × Sym)) (pR : Reg64) (kr : List Reg64) (op : Nat) (lf : Leaf) : Bool :=
  let S := lf.S
  decide (lf.stop = .at op) && decide (S.reg .rsp = some (.ptr 0 16)) &&
    decide (S.reg pR = some (.load 1 0 8)) && writesIn [0, 3] S &&
    keepsOff 3 640 [(128, 136), (384, 392), (512, 540)] S.mem &&
    wroteAt 3 512 8 K.dataSym S.mem && wroteAt 3 520 8 (.label K.vt) S.mem &&
    wroteAt 3 528 8 K.nC S.mem && wroteAt 3 128 8 (.lit 0) S.mem &&
    wroteAt 3 384 8 (.lit 0) S.mem && wroteAt 3 536 4 (.lit 1) S.mem &&
    keepsOff 0 K.fsz ((0, 16) :: K.lslots.map fun s ↦ (s.1, s.1 + s.2.1)) S.mem &&
    K.lslots.all (fun s ↦ decide (s.2.1 = 8 ∨ s.2.2 = .zero) && lockSlotOk K rs s S.mem) &&
    K.hslots.all (fun s ↦ unwritten 0 s.1 s.2.1 S.mem) &&
    keepsAll S (kr.filter fun x ↦ !regIn K.lockRegs x) &&
    K.lockRegs.all (fun x ↦ decide (S.reg x = DVal.lock.lockSym))

/-- **The site's `callRegs`**: each kept (`kr`) and named by the head's walk (`rs`), or one of the
registers that hold the lock (`DispSite.lockRegs`, with `.lock`). -/
def callRegsOk (K : DispSite) (rs : List (Reg64 × Sym)) (kr : List Reg64) : Bool :=
  K.callRegs.all fun r ↦ kr.any (fun x ↦ decide (x = r.1)) &&
    match r.2.headSym K with
    | some s => rs.any fun q ↦ decide (q = (r.1, s))
    | none => decide (r.2 = .lock) && regIn K.lockRegs r.1

/-- The job's environment word lies in the frame above the calls' slot. -/
def dataOk (K : DispSite) : Bool := decide (16 ≤ K.data ∧ K.data + 8 ≤ (K.fsz - 8))

/-- The registers at the opening store: those of `POOL`'s test (`v`), but the lock's registers `lR` hold its address `a`. -/
def openV (v : Reg64 → BitVec 64) (lR : List Reg64) (a : BitVec 64) (r : Reg64) : BitVec 64 := bif regIn lR r then a else v r

section
variable [Kraken.Labels]

/-- **A site's walks on the pool's path**, `rs` the registers its head's walk names: from `POOL`'s test (`pool`) to the opening
store (`op`), the `Pool` in `pR`, `kr` kept; and the release, from the end of the site's wait (`un`) to `K.done`, with `lk` the
lock's address in the frame slot at `lockO` (else computed from `pR`); the site's numbers' checks. -/
structure OpenCode (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) (pool : Nat) where
  jt : List (Nat × Nat)
  cuts : List Nat
  pR : Reg64
  kr : List Reg64
  op : Nat
  lvO : List Leaf
  wO : run code jt cuts pool (lockS K.fsz) = some lvO
  okO : leavesOk (openGood K rs pR kr op) lockBad lvO = true
  un : Nat
  lockO : Nat
  lk : Bool := true
  lvU : List Leaf
  wU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU
  okU : leavesOk (unlockGood K kr) unlockBad lvU = true
  okCR : callRegsOk K rs kr = true
  okData : dataOk K = true
  okN : nOk K rs = true
  okSl : slotsOk K = true
  okHs : hslotsOk K = true
  okIt : itOk K kr = true
  okLo : (!lk || decide ((lockO, 8, DVal.lock) ∈ K.slots)) = true
  okCs : (pR :: kr).all (fun r ↦ calleeSaved r) = true
  /-- The registers that hold the lock (`DispSite.lockRegs`): each one the end of the wait knows to hold it (`(r, .lock)` among
  `callRegs`, `r` among `kr`), none a register the head's walk names. -/
  okLR : (K.lockRegs.all fun x ↦ knDrain K kr x .lock && rs.all fun q ↦ decide (q.1 ≠ x)) = true := by decide

end

section
variable [Host]

/-- **Memory at the opening store**, from the head's `d0`, `n` tasks: `PubKeep` with every slot; the `Pool` the head's off
`OpenOff`; the workers' array the head's; the job's words, the counter and `exited` `0`, the lock taken. -/
structure OpenMemK (K : DispSite) (c : DispCtx) (n : Nat) (d0 : MachineData) (d : DataMem) : Prop where
  keep : PubKeep K c K.slots d0 d
  pool : ∀ i < poolBytes, ¬ OpenOff i →
    d.get? (c.X.p + BitVec.ofNat 64 i) = d0.dmem.get? (c.X.p + BitVec.ofNat 64 i)
  arr : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d.get? q = d0.dmem.get? q
  data : WordAt d (c.X.p + BitVec.ofNat 64 poolJob) 8 (K.e c).toNat
  vt : WordAt d (c.X.p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf K.vt).toNat
  tasks : WordAt d (c.X.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  counter : WordAt d (c.X.p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (c.X.p + BitVec.ofNat 64 ProverAsm.Runtime.poolExited) 8 0
  lock : WordAt d (c.X.p + BitVec.ofNat 64 poolDispatchLock) 4 1

/-- **At the opening store** (`op`): two threads at least; RSP region `0`'s `16`, the direction flag clear, `pR` the `Pool`, the
registers `kr` at `v`; memory `OpenMemK`. -/
structure AtOpenK (K : DispSite) (k : Nat) (c : DispCtx) (pR : Reg64) (kr : List Reg64) (op n : Nat) (d0 : MachineData)
    (v : Reg64 → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + op)
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  pool : reg st.data pR = c.X.p
  kept : ∀ r ∈ kr, reg st.data r = v r
  mem : OpenMemK K c n d0 st.data.dmem

end

end

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The dispatch lock and the job's words**: from `POOL`'s test with two tasks and two threads, to the opening store. -/
theorem open_step {pool : Nat} (hp : Placed code k)
    {sh : MachineState} (hh : AtHeadK K k c σc lines n sh)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} {pR : Reg64} {kr : List Reg64} {op : Nat}
    (hw : run code jt cuts pool (lockS K.fsz) = some lv)
    (hok : leavesOk (openGood K rs pR kr op) lockBad lv = true) (hn : nOk K rs = true)
    (hsl : slotsOk K = true) {st : MachineState} (h : AtPool K pool rs k c n sh.data st) :
    Eventually (step1 Host.exe)
      (AtOpenK K k c pR kr op n sh.data
        (openV (fun r ↦ reg st.data r) K.lockRegs (c.X.p + BitVec.ofNat 64 poolDispatchLock))) st := by
  have hI := hh.inv
  have hT := h.T2
  have PP := hI.pool hT
  have hpa := PP.pool
  set d0 := sh.data with hd0
  have hf := hI.fr
  have htop := hf.top
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines d0.dmem q := fun q hq ↦
    hI.stackX q ((hI.fr.frame_stk hq))
  have hpool : ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ h.pool q hT hq
  have hstat : ∀ q, ProverX64V3Clmul.Runtime.Statics q → st.data.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ by
      obtain ⟨a, b, e⟩ := statics_shared hI hT hq
      exact h.keep.shared hI a b e
  have inR : ∀ {a : BitVec 64} {N o i : Nat}, o + i < N → N < 2 ^ 64 →
      InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h1 h2 ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ProverX64V3Clmul.Runtime.inRange_add h2 h1
  have hPSt : ∀ {o i : Nat}, o + i < 12 →
      ProverX64V3Clmul.Runtime.Statics (addrOf poolLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h1 ↦ .inr (.inl (inR h1 (by decide)))
  have hGS : ∀ i < 8, ProverX64V3Clmul.Runtime.Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hPm : ∀ i < poolBytes, InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have wPool : ∀ {o n v : Nat}, o + n ≤ poolBytes → WordAt d0.dmem (c.X.p + BitVec.ofNat 64 o) n v →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 o) n v := fun hon hw ↦
    hw.of_agree fun i hi ↦ hpool _ ⟨hT, .inl (inR (by omega) (by decide))⟩
  -- The lock's environment.
  set env := lockEnv K c st.data with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ h.keep.kept _ (hI.stkMapped _ (hf.frame_stack hi)), hf.frame_nw⟩,
        ⟨fun i hi ↦ h.keep.kept _ (ProverX64V3Clmul.Runtime.PoolAt.staticMapped hpa i hi), hI.pub.poolNw⟩,
        ⟨fun i hi ↦ h.keep.kept _ ((ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).1 i hi), hI.pub.panicNw⟩,
        ⟨fun i hi ↦ h.keep.kept _ ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1 i hi), (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz (addrOf poolLabel) 12 :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inr (.inl (by
          have := hPSt (o := 0) (i := i) (by omega); rwa [BitVec.add_zero] at this)))
    have h02 : Apart c.base K.fsz (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inr (.inl (hGS i hi)))
    have h03 : Apart c.base K.fsz c.X.p 640 :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦
        hS0 _ hin (.inl (.inl ⟨hT, hT, .inl (hPm i hi)⟩))
    have h31 : Apart c.X.p 640 (addrOf poolLabel) 12 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        PP.not_statics ⟨hT, .inl hin⟩ (by
          have := hPSt (o := 0) (i := i) (by omega); rwa [BitVec.add_zero] at this)
    have h32 : Apart c.X.p 640 (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
        PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, lockEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = c.X.p := by
    rw [eval_load (v := c.X.p.toNat) (by
      show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 c.X.p.toNat
      rw [BitVec.add_zero]
      refine hpa.1.of_agree fun i hi ↦ ?_
      have := hstat _ (hPSt (o := 0) (i := i) (by omega))
      rwa [BitVec.add_zero] at this), ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match env (lockS K.fsz) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show env.load 1 0 8 = c.X.p + BitVec.ofInt 64 0
      rw [hLp, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 :=
    eval_load (hpa.2.1.of_agree fun i hi ↦ hstat _ (hPSt (o := 8) (by omega)))
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact (ProverX64V3Clmul.Runtime.PoolAt.noPanic hpa).of_agree fun i hi ↦ hstat _ (hGS i hi))
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.lock hpa))
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 :=
    eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.poison hpa))
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 c.X.T :=
    eval_load (wPool (by decide) (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).2)
  have h24 : 24 * c.X.T < 2 ^ 64 := ProverX64V3Clmul.Runtime.mul24_lt (by
    have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : c.X.T < 2 ^ 64 := by omega
  have e24 : wBytes.eval env = BitVec.ofNat 64 (24 * c.X.T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, ProverX64V3Clmul.Trace.shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.mul_apply,
      ProverX64V3Clmul.Trace.add_ofNat_apply]
    congr 1
    omega
  have and64 : ∀ a : BitVec 64, BinOp.apply .and .W64 a a = a := fun a ↦ by
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  have hbad : ∀ cc ∈ lockBad, cc.1.eval env = !cc.2 := by
    intro cc hcc
    simp only [lockBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
        (BitVec.ofNat 64 0)) = false
      rw [hLonce]; decide
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
      rw [hLpanic]; decide
    · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
        (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
      rw [hLpoison]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
        (BitVec.ofNat 64 0) = false
      rw [hLlen, and64, ProverX64V3Clmul.Trace.eq_apply hTlt (by decide)]
      simp only [decide_eq_false_iff_not]; omega
    · show (!CmpOp.apply .eq .W64 (wBytes.eval env) (BitVec.ofNat 64 24)) = true
      rw [e24, ProverX64V3Clmul.Trace.eq_apply h24 (by decide)]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
      rw [hLlock]; decide
  -- The good leaf.
  refine walk_cases hp hw hwf (leavesOk_retOk hok) h.pc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good hok hbad hlf hcs
  simp only [openGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hstop, hsp⟩, hpR⟩, hwi⟩, hpw⟩, w512⟩, w520⟩, w528⟩, w128⟩, w384⟩, w536⟩, hfw⟩, hls⟩,
    hhs⟩, hkr⟩, hlr⟩ := hg
  rw [hstop] at hpc'
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb3 : env.regions[3]? = some (c.X.p, 640) := rfl
  -- A byte of a region no write covers is as before.
  have rbyte : ∀ {r : Nat} {b : BitVec 64} {sz : Nat}, env.regions[r]? = some (b, sz) →
      ∀ {i : Nat}, i < sz → findWrite r i lf.S.mem = none →
        st'.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun hb i hi hn ↦ by
      have := hm'.mem _ _ _ hb i hi
      unfold memByte at this
      rw [hn] at this
      exact this
  have hout : ∀ q, ¬ InRange c.base K.fsz q → ¬ InRange c.X.p 640 q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q h0 h3 ↦
    get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb3] at hb; cases hb; exact h3 hin
  have hw8 : ∀ {o : Nat} {v : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
      env.regions[rr]? = some (b, sz) → o + 8 ≤ sz → wroteAt rr o 8 v lf.S.mem = true →
      WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun hb ho hw ↦ ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb ho (wroteAt_get hw))
  have hkd' : Kept d0.dmem st'.data.dmem := fun q hq ↦ hm'.kept_ro hwf q (h.keep.kept q hq)
  -- The task count.
  have hnS : K.nC.eval env = BitVec.ofNat 64 n :=
    (headSym_eval hI hsl ((Bool.and_eq_true _ _).mp hn).1 h.keep h.regs (fun _ ↦ rfl)
      (Env.base_eq hb0) rfl).trans hh.cnt
  have hnLt := hh.nLt
  refine .done _ ⟨hpc', hT, (hm'.regs .rsp _ hsp).trans (by
      show c.base + BitVec.ofInt 64 16 = c.base + 16#64
      rfl), hm'.df.trans h.df, (hm'.regs pR _ hpR).trans hLp,
    fun r hr ↦ ?_, ?_⟩
  · -- `kr` kept but the lock's registers, which hold the lock
    unfold openV
    by_cases hl : r ∈ K.lockRegs
    · rw [regIn_iff.mpr hl, Bool.cond_true]
      have hrl : lf.S.reg r = some (.bin .add .W64 (.load 1 0 8) (.lit 536)) :=
        of_decide_eq_true (List.all_eq_true.mp hlr r hl)
      refine (hm'.regs r _ hrl).trans ?_
      show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
      rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl
    · rw [regIn_false hl, Bool.cond_false]
      exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkr
        (List.mem_filter.mpr ⟨hr, by rw [regIn_false hl]; rfl⟩)
  -- Memory.
  have hitF : ¬ InRange c.base K.fsz c.X.it := fun hin ↦ hS0 _ hin (shared_it rfl)
  have hitP : ¬ InRange c.X.p 640 c.X.it := fun hin ↦ PP.itApart ⟨hT, .inl hin⟩
  refine ⟨⟨hkd', fun q hq ↦ ?_, (hout _ hitF hitP).trans h.keep.it, fun q hq hin ↦ ?_,
    fun s hs ↦ ?_⟩, fun i hi hn ↦ ?_, fun q hq ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- same
    refine (hout q (fun h0 ↦ hq (.inr (.inl h0))) fun h3 ↦ hq (.inr (.inr (.inl ⟨hT, hT, .inl h3⟩)))).trans
      (h.keep.same q hq)
  · -- the frame off `DispW`
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    refine (rbyte hb0 hj (keepsOff_none hfw hj ?_)).trans (h.keep.frame _ hq hin)
    intro ab hab hj'
    simp only [List.mem_cons, List.mem_map] at hab
    rcases hab with rfl | ⟨s, hs, rfl⟩
    · exact hq (.inr (.inl (inRange_of_lt _ hj'.2)))
    · exact hq (.inr (.inr (.inl ⟨s, (List.mem_filter.mp hs).1,
        inRange_of_off hj'.1 hj'.2 (by omega)⟩)))
  · -- the slots
    have hsl' := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at hsl'
    by_cases hh' : s ∈ K.hslots
    · have hun := List.all_eq_true.mp hhs s hh'
      refine (h.keep.slots s hh').of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      refine rbyte hb0 (by omega) ?_
      have := List.all_eq_true.mp hun i (List.mem_range.mpr hi)
      exact Option.isNone_iff_eq_none.mp this
    · have hls' := List.all_eq_true.mp hls s (List.mem_filter.mpr ⟨hs, by simp [hh']⟩)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hls'
      obtain ⟨hw8z, hwr⟩ := hls'
      unfold lockSlotOk at hwr
      cases hv : s.2.2.lockSym with
      | none =>
        rw [hv] at hwr
        simp only [Bool.or_eq_true] at hwr
        rcases hwr with hwr | hwr
        · -- `IN_TASK`'s address, from a register that holds it at `POOL`'s test
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hwr
          obtain ⟨hit, q, hq, hqS, hwq⟩ := hwr
          have h8 : s.2.1 = 8 := hw8z.resolve_right (by rw [hit]; decide)
          have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwq)
          have hval : (Sym.reg q.1).eval env = s.2.2.eval c d0 := by
            rw [hit]
            show reg st.data q.1 = c.X.it
            rw [h.regs q hq, hqS]
            exact hh.it
          have := wordAt_of_bytesAt' hb (by rw [h8]; exact ((Sym.reg q.1).eval env).isLt)
          rwa [hval] at this
        · -- a register kept from the head, which `POOL`'s test still holds
          cases hk : s.2.2.keptReg with
          | none => rw [hk] at hwr; simp at hwr
          | some r =>
            rw [hk] at hwr
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hwr
            obtain ⟨⟨q, hr, hq⟩, hwq⟩ := hwr
            subst hq
            have hd : s.2.2 = .kept r := DVal.keptReg_eq hk
            have h8 : s.2.1 = 8 := hw8z.resolve_right (by rw [hd]; intro hz; cases hz)
            have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwq)
            have hval : (Sym.reg r).eval env = s.2.2.eval c d0 := by
              rw [hd]
              show reg st.data r = reg d0 r
              exact h.regs _ hr
            have := wordAt_of_bytesAt' hb (by rw [h8]; exact ((Sym.reg r).eval env).isLt)
            rwa [hval] at this
      | some v =>
        rw [hv] at hwr
        have hb := hm'.bytesAt_write hb0 (o := s.1) (n := s.2.1) (by omega) (wroteAt_get hwr)
        have hval : v.eval env = s.2.2.eval c d0 := by
          cases hd : s.2.2 <;> rw [hd] at hv <;> simp only [DVal.lockSym, Option.some.injEq,
            reduceCtorEq] at hv <;> subst hv
          · show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
            rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl
          · rfl
        have := wordAt_of_bytesAt' hb (by
          rcases hw8z with h8 | hz
          · rw [h8]; exact (v.eval env).isLt
          · rw [hz] at hv; simp only [DVal.lockSym, Option.some.injEq] at hv; subst hv
            show (BitVec.ofNat 64 0).toNat < _
            simp)
        rwa [hval] at this
  · -- the `Pool` off the publication's offsets
    refine (rbyte hb3 hi (keepsOff_none hpw hi ?_)).trans (hpool _ ⟨hT, .inl (hPm i hi)⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold OpenOff at hn
    rintro ab (rfl | rfl | rfl) <;> simp only <;> omega
  · -- the workers' array
    have hnP : ¬ InRange c.X.p 640 q := fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
        (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hq hin
    exact (hout q (fun h0 ↦ hS0 q h0 (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩))) hnP).trans
      (hpool q ⟨hT, .inr (.inl hq)⟩)
  · have hd : K.dataSym.eval env = K.e c := by
      unfold DispSite.dataSym
      cases hr : K.dataR with
      | some r => exact h.dat r hr
      | none =>
        show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
        rw [BitVec.ofInt_natCast]
    have := hw8 (o := 512) (v := K.dataSym) hb3 (by decide) w512
    rwa [hd] at this
  · exact hw8 (o := 520) (v := .label K.vt) hb3 (by decide) w520
  · have := hw8 (o := 528) (v := K.nC) hb3 (by decide) w528
    rwa [hnS, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt] at this
  · exact hw8 (o := 128) (v := .lit 0) hb3 (by decide) w128
  · exact hw8 (o := 384) (v := .lit 0) hb3 (by decide) w384
  · exact wordAt_of_bytesAt' (x := BitVec.ofNat 64 1) (n := 4)
      (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)

omit [Host] in
/-- The lock registers' checks (`OpenCode.okLR`), one register at a time. -/
theorem OpenCode.lockR [Kraken.Labels] {pool : Nat} (D : OpenCode code K rs pool) {x : Reg64} (hx : x ∈ K.lockRegs) :
    knDrain K D.kr x .lock = true ∧ ∀ q ∈ rs, q.1 ≠ x := by
  have h := List.all_eq_true.mp D.okLR x hx
  simpa only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] using h

/-- **A site at its opening store**: from the directive `s` (`POOL`'s test, or the lock after `POOL`'s setup) by the walk
from there, with the site's `callRegs` at their named values. -/
theorem OpenCode.open {pool s : Nat} (D : OpenCode code K rs pool) (hp : Placed code k) (hh : AtHeadK K k c σc lines n sh)
    {lv : List Leaf} (hw : run code D.jt D.cuts s (lockS K.fsz) = some lv)
    (hok : leavesOk (openGood K rs D.pR D.kr D.op) lockBad lv = true)
    {st : MachineState} (h : AtPool K s rs k c n sh.data st) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ v, AtOpenK K k c D.pR D.kr D.op n sh.data v o ∧
      ∀ r ∈ K.callRegs, reg o.data r.1 = r.2.eval c sh.data) st := by
  refine (open_step hp hh hw hok D.okN D.okSl h).mono fun o ho ↦ ⟨_, ho, fun r hr ↦ ?_⟩
  have hc := List.all_eq_true.mp D.okCR r hr
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨x, hx, rfl⟩, hs'⟩ := hc
  rw [ho.kept _ hx]
  unfold openV
  cases hsym : r.2.headSym K with
  | none =>
    have hl : (decide (r.2 = .lock) && regIn K.lockRegs r.1) = true := by
      rw [hsym] at hs'; exact hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [hl.2, Bool.cond_true, hl.1]
    rfl
  | some s =>
    rw [hsym] at hs'
    simp only [List.any_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨q, hq, rfl⟩ := hs'
    rw [regIn_false fun hl ↦ (D.lockR hl).2 _ hq rfl, Bool.cond_false]
    exact (h.regs _ hq).trans (DVal.headSym_eval hh.it hsym)

end

#guard_axioms OpenCode.open

end ProverX64V3Clmul.DispKit
