module

public import ProverX64V3Clmul.Trace.Append.Body.XWin
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWin
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The opening of the `XOR` table's dispatch (x86-64)

`append_xopen`: from the guard (`AtXGuarded`, `.LBB507_48`, block 54), `RowSet::append` writes the job's words into the
`Pool` at `C.p` (`Pool::job`, 512: the environment `F + 96`, the vtable `Tbl.vt .xor`, the task count), `Pool::counter` (128)
and `Pool::exited` (384) `0`, and is at the instruction that opens the dispatch, `movq $0, 256(%r13)` (directive 8 of block 54,
`AtXOpen`): the store of `0` to `Pool::entry`. That is the state `o` at which the pool's contract `DrainSpecMachine` starts
(`QuietOpen.shut`, `opens`).

At `o` `Pool::entry` is still closed (`XOpenSt.shut`, `CLOSED` or more: `PoolPre.closed` at the entry, the pool's memory the
entry's at the lock, `XHead.poolMem`, and none of the guard's or these stores). The state is the lock's (`XHead` at `mL`) with
what changed since (`XOpenSt`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **The window's bytes written before the opening** in the `Pool` at `p`: `counter`, `exited` (8 bytes each) and `job` (24
bytes). -/
def WinP (p q : BitVec 64) : Prop :=
  InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ InRange (p + BitVec.ofNat 64 poolExited) 8 q ∨
    InRange (p + BitVec.ofNat 64 poolJob) 24 q

/-- They are the window's. -/
theorem WinP.win {p q : BitVec 64} (h : WinP p q) : WinW p q := by
  rcases h with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

end

set_option Elab.async false

-- The window's head, to the opening store.
sym_walk wXOpen := run xwinSeg (jumpTable xwinSeg) [8] 0 xwinS

@[expose] public section

section
variable [Host]

/-- **At the opening, for table `tb`**, from the machine `mL` at the lock to `md`: memory changed only at the lock's word (now
`1`), the guard's word at `F + gs` and `WinP`: the job's environment `F + 96`, vtable `Tbl.vt tb` and `n` tasks, `counter` and
`exited` `0`; `Pool::entry` still closed; RSP, R15 and the direction flag as at the lock; the guard, the pool's register and the
guard's as `GuardedL`. -/
structure OpenL (C : CallG) (G : GuardLay) (tb : Tbl) (n : Nat) (mL md : MachineData) : Prop where
  kept : Kept mL.dmem md.dmem
  same : SameOutside mL.dmem md.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F G.gs) G.n q ∨ WinP C.p q)
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  guard : WordAt md.dmem (slot C.F G.gs) G.n (G.word (C.p + BitVec.ofNat 64 poolDispatchLock))
  counter : WordAt md.dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt md.dmem (C.p + BitVec.ofNat 64 poolExited) 8 0
  data : WordAt md.dmem (C.p + BitVec.ofNat 64 poolJob) 8 (slot C.F 96).toNat
  vtable : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 8)) 8 (Tbl.vt tb).toNat
  tasks : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  shut : ∃ v, entryClosed ≤ v ∧ WordAt md.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v
  df : md.df = mL.df
  rsp : reg md .rsp = reg mL .rsp
  r15 : reg md .r15 = reg mL .r15
  pr : reg md G.pr = C.p
  fr : reg md G.fr = G.val (C.p + BitVec.ofNat 64 poolDispatchLock)

/-- **At the opening, with the lock's address at `F + gs`**: the pool in R13, RBP `0`. No register holds the lock. -/
def OpenG (C : CallG) (gs : Nat) (tb : Tbl) (n : Nat) (mL md : MachineData) : Prop := OpenL C (heldG gs) tb n mL md

section
variable {C : CallG} {gs : Nat} {tb : Tbl} {n : Nat} {mL md : MachineData}

theorem OpenG.same (x : OpenG C gs tb n mL md) : SameOutside mL.dmem md.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F gs) 8 q ∨ WinP C.p q) := OpenL.same (G := heldG gs) x
theorem OpenG.guard (x : OpenG C gs tb n mL md) :
    WordAt md.dmem (slot C.F gs) 8 (C.p + BitVec.ofNat 64 poolDispatchLock).toNat := OpenL.guard (G := heldG gs) x
theorem OpenG.r13 (x : OpenG C gs tb n mL md) : reg md .r13 = C.p := OpenL.pr (G := heldG gs) x
theorem OpenG.rbp (x : OpenG C gs tb n mL md) : reg md .rbp = 0 := OpenL.fr (G := heldG gs) x

end

/-- **At the `XOR` table's opening** (`OpenG` at the guard's `F + 24`). -/
abbrev XOpenSt (C : CallG) (n : Nat) (mL md : MachineData) : Prop := OpenG C 24 .xor n mL md

/-- **What the window's head does to the opening store**, for layout `L` and table `tb`: it writes only the `Pool` (region 0),
there only `counter`, `exited` (`0`) and the job's words: the environment (`L.dat`), `tb`'s vtable and the task count
(`L.cnt`); RSP (`L.sp`), R15, `L.pr` and `L.guard.fr` (RBP, or the lock's register) kept. -/
def OpenLeaf (L : LockLay) (tb : Tbl) (S' : SState) : Prop :=
  writesIn [0] S' = true ∧ keepsOff 0 640 [(128, 136), (384, 392), (512, 536)] S'.mem = true ∧
    wroteAt 0 128 8 (.lit 0) S'.mem = true ∧ wroteAt 0 384 8 (.lit 0) S'.mem = true ∧ wroteAt 0 512 8 L.dat S'.mem = true ∧
    wroteAt 0 520 8 (.label (Tbl.vtLabel tb)) S'.mem = true ∧ wroteAt 0 528 8 L.cnt S'.mem = true ∧
    S'.reg .rsp = some L.sp ∧ S'.reg .r15 = some (.reg .r15) ∧ S'.reg L.pr = some (.ptr 0 0) ∧
    S'.reg L.guard.fr = some (.reg L.guard.fr)

/-- **At the opening store** (`movq $0, 256(%r13)`, directive 8 of block 54): the state `o` of the pool's contract. -/
def AtXOpen (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData, st.pc = Host.addrOf (K0 + b54Offset + 8) ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧
    XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL st.data

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A window's head's leaf gives `OpenL`** (`append_xopen`'s `post`, for layout `L` and table `tb`), from the guard's end `ms`
(`GuardedL` from the lock's machine `mL`) with `Pool::entry` closed there. -/
theorem openG_post {C : CallG} {L : LockLay} {tb : Tbl} {n : Nat} {mL ms : MachineData} (x : GuardedL C L.guard mL ms)
    {extra : List (BitVec 64 × Nat)} {ro : List Nat}
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt ms.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v)
    (hwf : (winEnv C ms extra ro).WFRo) (winOff : ∀ q, WinP C.p q → ¬ InRange (slot C.F L.gs) 8 q)
    (hsp : L.sp.eval (winEnv C ms extra ro) = reg ms .rsp) (hdat : L.dat.eval (winEnv C ms extra ro) = slot C.F 96)
    (hcnt : (L.cnt.eval (winEnv C ms extra ro)).toNat = n) {S' : SState} {d : MachineData}
    (hm : Match (winEnv C ms extra ro) S' d) (hl : OpenLeaf L tb S') : OpenL C L.guard tb n mL d := by
  obtain ⟨hwi, hko, w128, w384, w512, w520, w528, hsp', h15, h13, hfr⟩ := hl
  have hb0 : (winEnv C ms extra ro).regions[0]? = some (C.p, ProverAsm.Runtime.poolBytes) := rfl
  have kept : Kept ms.dmem d.dmem := hm.kept_ro hwf
  have wr : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 640 → wroteAt 0 o 8 v S'.mem = true →
      WordAt d.dmem (C.p + BitVec.ofNat 64 o) 8 (v.eval (winEnv C ms extra ro)).toNat := fun ho hw ↦
    wordAt_of_bytesAt (hm.bytesAt_write hb0 ho (wroteAt_get hw))
  -- Off `WinP`, memory is as at the guard.
  have sameW : ∀ q, ¬ WinP C.p q → d.dmem.get? q = ms.dmem.get? q := fun q hq ↦ by
    by_cases hin : InRange C.p ProverAsm.Runtime.poolBytes q
    · have hi : (q - C.p).toNat < 640 := hin
      have hoff : ∀ ab ∈ [((128 : Nat), (136 : Nat)), (384, 392), (512, 536)],
          ¬ (ab.1 ≤ (q - C.p).toNat ∧ (q - C.p).toNat < ab.2) := by
        intro ab hab ⟨h1, h2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        refine hq ?_
        unfold WinP InRange poolCounter poolExited poolJob
        rcases hab with rfl | rfl | rfl <;> simp only at h1 h2 <;> bv_omega
      have := hm.mem 0 C.p ProverAsm.Runtime.poolBytes hb0 (q - C.p).toNat hi
      unfold memByte at this
      rw [keepsOff_none hko hi hoff, addr_of_sub'] at this
      exact this
    · refine get?_of_unwritten hm hwf hwi fun r' hr b sz hb hin' ↦ ?_
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb0] at hb
      cases hb
      exact hin hin'
  have hdata := wr (by decide) w512
  rw [hdat] at hdata
  have htasks := wr (by decide) w528
  rw [hcnt] at htasks
  obtain ⟨v, hv1, hwv⟩ := hshut
  exact ⟨fun q hq ↦ kept q (x.kept q hq), fun q hq ↦ by
      simp only [not_or] at hq
      exact (sameW q hq.2.2).trans (x.same q (not_or.2 ⟨hq.1, hq.2.1⟩)),
    x.lock.of_agree fun i hi ↦ sameW _ fun hw ↦ hw.win.pool.2 (inRange_ofLt hi),
    x.guard.of_agree fun i hi ↦ sameW _ fun hw ↦ winOff _ hw (Nat.lt_of_lt_of_le (inRange_ofLt hi) L.guard_n),
    wr (by decide) w128, wr (by decide) w384, hdata, wr (by decide) w520, htasks,
    ⟨v, hv1, hwv.of_agree fun i hi ↦ sameW _ fun hw ↦ by
      unfold WinP InRange poolCounter poolExited poolJob poolEntry at hw; bv_omega⟩,
    hm.df.trans x.df, ((hm.regs .rsp _ hsp').trans hsp).trans x.rsp, (hm.regs .r15 _ h15).trans x.r15,
    (hm.regs L.pr _ h13).trans (add_ofInt_zero C.p), (hm.regs L.guard.fr _ hfr).trans x.fr⟩

/-- **The window's head in `RowSet::append`'s `XOR` publication** (x86-64): from the guard (`AtXGuarded`), for a call with
`AppendCallSite`, the pinned code, placed at `K0`, writes the job's words, the counter and `exited` and reaches the opening store
(`AtXOpen`), `Pool::entry` still closed. No contract is called. -/
theorem append_xopen {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXGuarded K0 rt S C m st) : Eventually (step1 Host.exe) (AtXOpen K0 rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, hpc, hn, hT, r, x⟩ := hs
  have hP := h.toAppendCallPre
  have hp : Placed xwinSeg (K0 + b54Offset) := xwinSeg_placed hcode
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have PP := h.pool hT
  obtain ⟨hmapP, hnwP, -, -⟩ := r.lockFree h hT
  have hsp : reg st.data .rsp = C.F := x.rsp.trans r.frame.rsp
  have hn64 : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ^ 64 := by
    have := r.frame.le
    have := hv.cap.isLt
    omega
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  -- `Pool::entry` at the guard: the entry's, `CLOSED` or more.
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v := by
    obtain ⟨v, hv1, hw⟩ := PP.closed
    refine ⟨v, hv1, hw.of_agree fun i hi ↦ ?_⟩
    have hin : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := by
      unfold InRange ProverAsm.Runtime.poolBytes poolEntry; bv_omega
    refine (x.same _ fun hw' ↦ hw'.elim (fun hl ↦ ?_) fun hs ↦
      poolLow _ ⟨hT, .inl hin⟩ (slot_range_low hF (by omega) hs)).trans (r.poolMem h hT _ ⟨hT, .inl hin⟩)
    unfold InRange poolDispatchLock poolEntry at hl; bv_omega
  -- The walk: region 0 the `Pool`.
  let env : Env := winEnv C st.data [] []
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ x.kept _ (hmapP i hi), hnwP⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' _ hne h1 h2
    have h1' : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r'' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env xwinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .r13 = C.p + BitVec.ofInt 64 0
    rw [x.r13, add_ofInt_zero]
  have winOff : ∀ q, WinP C.p q → ¬ InRange (slot C.F 24) 8 q := fun q hw hs ↦
    poolLow q ⟨hT, .inl hw.win.pool.1⟩ (slot_range_low hF (by omega) hs)
  have hdat : xorLay.dat.eval env = slot C.F 96 := by
    show BinOp.apply .add .W64 (reg st.data .rsp) (BitVec.ofNat 64 96) = _
    rw [hsp, add_apply]
    rfl
  have hcnt : (xorLay.cnt.eval env).toNat = (C.Q .xor).idx (C.Q .xor).P 0 := by
    show (reg st.data .r15).toNat = _
    rw [x.r15, r.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hpc0 : st.pc = Host.addrOf (K0 + b54Offset + 0) := hpc.trans (by rw [Nat.add_zero])
  refine walk_then hp wXOpen hwf ⟨trivial, trivial⟩ hpc0 hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, hpc', hn, hT, r,
    openG_post (L := xorLay) (tb := .xor) x hshut hwf winOff rfl hdat hcnt hm' ⟨by decide, by decide +kernel, by decide,
      by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩

end

end

#guard_axioms WinP.win
#guard_axioms openG_post
#guard_axioms append_xopen

end ProverX64V3Clmul.Trace.Append.Body
