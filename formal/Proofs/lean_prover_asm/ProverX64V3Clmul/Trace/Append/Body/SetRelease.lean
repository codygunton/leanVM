module

public import ProverX64V3Clmul.Trace.Append.Body.SetView
public import ProverX64V3Clmul.Trace.Append.Body.XRelSel

/-!
# From the `SET` table's wait to its fix-up entry `.LRowSetAppend_311` (x86-64)

The `SET` release (blocks 321 to 331, from the wait's `out` `.LBB507_269`, `set_wait_out`'s) is the `XOR` one's (`XRelease`)
instruction for instruction, but for its labels and two operands: the guard's word at `F + 160` (`movq 160(%rsp), %rsi`, the `XOR`
table's `F + 24`) and the panic payload's second word in R14 (`movq 560(%r13), %r14`, `_272` + 2; the `XOR` table's RBX), read again
before `resume_unwind` (`_279` + 2). The labels: `_269` (`out`), `_271`, `_272`, `_274`, `_276`, `_277`, `_279` (`resume_unwind`'s
call, directive 45), checked by `srel_labels`.

- `srel_sel`: the release from `SOut` with the tested bytes known (`XVals`): `.LBB507_311` (the fix-up entry, `SetClear`'s) with its
  writes (`XRelW`). Its side exits are not reached, for their tests fail on `XVals`, and nothing is claimed of them: the result
  mutex contended (`.LBB507_306`), a panicking thread (`.LBB507_307`, `.LBB507_673`, `.LBB507_675`), the mutex poisoned
  (`.LBB507_308`), a waiter on the dispatch lock (`.LBB507_310`), a payload (directive 45, `.LBB507_279`, the call of
  `resume_unwind`).
- `spost_mapped`: what `SOut` reads is mapped at the wait's `out`, from the dispatch's result. `xpost_mapped` is for `xwaitCtx`,
  whose slots are `F + 8` and `F + 24`; the `SET` site's (`swaitCtx`) are `F + 8` and `F + 160`.
- `set_dispatch_out`: from the dispatch's result at the wait's `out` (named hypotheses of `ClaimRunIn.dispatch`'s shape: the wait's
  `Quiet.Inv` at `out`, `DrainEnd` of the view to `out`'s memory; and `DispatchAt`, `Confined`, `JobOk`), `SOut` and `XVals`. The
  view's registers, the guard's word and the tested bytes are hypotheses on the view `md`; for `SET`'s view `sview` they are
  `sview_entry`, `sview_guard` and `sview_vals`.
- `sview_guard`, `sview_vals`: the guard's word at `F + 160` and the tested bytes at the view, the result mutex (and its poison
  byte) and the payload from `PoolWayFree.result` at `POOL`'s test.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- From the wait's `out` (`.LBB507_269`, block 321) to `resume_unwind`'s call (`.LBB507_279`, block 331). -/
def srelSeg : List Directive :=
  b321 ++ (b322 ++ (b323 ++ (b324 ++ (b325 ++ (b326 ++ (b327 ++ (b328 ++ (b329 ++ (b330 ++ b331)))))))))

/-- At `out`: region 0 the guard's word at `F + 160` (RSP `F`, its `-160`), region 1 `GLOBAL_PANIC_COUNT`, both read only; region
2 the `Pool`'s 32 bytes from `p + 536` (R13 `p`, its `-536`); the guard's word their base. -/
def srelS : SState := initRo [0, 1] [8, 8, 32] [(.rsp, .ptr 0 (-160)), (.r13, .ptr 2 (-536)), (.rbp, .lit 0)]
  [(globalPanicCountLabel, 1)] [] [(.load 0 0 8, 2, 0)]

end

set_option Elab.async false

sym_walk wSRel := run srelSeg (jumpTable srelSeg) [45] 0 srelS

@[expose] public section

section
variable [Host]

/-- **At the `SET` wait's `out`**, for the `Pool` `p` and the frame `F`: `XOut` with the guard's word at `F + 160`. -/
structure SOut (k : Nat) (p F : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b321Offset)
  rsp : reg st.data .rsp = F
  r13 : reg st.data .r13 = p
  rbp : reg st.data .rbp = 0
  df : st.data.df = false
  frameM : Mapped st.data.dmem (slot F 160) 8
  frameNw : NoWrap (slot F 160) 8
  gpcM : Mapped st.data.dmem (addrOf globalPanicCountLabel) 8
  gpcNw : NoWrap (addrOf globalPanicCountLabel) 8
  poolM : Mapped st.data.dmem (p + BitVec.ofNat 64 536) 32
  poolNw : NoWrap (p + BitVec.ofNat 64 536) 32
  apF : Apart (p + BitVec.ofNat 64 536) 32 (slot F 160) 8
  apG : Apart (p + BitVec.ofNat 64 536) 32 (addrOf globalPanicCountLabel) 8
  guard : WordAt st.data.dmem (slot F 160) 8 (p + BitVec.ofNat 64 536).toNat

end

end

public section

theorem srelSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed srelSeg (K + b321Offset) :=
  Placed.infix hp (isInfixAt_append_of' b321_in_code b321_next (isInfixAt_append_of' b322_in_code b322_next
    (isInfixAt_append_of' b323_in_code b323_next (isInfixAt_append_of' b324_in_code b324_next
    (isInfixAt_append_of' b325_in_code b325_next (isInfixAt_append_of' b326_in_code b326_next
    (isInfixAt_append_of' b327_in_code b327_next (isInfixAt_append_of' b328_in_code b328_next
    (isInfixAt_append_of' b329_in_code b329_next (isInfixAt_append_of' b330_in_code b330_next b331_in_code))))))))))
    (append_ne_nil (ne_nil_of_length b321_length (by decide)))

/-- **The segment's labels**: `out` and the blocks' of the pinned assembly. -/
theorem srel_labels : srelSeg[0]? = some (.label ".LRowSetAppend_269") ∧ srelSeg[10]? = some (.label ".LRowSetAppend_271") ∧
    srelSeg[15]? = some (.label ".LRowSetAppend_272") ∧ srelSeg[25]? = some (.label ".LRowSetAppend_274") ∧
    srelSeg[32]? = some (.label ".LRowSetAppend_276") ∧ srelSeg[37]? = some (.label ".LRowSetAppend_277") ∧
    srelSeg[45]? = some (.label ".LRowSetAppend_279") := by
  decide +kernel

/-- `out` is block 321's first directive. -/
theorem srel_out : b316Offset + 19 = b321Offset := rfl

section
variable [Host] {k : Nat} {p F : BitVec 64}

/-- **The release with the bytes it tests known** (`XVals`): the dispatch lock `1`, the result mutex and its poison byte `0`, no
payload, `GLOBAL_PANIC_COUNT` `0`. Every side exit's test fails, so the release ends at `.LBB507_311` with its writes. -/
theorem srel_sel (hp : Placed code k) {st : MachineState} (h : SOut k p F st) (hv : XVals p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LRowSetAppend_311" ∧ XRelW p F st.data.dmem st'.data) st := by
  have hs := srelSeg_placed hp
  let env : Env := { Env.ofMachine st.data [(slot F 160, 8), (addrOf globalPanicCountLabel, 8), (p + BitVec.ofNat 64 536, 32)] with
    roRegions := [0, 1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameM, h.frameNw⟩, ⟨h.gpcM, h.gpcNw⟩, ⟨h.poolM, h.poolNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr2 : r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h0 | h0 | h0
      · subst h0; exact absurd List.mem_cons_self hr
      · subst h0; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
      · exact h0
    subst hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1).symm
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2).symm
    · exact h.apF
    · exact h.apG
  have hb2 : env.regions[2]? = some (p + BitVec.ofNat 64 536, 32) := rfl
  have e160 : slot F 160 + BitVec.ofInt 64 (-160) = F := by
    unfold slot
    rw [BitVec.add_assoc, show BitVec.ofNat 64 160 + BitVec.ofInt 64 (-160) = 0#64 by decide, BitVec.add_zero]
  have e536 : p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = p := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = 0#64 by decide, BitVec.add_zero]
  have hm0 : Match env srelS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = slot F 160 + BitVec.ofInt 64 (-160)
      rw [h.rsp, e160]
    · show reg st.data .r13 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536)
      rw [h.r13, e536]
    · exact h.rbp
    · have hg : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) 8 (p + BitVec.ofNat 64 536).toNat := by
        show WordAt st.data.dmem (slot F 160 + BitVec.ofNat 64 0) 8 _
        rw [add_ofNat_zero]
        exact h.guard
      show env.load 0 0 8 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 0
      rw [eval_load hg, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_ofInt_zero]
  -- The release's writes, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      keepsOff 2 32 [(0, 4), (8, 12), (16, 24)] S'.mem = true →
      wroteAt 2 0 4 (.lit 0) S'.mem = true → wroteAt 2 8 4 (.lit 0) S'.mem = true →
      wroteAt 2 16 8 (.lit 0) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 (-160)) → S'.reg .r13 = some (.ptr 2 (-536)) → XRelW p F st.data.dmem d := by
    intro S' d hm hwi hko w536 w544 w552 hsp h13
    have wr : ∀ {o n : Nat}, o + n ≤ 32 → n ≤ 8 → wroteAt 2 o n (.lit 0) S'.mem = true →
        WordAt d.dmem (p + BitVec.ofNat 64 536 + BitVec.ofNat 64 o) n 0 := fun {o n} ho hn hw ↦ by
      have := wordAt_of_bytesAt_n' (hm.bytesAt_write hb2 ho (wroteAt_get hw)) (by
        show (BitVec.ofNat 64 0).toNat < 256 ^ n
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        exact Nat.pow_pos (by decide))
      exact this
    have w0 := wr (by omega) (by omega) w536
    have w8 := wr (by omega) (by omega) w544
    have w16 := wr (by omega) (by omega) w552
    rw [add_ofNat_zero] at w0
    rw [add_ofNat_add_ofNat] at w8 w16
    refine ⟨hm.kept_ro hwf, fun q hq ↦ ?_, w0, w8, w16, (hm.regs .rsp _ hsp).trans e160, (hm.regs .r13 _ h13).trans e536,
      hm.df.trans h.df⟩
    simp only [not_or] at hq
    obtain ⟨q1, q2, q3⟩ := hq
    have hnw := h.poolNw
    by_cases hin : InRange (p + BitVec.ofNat 64 536) 32 q
    · have e := hm.mem 2 _ 32 hb2 _ hin
      unfold memByte at e
      have hi : (q - (p + BitVec.ofNat 64 536)).toNat < 32 := hin
      have hn : findWrite 2 (q - (p + BitVec.ofNat 64 536)).toNat S'.mem = none := keepsOff_none hko hi fun ab hab hab' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        unfold NoWrap at hnw
        rcases hab with rfl | rfl | rfl
        · exact q1 (by unfold InRange at hin ⊢; bv_omega)
        · exact q2 (by unfold InRange at hin ⊢; bv_omega)
        · exact q3 (by unfold InRange at hin ⊢; bv_omega)
      rw [hn, addr_of_sub'] at e
      exact e
    · exact get?_of_unwritten hm hwf (rs := [2]) hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hin hin'
  -- The tested bytes' values in the walk's environment.
  have hb1 : env.base 1 = addrOf globalPanicCountLabel := rfl
  have hb2' : env.base 2 = p + BitVec.ofNat 64 536 := rfl
  have hG : env.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by rw [hb1, add_ofNat_zero]; exact hv.gpc)
  have hL : env.load 2 0 4 = BitVec.ofNat 64 1 :=
    eval_load (by rw [hb2', add_ofNat_zero]; exact hv.lock)
  have hMu : env.load 2 8 4 = BitVec.ofNat 64 0 := eval_load (by
    have := WordAt.zero_sub hv.mutex (o := 0) (m := 4) (by omega)
    rw [add_ofNat_zero] at this
    rw [hb2', add_ofNat_add_ofNat]
    exact this)
  have hP : env.load 2 12 1 = BitVec.ofNat 64 0 := eval_load (by
    have := WordAt.zero_sub hv.mutex (o := 4) (m := 1) (by omega)
    rw [add_ofNat_add_ofNat] at this
    rw [hb2', add_ofNat_add_ofNat]
    exact this)
  have hY : env.load 2 16 8 = BitVec.ofNat 64 0 := eval_load (by
    rw [hb2', add_ofNat_add_ofNat]
    exact hv.payload)
  have hpc0 : st.pc = Host.addrOf (k + b321Offset + 0) := h.pc.trans (by rw [Nat.add_zero])
  refine walk_then hs wSRel hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hP] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hL] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨hpc', post hm' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hY] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hMu] at hc1
    exact absurd hc1 (by decide)


end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {wp : BitVec 64} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}
  {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {Jb : BitVec 64 → Prop}

/-- **What `SOut` reads is mapped at the wait's `out`**: the guard's word at `F + 160` (`rspOf m + 8 + 160`), the `Pool`'s 32 bytes
from `p + 536` and `GLOBAL_PANIC_COUNT`, for the `SET` site's `I` (`set_quiet`) and what `ClaimRunIn.dispatch` returns there. -/
theorem spost_mapped {k : Nat}
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m (swaitCtx (reg m .rdi) m).Slot priv out J₀ I stop)
    (hc : Confined eff W R cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m (swaitCtx (reg m .rdi) m).Slot priv stop stk mem) Jb R W)
    {st : MachineState} (hI : Quiet.Inv (swaitCtx (reg m .rdi) m) (k + b316Offset) swaitTable st)
    (hE : ∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ'
      lines') :
    Mapped st.data.dmem (rspOf m + 8#64 + BitVec.ofNat 64 160) 8 ∧
      Mapped st.data.dmem (reg m .rdi + BitVec.ofNat 64 536) 32 ∧ Mapped st.data.dmem (addrOf globalPanicCountLabel) 8 := by
  obtain ⟨σ', lines', hE⟩ := hE
  have hpnw : NoWrap (reg m .rdi) poolBytes := hA.pre.2.2.2.1
  have mapOf : ∀ {q : BitVec 64}, st.data.dmem.get? q = m.dmem.get? q ∧ ¬ RtMem σ T lines m.dmem q →
      (st.data.dmem.get? q).isSome := fun {q} ⟨e, hr⟩ ↦ by
    rw [e]
    cases h : m.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [h]; rfl))) hr
    | some _ => rfl
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨x, -, -, t, hs⟩ := hI
    have hq : (swaitCtx (reg m .rdi) m).Slot (rspOf m + 8#64 + BitVec.ofNat 64 160 + BitVec.ofNat 64 i) :=
      ⟨160, by simp, inRange_off0 hi (by decide)⟩
    rw [hs.slots _ hq]
    exact (hA.slots (fun _ ↦ 0) m.dmem _ (.inl hq)).1
  · refine mapOf (xpost_same hA hc hJ hE (.inl ⟨?_, ?_, ?_⟩))
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold InRange poolBytes
      bv_omega
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold InRange poolCounter
      bv_omega
    · have := hpnw
      unfold NoWrap poolBytes at this
      unfold Counts InRange poolEntry poolExited
      bv_omega
  · exact mapOf (xpost_same hA hc hJ hE (.inr (inRange_off0 hi (by decide))))


end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The release's start from the dispatch's result at the `SET` wait's `out`** (x86-64): for the view `md` of `drain`'s call (RSP
`F - 8`, RDI and R13 the pool, RBP `0`, the guard's word at `F + 160` the dispatch lock's address, the tested bytes `XVals`) and the
dispatch's result at a state `st` (`ClaimRunIn.dispatch`'s shape: the pc the wait's `out`, the wait's `Quiet.Inv`, `DrainEnd` of
the view to `st`'s memory), `SOut` holds at `st` and the bytes the release tests are the view's (`XVals`, `xpost_vals`). -/
theorem set_dispatch_out (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (hcode : Placed code K0) {md : MachineData}
    (hrsp : rspOf md = C.F - 8#64) (hrdi : reg md .rdi = C.p) (hr13 : reg md .r13 = C.p) (hrbp : reg md .rbp = 0)
    (hguard : WordAt md.dmem (slot C.F 160) 8 (C.p + BitVec.ofNat 64 536).toNat) (hvals : XVals C.p md.dmem)
    {job : Job} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {priv : BitVec 64 → Prop} {out : Int64}
    {J₀ I stop : MachineState → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    {Jb : BitVec 64 → Prop}
    (hA : DispatchAt rt Sd C.T C.tbs C.off job C.cell σ lines C.wp o md (swaitCtx C.p md).Slot priv out J₀ I stop)
    (hc : Confined eff W R C.cell)
    (hJ : ∀ stk mem, JobOk (dispOf rt Sd C.T C.tbs C.off job C.cell σ lines 0 md (swaitCtx C.p md).Slot priv stop
      stk mem) Jb R W)
    {st : MachineState} (hpc : st.pc = Host.addrOf (K0 + b316Offset + 19))
    (hI : Quiet.Inv (swaitCtx C.p md) (K0 + b316Offset) swaitTable st)
    (hE : ∃ σ' lines', DrainEnd Sd C.T job 0 eff (LateFree σ C.wp C.T C.tbs) rt σ C.tbs C.off lines md
      { md with dmem := st.data.dmem } σ' lines') :
    SOut K0 C.p C.F st ∧ XVals C.p st.data.dmem := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hnw' : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ pool_notLow h hT hq
  have hsp : rspOf md + 8#64 = C.F := by rw [hrsp, BitVec.sub_add_cancel]
  have eS : (slot C.F 160).toNat = C.F.toNat + 160 := by
    have := hF.hi
    unfold slot
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 160 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.F.toNat + 160 < 2 ^ 64 by omega)]
  have eP : (C.p + BitVec.ofNat 64 536).toNat = C.p.toNat + 536 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 536 < 2 ^ 64),
      Nat.mod_eq_of_lt (show C.p.toNat + 536 < 2 ^ 64 by omega)]
  have inPool : ∀ q, InRange (C.p + BitVec.ofNat 64 536) 32 q → InRange C.p ProverAsm.Runtime.poolBytes q := fun q hq ↦ by
    rw [Open.inRange_iff (by rw [eP]; omega), eP] at hq
    rw [Open.inRange_iff (by unfold ProverAsm.Runtime.poolBytes; omega)]
    unfold ProverAsm.Runtime.poolBytes
    omega
  have hgnw : (addrOf globalPanicCountLabel).toNat + 8 ≤ 2 ^ 64 := h.pub.panicNw
  obtain ⟨hrsp', hr13', hrbp', hdf', h160⟩ := set_wait_out hcode hI hpc
  have e : C.p = reg md .rdi := hrdi.symm
  rw [e] at hA hJ hI
  obtain ⟨hmF, hmP, hmG⟩ := spost_mapped (k := K0) hA hc hJ hI hE
  rw [hsp] at hmF
  rw [hrdi] at hmP
  refine ⟨{
    pc := by rw [hpc, Nat.add_assoc, srel_out]
    rsp := by show rspOf st.data = C.F; rw [hrsp', hsp]
    r13 := hr13'.trans hr13
    rbp := hrbp'.trans hrbp
    df := hdf'
    frameM := hmF
    frameNw := by show (slot C.F 160).toNat + 8 ≤ 2 ^ 64; rw [eS]; have := hF.hi; omega
    gpcM := hmG
    gpcNw := h.pub.panicNw
    poolM := hmP
    poolNw := by show (C.p + BitVec.ofNat 64 536).toNat + 32 ≤ 2 ^ 64; rw [eP]; omega
    apF := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) (by rw [eS]; have := hF.hi; omega) fun q hq hs ↦
      poolLow _ (inPool q hq) (slot_range_low hF (by omega) hs)
    apG := apart_of_disj (by decide) (by decide) (by rw [eP]; omega) hgnw fun q hq hg ↦
      (h.pool hT).not_statics ⟨hT, .inl (inPool q hq)⟩ (.inr (.inr hg))
    guard := hguard.of_agree fun i hi ↦ by
      have hq : InRange (slot C.F 160) 8 (slot C.F 160 + BitVec.ofNat 64 i) := inRange_ofLt hi
      exact h160 _ (by rw [hsp]; exact hq) }, ?_⟩
  have hv' : XVals (reg md .rdi) md.dmem := by rw [hrdi]; exact hvals
  have := xpost_vals hA hc hJ hE.choose_spec.choose_spec hv'
  rwa [hrdi] at this

/-- **The guard's word at the `SET` view**: the lock's address at `F + 160` (`WinG.guard` at `xmW`), not the return slot. -/
theorem sview_guard (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {n : Nat} {mL : MachineData} {o : MachineState}
    (x : OpenG C 160 .set n mL o.data) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) :
    WordAt (sview K0 C Sd o.data).dmem (slot C.F 160) 8 (C.p + BitVec.ofNat 64 poolDispatchLock).toNat := by
  have hF : FrameFit S C.F := h.frameFit
  obtain ⟨wg, -⟩ := sopen_winW (Sw := Sw) h hT x hrspL hdfL
  refine wg.guard.of_agree fun i hi ↦ ?_
  rw [sview_mem]
  refine Open.put_off fun hr ↦ ?_
  have := hF.lo
  have := hF.hi
  have hq : InRange (slot C.F 160) 8 (slot C.F 160 + BitVec.ofNat 64 i) := inRange_ofLt hi
  unfold InRange at hr hq
  unfold slot at hq hr
  bv_omega

/-- **The `Pool`'s bytes from `p + 540` to `p + 560` at the `SET` view are `POOL`'s test's** (the lock's poison byte, the result
mutex, the payload): off the lock's word, the guard's, the window's words and the return slot. -/
theorem sview_pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {st : MachineState} {n : Nat} {mL : MachineData}
    {o : MachineState} (hd : mL.dmem = st.data.dmem) (x : OpenG C 160 .set n mL o.data) {o' k : Nat} (h1 : 540 ≤ o')
    (h2 : o' + k ≤ 560) : ∀ i < k, (sview K0 C Sd o.data).dmem.get? (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) =
      st.data.dmem.get? (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := fun i hi ↦ by
  have hF : FrameFit S C.F := h.frameFit
  have hq : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) :=
    BarFix.sub (Cfg.inRange_base_add hi) (show o' + k ≤ ProverAsm.Runtime.poolBytes by
      unfold ProverAsm.Runtime.poolBytes; omega) (by decide)
  rw [sview_mem, Open.put_off fun hr ↦ pool_notLow h hT hq (low_of_frame hF (by unfold InRange at *; omega))]
  show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? _ = _
  rw [Open.put_off (by unfold InRange; bv_omega), Open.put_off (by unfold InRange poolEntry; bv_omega)]
  refine (x.same _ fun hw ↦ ?_).trans (by rw [hd])
  rcases hw with hw | hw | hw
  · unfold InRange poolDispatchLock at hw; bv_omega
  · exact pool_notLow h hT hq (slot_range_low hF (by omega) hw)
  · unfold WinP InRange poolCounter poolExited poolJob at hw; bv_omega

/-- **The tested bytes at the `SET` view** (`XVals`): the dispatch lock `1` (`WinG.lock`), `GLOBAL_PANIC_COUNT` `0` (the entry's
`NoPanic`, a static where `PoolWay` holds), and the result mutex with its poison byte and the payload `0` as at `POOL`'s test
(`PoolWayFree.result`), none of them written by the lock, the guard, the window's head, `xmW` or the return slot. -/
theorem sview_vals (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σ : RtState} {l : Nat → BitVec 64 × Nat}
    {st : MachineState} (wf : PoolWayFree rt C m σ l st.data.dmem) {n : Nat} {mL : MachineData} {o : MachineState}
    (hd : mL.dmem = st.data.dmem) (x : OpenG C 160 .set n mL o.data) (hrspL : reg mL .rsp = C.F) (hdfL : mL.df = false) :
    XVals C.p (sview K0 C Sd o.data).dmem := by
  have w := wf.way
  have hF : FrameFit S C.F := h.frameFit
  have hnw : C.p.toNat + 640 ≤ 2 ^ 64 := (PoolAt.bytes (h.pool hT).pool).2
  obtain ⟨wg, -⟩ := sopen_winW (Sw := Sw) h hT x hrspL hdfL
  have hmem := sview_mem (C := C) (Sd := Sd) K0 o.data
  -- A byte off the frame's stack: the view's is `xmW`'s.
  have toX : ∀ q, ¬ low C.F S q → (sview K0 C Sd o.data).dmem.get? q = (xmW C o.data).dmem.get? q := fun q hl ↦ by
    rw [hmem]; exact Open.put_off fun hr ↦ hl (low_of_frame hF (by unfold InRange at *; omega))
  -- A byte off the `Pool`'s first word and `Pool::entry`: `xmW`'s is the opening's.
  have toO : ∀ q, ¬ InRange C.p 8 q → ¬ InRange (C.p + BitVec.ofNat 64 poolEntry) 8 q →
      (xmW C o.data).dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ by
    show (Open.put (Open.put o.data.dmem _ _ 8) C.p _ 8).get? q = _
    rw [Open.put_off h1, Open.put_off h2]
  refine ⟨?_, wf.result.mutex.of_agree (sview_pool h hT hd x (by omega) (by omega)),
    wf.result.payload.of_agree (sview_pool h hT hd x (by omega) (by omega)), ?_⟩
  · exact wg.lock.of_agree fun i hi ↦ toX _ (pool_notLow h hT (BarFix.sub (Cfg.inRange_base_add hi)
      (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)))
  · -- `GLOBAL_PANIC_COUNT`: a static, the entry's where `PoolWay` holds; off the `Pool` and the frame.
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnp⟩ := (h.pool hT).pool
    refine (hnp : WordAt m.dmem (addrOf globalPanicCountLabel) 8 0).of_agree fun i hi ↦ ?_
    have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      Cfg.inRange_base_add hi
    have offP : ¬ InRange C.p ProverAsm.Runtime.poolBytes (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun hp ↦
      (h.pool hT).not_statics ⟨hT, .inl hp⟩ (.inr (.inr hq))
    rw [toX _ (gpc_notLow h w hi), toO _ (fun h0 ↦ offP (xoff_in0 hnw h0)) (fun h1 ↦ offP (xoff_in hnw (by decide) h1))]
    have hst : mL.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
        m.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := by
      rw [hd]; exact (static_at h w (.inr (.inr hq))).1
    refine (x.same _ fun hw ↦ ?_).trans hst
    rcases hw with hw | hw | hw
    · exact offP (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
    · exact gpc_notLow h w hi (slot_range_low hF (by omega) hw)
    · exact offP hw.win.pool.1

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.srel_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.srel_sel
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.spost_mapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_dispatch_out
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_guard
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sview_vals
