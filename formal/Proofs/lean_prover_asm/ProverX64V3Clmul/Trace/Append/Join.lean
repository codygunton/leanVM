module

public import ProverX64V3Clmul.Trace.Append.Glue
public import ProverX64V3Clmul.Runtime.Join
public meta import ProverX64V3Clmul.Trace.Append.Glue

/-!
# The `SET` dispatch's join, in `RowSet::append` (x86-64)

After `drain` returns (`pubSeg`'s directive 68, `.LBB507_264`'s return; the segment `joinSeg`,
`b316` on), the dispatch joins the pool (`ProverX64V3Clmul.Runtime.Join` lists the sequence): the
`CLOSED` bit set on `Pool::entry` by a `lock cmpxchg` loop (`.LBB507_266`, directive 3), the spin on
`Pool::exited` (`.LBB507_268`, 14), the panic lock taken and released, the payload taken, the
dispatch lock (its futex word's address in the frame at `F + 160`) released, and, with no payload,
on to `.LBB507_311`.

**`set_join`**: from `drain`'s return with the `Pool` as `JoinAt` states, the machine reaches
`.LBB507_311` with the `Pool` changed only at the join's offsets (`JoinOff`): `entry` `CLOSED`, both
locks' futex words and the payload's first word `0`.

**`set_after_drain`**: from `drain`'s call (`PCall`, which carries `JoinAt` from the publication) and
`drain`'s run (`AppendPost`), with the bytes the join reads off `drain`'s footprint (`DrainOff`), the
machine reaches `.LBB507_311` with the `Pool` between two dispatches again (`PoolAt.of_join`).
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-! ## The segment and the walks -/

/-- The join: `drain`'s return to `resume_unwind`'s call. -/
def joinSeg : List Directive :=
  b316 ++ (b317 ++ (b318 ++ (b319 ++ (b320 ++ (b321 ++ (b322 ++ (b323 ++ (b324 ++ (b325 ++ (b326 ++
    (b327 ++ (b328 ++ (b329 ++ (b330 ++ b331))))))))))))))

theorem joinSeg_in_code : joinSeg.IsInfixAt code b316Offset := by
  have h330 := isInfixAt_append_of' b330_in_code b330_next b331_in_code
  have h329 := isInfixAt_append_of' b329_in_code b329_next h330
  have h328 := isInfixAt_append_of' b328_in_code b328_next h329
  have h327 := isInfixAt_append_of' b327_in_code b327_next h328
  have h326 := isInfixAt_append_of' b326_in_code b326_next h327
  have h325 := isInfixAt_append_of' b325_in_code b325_next h326
  have h324 := isInfixAt_append_of' b324_in_code b324_next h325
  have h323 := isInfixAt_append_of' b323_in_code b323_next h324
  have h322 := isInfixAt_append_of' b322_in_code b322_next h323
  have h321 := isInfixAt_append_of' b321_in_code b321_next h322
  have h320 := isInfixAt_append_of' b320_in_code b320_next h321
  have h319 := isInfixAt_append_of' b319_in_code b319_next h320
  have h318 := isInfixAt_append_of' b318_in_code b318_next h319
  have h317 := isInfixAt_append_of' b317_in_code b317_next h318
  exact isInfixAt_append_of' b316_in_code b316_next h317

theorem joinSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed joinSeg (K + b316Offset) :=
  Placed.infix hp joinSeg_in_code fun h ↦ by
    have := congrArg List.length h
    rw [joinSeg, List.length_append, b316_length] at this
    unfold b316Length at this
    rw [List.length_nil] at this
    omega

/-- The cuts: the `fetch_or` loop (`.LBB507_266`), the spin on `exited` (`.LBB507_268`). -/
def cutsJ : List Nat := [3, 14]

/-- `drain`'s return: region 0 the frame, region 1 the `Pool` (R13), region 2 `GLOBAL_PANIC_COUNT`;
the frame's word at `F + 160` the dispatch lock's futex word, `p + 536`. -/
def joinHS : SState := initRo [2] [176, 640, 8] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 168 8, 1, 536)]

/-- The `fetch_or` loop's head, `entry`'s old value in RAX (`0`), `CLOSED` in RDX. -/
def joinLS : SState := initRo [2] [176, 640, 8]
  [(.rsp, .ptr 0 8), (.r13, .ptr 1 0), (.rax, .lit 0), (.rdx, .lit closedBit)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 168 8, 1, 536)]

set_option Elab.async false

sym_walk wJoinH := run joinSeg (jumpTable joinSeg) cutsJ 0 joinHS
sym_walk wJoinL := run joinSeg (jumpTable joinSeg) cutsJ 3 joinLS


/-- The join's ranges of the `Pool`. -/
def joinRanges (a b : Nat) : Bool := [(256, 264), (536, 540), (544, 548), (552, 560)].contains (a, b)

/-! ## The join -/

section
variable [Kraken.Labels]

/-- What the join takes at `drain`'s return, memory `d`: the frame `F` (the walks' region 0 from the
return slot at `F - 8`) data memory that does not wrap, the `Pool` at `p` as `JoinAt` states, apart
from the frame and from `GLOBAL_PANIC_COUNT`, and the frame's word at `F + 160` the dispatch lock's
futex word. -/
structure JoinCtx (F p : BitVec 64) (d : DataMem) : Prop where
  join : JoinAt p d
  frameMapped : Mapped d (F - 8#64) 176
  frameNw : NoWrap (F - 8#64) 176
  lock : WordAt d (slot F 160) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat
  apartF : Apart (F - 8#64) 176 p poolBytes
  apartG : Apart p poolBytes (addrOf globalPanicCountLabel) 8
  apartFG : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8

/-- The `Pool`'s bytes at the join's offsets. -/
def JoinW (p q : BitVec 64) : Prop := ∃ i < poolBytes, JoinOff i ∧ q = p + BitVec.ofNat 64 i

/-- After the join, memory from `d`: changed only at the join's offsets, `entry` `CLOSED`, both
locks' futex words and the payload's first word `0`. -/
structure JoinPost (p : BitVec 64) (d d' : DataMem) : Prop where
  kept : Kept d d'
  same : SameOutside d d' (JoinW p)
  entry : WordAt d' (p + BitVec.ofNat 64 poolEntry) 8 closedBit
  lock : WordAt d' (p + BitVec.ofNat 64 poolDispatchLock) 4 0
  panicLock : WordAt d' (p + BitVec.ofNat 64 poolPanicLock) 4 0
  payload : WordAt d' (p + BitVec.ofNat 64 poolPanicPayload) 8 0

end

section
variable [Host]

/-- **The join** (the `SET` dispatch's, from `drain`'s return): with the `Pool` as `JoinAt` states,
the `fetch_or` succeeds at once, the spin does not run, both locks are released without a wake and
there is no payload: the machine reaches `.LBB507_311`, RSP the frame, the `Pool` changed only at
the join's offsets (`JoinPost`). -/
theorem set_join {kj : Nat} (hp : Placed joinSeg kj) {F p : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (kj + 0)) (hrsp : reg st.data .rsp = F) (hdf : st.data.df = false)
    (hr13 : reg st.data .r13 = p) (hc : JoinCtx F p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_311" ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ JoinPost p st.data.dmem st'.data.dmem) st := by
  obtain ⟨hj, hfm, hfnw, hlk, hapF, hapG, hapFG⟩ := hc
  set d := st.data.dmem with hd
  have hgm : Mapped d (addrOf globalPanicCountLabel) 8 := by
    have := hj.noPanic.1
    intro i hi
    exact this i hi
  -- The environments: the frame, the `Pool`, `GLOBAL_PANIC_COUNT` (read only).
  let mkEnv : MachineData → Env := fun m ↦ { Env.ofMachine m [(F - 8#64, 176), (p, poolBytes),
    (addrOf globalPanicCountLabel, 8)] (fun _ ↦ 0) (Host.addrOf (kj + 69)).toBitVec with roRegions := [2] }
  have hwfE : ∀ m : MachineData, m.dmem = d → (mkEnv m).WFRo := fun m hm ↦ by
    have e : (mkEnv m).mem0 = d := hm
    refine Env.wf_of_ro (env := mkEnv m) ⟨⟨by rw [e]; exact hfm, hfnw⟩, ⟨by rw [e]; exact hj.mapped, hj.nw⟩,
      ⟨by rw [e]; exact hgm, hj.panicNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [mkEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact hapF
      · exact hapFG
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm hapF
      · exact hapG
  have hb1 : ∀ m : MachineData, (mkEnv m).base 1 = p := fun _ ↦ rfl
  have hlk' : ∀ m : MachineData, m.dmem = d →
      (Sym.load 0 168 8).eval (mkEnv m) = (mkEnv m).base 1 + BitVec.ofInt 64 536 := fun m hm ↦ by
    rw [show (Sym.load 0 168 8).eval (mkEnv m) = (mkEnv m).load 0 168 8 from rfl,
      frame_load (o := 160) rfl rfl (by rw [show (mkEnv m).mem0 = m.dmem from rfl, hm]; exact hlk),
      ofNat_toNat', hb1, show BitVec.ofInt 64 536 = BitVec.ofNat 64 poolDispatchLock by decide]
  have hm0 : Match (mkEnv st.data) joinHS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨hlk' _ rfl, trivial⟩
    · show reg st.data .rsp = F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp, fb_add8]
    · show reg st.data .r13 = p + BitVec.ofInt 64 0
      rw [hr13, add_ofInt_zero]
  refine walk_then hp wJoinH (hwfE _ rfl) ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  have hd1 : d1.dmem = d := hm1.dmem_eq_ro (hwfE _ rfl) rfl
  have hwf := hwfE d1 hd1
  have hmem : (mkEnv d1).mem0 = d := hd1
  have hL : ∀ {o n v : Nat}, WordAt d (p + BitVec.ofNat 64 o) n v → (mkEnv d1).load 1 o n = BitVec.ofNat 64 v :=
    fun h ↦ eval_load (by rw [hmem]; exact h)
  have L256 : (mkEnv d1).load 1 256 8 = BitVec.ofNat 64 0 := hL hj.entry
  have L384 : (mkEnv d1).load 1 384 8 = BitVec.ofNat 64 0 := hL hj.exited
  have L536 : (mkEnv d1).load 1 536 4 = BitVec.ofNat 64 1 := hL hj.lock
  have L544 : (mkEnv d1).load 1 544 4 = BitVec.ofNat 64 0 := hL hj.panicFutex
  have L548 : (mkEnv d1).load 1 548 1 = BitVec.ofNat 64 0 := hL hj.panicPoison
  have L552 : (mkEnv d1).load 1 552 8 = BitVec.ofNat 64 0 := hL hj.payload
  have hb2 : (mkEnv d1).base 2 = addrOf globalPanicCountLabel := rfl
  have LG : (mkEnv d1).load 2 0 8 = BitVec.ofNat 64 0 := by
    refine eval_load ?_
    rw [hmem, hb2, add_ofNat_zero]
    exact hj.noPanic
  have hrax : reg d1 .rax = BitVec.ofNat 64 0 :=
    (hm1.regs .rax (.load 1 256 8) rfl).trans (show (mkEnv st.data).load 1 256 8 = _ from
      eval_load (by rw [show (mkEnv st.data).mem0 = d from rfl]; exact hj.entry))
  have hm2 : Match (mkEnv d1) joinLS d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, hrax, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨hlk' _ hd1, trivial⟩
    · exact (hm1.regs .rsp _ rfl)
    · exact (hm1.regs .r13 _ rfl)
    · exact (hm1.regs .rdx _ rfl)
  have hdf1 : d1.df = false := hm1.df.trans hdf
  have hb1r : (mkEnv d1).regions[1]? = some (p, poolBytes) := rfl
  have hzero : ∀ {S' : SState} {d' : MachineData} {o n : Nat}, Match (mkEnv d1) S' d' → o + n ≤ poolBytes →
      wroteAt 1 o n (.lit 0) S'.mem = true → WordAt d'.dmem (p + BitVec.ofNat 64 o) n 0 :=
    fun {S' d' o n} hm' hon hw ↦ wordAt_zero_iff.mpr fun i hi ↦ by
      have := hm'.bytesAt_write hb1r hon (wroteAt_get hw) i (by rw [List.length_map, List.length_range]; exact hi)
      rw [this]
      simp [Sym.eval, byteOf]
  -- At `.LBB507_311`: the join's words written, the rest as before.
  have post : ∀ {S' : SState} {st' : MachineState}, Match (mkEnv d1) S' st'.data →
      st'.pc = Kraken.label! ".LRowSetAppend_311" → writesIn [1] S' = true →
      S'.mem.all (fun w ↦ w.r != 1 || joinRanges w.off (w.off + w.n)) = true →
      wroteAt 1 256 8 (.lit 9223372036854775808) S'.mem = true → wroteAt 1 536 4 (.lit 0) S'.mem = true →
      wroteAt 1 544 4 (.lit 0) S'.mem = true → wroteAt 1 552 8 (.lit 0) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 8) →
      st'.pc = Kraken.label! ".LRowSetAppend_311" ∧ reg st'.data .rsp = F ∧ st'.data.df = false ∧
        JoinPost p d st'.data.dmem := by
    intro S' st' hm' hpc' hwi hko h256 h536 h544 h552 hsp
    refine ⟨hpc', (hm'.regs .rsp _ hsp).trans (fb_add8 F), hm'.df.trans hdf1, ⟨?_, ?_, ?_, hzero hm' (by decide) h536,
      hzero hm' (by decide) h544, ?_⟩⟩
    · have := hm'.kept_ro hwf
      rwa [hmem] at this
    · intro q hq
      rw [← hmem]
      by_cases hin : InRange p poolBytes q
      · have hi : (q - p).toNat < poolBytes := hin
        have := hm'.mem 1 p poolBytes hb1r (q - p).toNat hi
        unfold memByte at this
        rw [findWrite_none_of_all hko (fun a b hab hab' ↦ by
          simp only [joinRanges, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
            beq_iff_eq, Prod.mk.injEq] at hab
          exact hq ⟨_, hi, by unfold JoinOff; omega, (addr_of_sub' p q).symm⟩), addr_of_sub'] at this
        exact this
      · refine get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ ?_
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb1r] at hb
        cases hb
        exact hin hin'
    · have := wordAt_of_bytesAt (hm'.bytesAt_write hb1r (o := 256) (by decide) (wroteAt_get h256))
      exact this
    · have := wordAt_of_bytesAt (hm'.bytesAt_write hb1r (o := 552) (by decide) (wroteAt_get h552))
      exact this
  refine walk_then hp wJoinL hwf ⟨trivial, trivial, trivial, trivial, trivial, rfl, trivial, trivial, trivial,
    rfl, trivial, trivial, trivial, trivial⟩ rfl hm2
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · -- leaf 0
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L544, LG, CmpOp.apply, BinOp.apply,
      Sym.low, ext] at hcs
  · -- leaf 1
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L544, L548, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 2
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L544, L548, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 3
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L536, L544, L548, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 4
    refine fun st' h ↦ ?_
    obtain ⟨hm', -, hpc'⟩ := h
    exact .done _ (post hm' hpc' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl)
  · -- leaf 5
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L536, L544, L548, L552, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 6
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L544, L548, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 7
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L536, L544, L548, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 8
    refine fun st' h ↦ ?_
    obtain ⟨hm', -, hpc'⟩ := h
    exact .done _ (post hm' hpc' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl)
  · -- leaf 9
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L536, L544, L548, L552, LG, CmpOp.apply,
      BinOp.apply, UnOp.apply, Sym.low, ext] at hcs
  · -- leaf 10
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, L544, CmpOp.apply, Sym.low] at hcs
  · -- leaf 11
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, L384, CmpOp.apply, Sym.low] at hcs
  · -- leaf 12
    refine fun st' h ↦ ?_
    obtain ⟨-, hcs, -⟩ := h
    exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, L256, CmpOp.apply, Sym.low] at hcs

end


/-! ## From `drain`'s return -/

section
variable [Kraken.Labels]

/-- **A byte `drain` leaves**: off the runtime's state, mapped, not `drain`'s scratch stack, not the
counter: no part of `DrainFrame`. -/
theorem not_drainFrame {Sd : Nat} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {lines : Nat → BitVec 64 × Nat} {m : MachineData} {F p q : BitVec 64}
    (hrsp : rspOf m = F - 8#64) (hrdi : reg m .rdi = p) (hoff : OffRt σ T tbs off lines q)
    (hmap : (m.dmem.get? q).isSome) (hs : ¬ wakeSt F (Sd + drainFrame) q)
    (hc : ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q) : ¬ DrainFrame Sd σ T lines m q := by
  rintro (h | h | h | h | ⟨i, hi, h⟩)
  · refine hs ?_
    unfold scratch at h
    rw [hrsp] at h
    unfold wakeSt InRange at *
    omega
  · rw [hrdi] at h; exact hc h
  · exact hoff.1 h
  · rw [Option.isNone_iff_eq_none] at h; rw [h] at hmap; cases hmap
  · exact hoff.2.2 i hi (.inr h)

end

/-- The counter's bytes are the `Pool`'s, at offsets `128` to `136`. -/
theorem counter_off {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (h : InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i)) : 128 ≤ i ∧ i < 136 := by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have e1 : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + 128 := toNat_add_ofNat _ _ (by
    unfold poolCounter; omega)
  have e2 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1, e2] at h
  omega

section
variable [Host]

/-- What the join takes of the bytes `drain` must leave, from `drain`'s call `m` (memory `d`,
runtime at `σ`, scratches `lines`) for the `Pool` at `p` (workers at `wp`, `T` of them): the `Pool`,
the workers' array, the statics and the frame's word at `F + 160` off the runtime's state (`OffRt`),
mapped, no row of the table's rows (`pos 0` to `pos N` of the chunks `cp`); the `Pool`, the array and
the statics off `drain`'s stack; the `Pool` apart from the frame, the array and the statics, the
frame apart from `GLOBAL_PANIC_COUNT`. -/
structure DrainOff (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (S : Nat) (F p wp : BitVec 64) (cp : Nat → BitVec 64)
    (pos : Nat → Nat) (N : Nat) (d : DataMem) : Prop where
  off : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q ∨ InRange (slot F 160) 8 q) →
    OffRt σ T tbs off lines q ∧ (d.get? q).isSome ∧
      ∀ i, pos 0 ≤ i → i < pos N → ¬ rowReg .srow cp i q
  low : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) → ¬ low F S q
  frameP : Apart (F - 8#64) 176 p poolBytes
  frameG : Apart (F - 8#64) 176 (addrOf globalPanicCountLabel) 8
  poolG : Apart p poolBytes (addrOf globalPanicCountLabel) 8
  poolW : Apart p poolBytes wp (workerBytes * T)
  poolS : ∀ q, InRange p poolBytes q → ¬ Statics q
  frameMapped : Mapped d (F - 8#64) 176

/-- **After `drain`'s return, the `SET` dispatch's join**: from `drain`'s call (`PCall`, memory `d0`
before the publication) and `drain`'s run (`AppendPost`, RSP back at `F`), with the bytes the join
reads left by `drain` (`DrainOff`), the machine reaches `.LBB507_311`, RSP `F`, memory as `drain` left
it but in the `Pool`, and the `Pool` between two dispatches again (`PoolAt`). -/
theorem set_after_drain {K0 : Nat} (hcode : Placed code K0) {rt : Runtime} {S Sw Sd : Nat}
    {σ : RtState} {F it cell : BitVec 64} {n C : Nat} {dp p wp : BitVec 64} {T w0 : Nat} {d0 : DataMem}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {cp : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos : Nat → Nat} {N : Nat} (hF : FrameFit S F) (hsd : Sd + drainFrame ≤ S)
    (hpool : PoolAt p wp T d0) {st : MachineState}
    (hc : PCall .set (K0 + b305Offset) Sd rt σ F it cell n C dp p wp T w0 Sw d0 st)
    (hd : DrainOff σ T tbs off lines S F p wp cp pos N st.data.dmem) {m' : MachineData}
    (hpost : AppendPost Tbl.set.kind cp bytes pos N Sd σ T lines st.data m') (hrsp' : reg m' .rsp = F)
    (hdf' : m'.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_311" ∧
      reg st'.data .rsp = F ∧ st'.data.df = false ∧ Kept m'.dmem st'.data.dmem ∧
      SameOutside m'.dmem st'.data.dmem (InRange p poolBytes) ∧ PoolAt p wp T st'.data.dmem)
      ⟨m', Host.addrOf (K0 + b305Offset + Tbl.set.pRet)⟩ := by
  obtain ⟨-, -, hrsp, hrdi, -, -, -, -, hk0, -, hlk, hr13c, hjoin, hpk0, harr0, hst0⟩ := hc
  obtain ⟨hbytes, ⟨hsv, hkm⟩, -⟩ := hpost
  set m := st.data with hm
  have hrspm : rspOf m = F - 8#64 := hrsp
  have hpb := PoolAt.bytes hpool
  -- `drain` keeps a byte the join reads.
  have keep : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q ∨
      InRange (slot F 160) 8 q) → ¬ wakeSt F (Sd + drainFrame) q →
      ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q → m'.dmem.get? q = m.dmem.get? q :=
    fun q hq hs hcn ↦ by
      obtain ⟨hoff, hmap, hrow⟩ := hd.off q hq
      exact (hbytes q (not_drainFrame hrspm hrdi hoff hmap hs hcn)).2 hrow
  have hnc : ∀ q, ¬ InRange p poolBytes q → ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 q :=
    fun q hq hin ↦ hq (inRange_shift hin (by decide) (by decide))
  have hnw : ∀ q, (InRange p poolBytes q ∨ InRange wp (workerBytes * T) q ∨ Statics q) →
      ¬ wakeSt F (Sd + drainFrame) q := fun q hq h ↦ hd.low q hq (wakeSt_low hF hsd h)
  have hPi : ∀ {i : Nat}, i < poolBytes → InRange p poolBytes (p + BitVec.ofNat 64 i) := fun hi ↦
    inRange_off0 hi (by decide)
  -- A `Pool` byte off the counter, kept by `drain`.
  have keepP : ∀ i < poolBytes, (i < 128 ∨ 136 ≤ i) →
      m'.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi hic ↦
    keep _ (.inl (hPi hi)) (hnw _ (.inl (hPi hi))) fun h ↦ by
      have := counter_off hpb.2 hi h
      omega
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (inRange_off0 hi (by decide)))
  have keepS : ∀ q, Statics q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
    keep q (.inr (.inr (.inl hq))) (hnw q (.inr (.inr hq))) (hnc q fun h ↦ hd.poolS q h hq)
  have hjoin' : JoinAt p m'.dmem := hjoin.of_agree hkm
    (fun i hi1 hi2 ↦ keepP i hi2 (by unfold poolEntry at hi1; omega)) (fun i hi ↦ keepS _ (hGS i hi))
  -- The frame's word at `F + 160`: no `Pool` byte, off `drain`'s stack.
  have hlk0 : WordAt m.dmem (slot F 160) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat := hlk
  have hlk' : WordAt m'.dmem (slot F 160) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat :=
    hlk0.of_agree fun i hi ↦ by
      have hfr : InRange (F - 8#64) 176 (slot F 160 + BitVec.ofNat 64 i) :=
        frame_of_inRange hF (slot_inRange (by omega) hF.hi)
      refine keep _ (.inr (.inr (.inr (inRange_off0 hi (by decide))))) (slot_not_wakeSt hF hsd (by omega))
        (hnc _ fun h ↦ not_inRange_of_apart hd.frameP hF.noWrap hpb.2 h hfr)
  have hrsp'' : reg m' .rsp = F := hrsp'
  have hr13 : reg m' .r13 = p := (hsv .r13 rfl).trans hr13c
  have hpc : Host.addrOf (K0 + b305Offset + Tbl.set.pRet) = Host.addrOf (K0 + b316Offset + 0) := by
    congr 1
  refine Eventually.mono (set_join (joinSeg_placed hcode) (st := ⟨m', Host.addrOf (K0 + b305Offset + Tbl.set.pRet)⟩)
      hpc hrsp'' hdf' hr13 ⟨hjoin', fun i hi ↦ hkm _ (hd.frameMapped i hi), hF.noWrap, hlk', hd.frameP,
        hd.poolG, hd.frameG⟩)
    fun st' ⟨hpc', hrsp2, hdf2, hjp⟩ ↦ ⟨hpc', hrsp2, hdf2, hjp.kept, fun q hq ↦ hjp.same q fun ⟨i, hi, _, e⟩ ↦
      hq (e ▸ hPi hi), ?_⟩
  -- The `Pool` between two dispatches again.
  have hjw : ∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = m'.dmem.get? q := fun q hq ↦
    hjp.same q fun ⟨i, hi, _, e⟩ ↦ hq (e ▸ hPi hi)
  refine PoolAt.of_join hpool (fun q hq ↦ hjp.kept q (hkm q (hk0 q hq))) (fun i hi hP hJ ↦ ?_)
    (fun q hq ↦ ?_) (fun q hq ↦ ?_) hjp.lock hjp.panicLock hjp.payload
  · rw [hjp.same _ fun ⟨j, hj, hJj, e⟩ ↦ hJ (by
      have e' := congrArg BitVec.toNat e
      rw [toNat_add_ofNat _ _ (by have := hpb.2; unfold NoWrap at this; omega),
        toNat_add_ofNat _ _ (by have := hpb.2; unfold NoWrap at this; omega)] at e'
      rw [show i = j by omega]; exact hJj),
      keepP i hi (by unfold PubOff at hP; omega)]
    exact hpk0 i hi hP
  · have hnp : ¬ InRange p poolBytes q := not_inRange_of_apart hd.poolW hpb.2 (PoolAt.array hpool).2 hq
    rw [hjw q hnp, keep q (.inr (.inl hq)) (hnw q (.inr (.inl hq))) (hnc q hnp)]
    exact harr0 q hq
  · have hnp : ¬ InRange p poolBytes q := fun h ↦ hd.poolS q h hq
    rw [hjw q hnp, keepS q hq]
    exact hst0 q hq
end
end

end ProverX64V3Clmul.Trace.Append
