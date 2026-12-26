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

`AfterDrain.lean` goes from `drain`'s call to here.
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


end

end ProverX64V3Clmul.Trace.Append
