module

public import ProverX64V3Clmul.Ntt.RowsDisp.Lock
public import ProverX64V3Clmul.Runtime.DispKit.Walk
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: the release of the pool's locks after the wait

After the wait the site takes the panic lock (`lock cmpxchg` at `pool + 544`), reads the poison byte and the payload
(`552`), which it clears, releases the panic lock and the dispatch lock (`xchg` of `0`), and goes on if there is no
payload. `join_run` runs this code for any site: the walk `lv` from `start` and its check are arguments. The dispatch
lock's address is the value `lk`: a word of the frame or a register.

The walk stops at the slow paths: a taken or contended lock, a panic in progress, the poison byte, a payload
(`joinBad`). The pool's words at the end of the wait exclude them. The code reads `rows`' stack argument again there.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (WaitEnd Released joinGood joinBad)

set_option Elab.async false

@[expose] public section

/-- At the end of the wait: region `0` the frame (RSP its offset `8`), `1` `POOL`'s 12 bytes, `2`
`GLOBAL_PANIC_COUNT`, `3` the `Pool`, in the register `pR`, `4` `rows`' stack argument, at the frame's offset `616`.
`1`, `2` and `4` are read-only; `lk` is the dispatch lock's address. -/
def joinS (pR : Reg64) (lk : Sym) : SState :=
  initRo [1, 2, 4] [616, 12, 8, 640, 8] [(.rsp, .ptr 0 8), (pR, .ptr 3 0)]
    [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(lk, 3, 536), (.ptr 0 616, 4, 0)]

/-- The walk's memory at the end of the wait: `poEnv`'s regions, and the stack argument. -/
def joEnv [Kraken.Labels] (B p : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 616), (addrOf poolLabel, poolStaticBytes), (addrOf globalPanicCountLabel, 8),
    (p, poolBytes), (B + BitVec.ofNat 64 616, 8)] with roRegions := [1, 2, 4] }

end

public section

section
variable [Kraken.Labels]

/-- **The walk's regions**: `poEnv`'s, and the argument's word, off the frame and the `Pool`. -/
theorem joEnv_wf {B p : BitVec 64} {d : MachineData} (h : (poEnv B p d).WFRo) (hm : Mapped d.dmem
    (B + BitVec.ofNat 64 616) 8)
    (hnw : NoWrap (B + BitVec.ofNat 64 616) 8) (h0 : Apart B 616 (B + BitVec.ofNat 64 616) 8)
    (h3 : Apart p poolBytes (B + BitVec.ofNat 64 616) 8) : (joEnv B p d).WFRo := by
  have low : ∀ {r : Nat}, r < 4 → (joEnv B p d).regions[r]? = (poEnv B p d).regions[r]? := fun {r} hr => by
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have top : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, 4 ≤ r → (joEnv B p d).regions[r]? = some (b, n) →
      r = 4 ∧ b = B + BitVec.ofNat 64 616 ∧ n = 8 := fun {r b n} hr hb => by
    have hl : r < 5 := (List.getElem?_eq_some_iff.mp hb).1
    obtain rfl : r = 4 := by omega
    replace hb : some (B + BitVec.ofNat 64 616, 8) = some (b, n) := hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hr hne h1 h2 => ?_⟩
  · rcases Nat.lt_or_ge r 4 with hl | hl
    · exact h.noWrap r b n (low hl ▸ hb)
    · obtain ⟨-, rfl, rfl⟩ := top hl hb
      exact hnw
  · rcases Nat.lt_or_ge r 4 with hl | hl
    · exact h.mapped r b n (low hl ▸ hb)
    · obtain ⟨-, rfl, rfl⟩ := top hl hb
      exact hm
  · have hr : r ∉ [1, 2, 4] := hr
    have hl : r < 4 := Nat.lt_of_not_le fun hl => hr (by rw [(top hl h1).1]; simp)
    rcases Nat.lt_or_ge r' 4 with hl' | hl'
    · refine h.disjointOf r r' b b' n n' (fun hx => hr ?_) hne (low hl ▸ h1) (low hl' ▸ h2)
      have hx : r ∈ [1, 2] := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega
    · obtain ⟨-, rfl, rfl⟩ := top hl' h2
      have : r = 0 ∨ r = 3 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        omega
      rcases this with rfl | rfl
      · replace h1 : some (B, 616) = some (b, n) := h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        exact h0
      · replace h1 : some (p, poolBytes) = some (b, n) := h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        exact h3

/-- The slow paths' conditions do not hold. -/
theorem joinBad_off {B p : BitVec 64} {d : MachineData} (h : WaitEnd p d.dmem) :
    ∀ x ∈ joinBad, x.1.eval (joEnv B p d) = !x.2 := by
  have hG : (joEnv B p d).load 2 0 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load (by
    show WordAt d.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
    rw [BitVec.add_zero]
    exact h.noPanic)
  have hL : (joEnv B p d).load 3 536 4 = BitVec.ofNat 64 1 := ProverX64V3Clmul.Trace.eval_load h.lock
  have hP : (joEnv B p d).load 3 544 4 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load h.panicLock
  have hB : (joEnv B p d).load 3 548 1 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load h.poison
  have hN : (joEnv B p d).load 3 552 8 = BitVec.ofNat 64 0 := ProverX64V3Clmul.Trace.eval_load h.payload
  intro x hx
  simp only [joinBad, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 ((joEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 ((joEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hG]
    decide
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 ((joEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 ((joEnv B p d).load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = true
    rw [hG]
    decide
  · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 ((joEnv B p d).load 3 548 1))
      (UnOp.apply (.zext .W8) .W32 ((joEnv B p d).load 3 548 1))) (BitVec.ofNat 64 0)) = false
    rw [hB]
    decide
  · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) ((joEnv B p d).load 3 544 4) = true
    rw [hP]
    decide
  · show CmpOp.apply .eq .W32 ((joEnv B p d).load 3 536 4) (BitVec.ofNat 64 2) = false
    rw [hL]
    decide
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((joEnv B p d).load 3 552 8) ((joEnv B p d).load 3 552 8))
      (BitVec.ofNat 64 0) = true
    rw [hN]
    decide
  · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((joEnv B p d).load 3 552 8) ((joEnv B p d).load 3 552 8))
      (BitVec.ofNat 64 0)) = false
    rw [hN]
    decide

end

section
variable [Host] {k : Nat}

/-- **The release of the pool's locks**, from the end of the wait (`start`) to `stop`: no slow path is taken. The
registers `rv` have their values over the state at the end of the wait. -/
theorem join_run (hk : NativeRustcX64.Placed code k) {cuts : List Nat} {start stop : Nat}
    {pR : Reg64} {lk : Sym} {rv : List (Reg64 × Sym)} {lv : List Leaf}
    (hw : run code jtD cuts start (joinS pR lk) = some lv)
    (hok : ProverX64V3Clmul.DispKit.leavesOk (joinGood stop rv) joinBad lv = true) {st : MachineState}
    {B p : BitVec 64} (hwf : (joEnv B p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + start))
    (hsp : rspOf st.data = B + 8#64) (hpR : reg st.data pR = p)
    (hlk : lk.eval (joEnv B p st.data) = p + BitVec.ofNat 64 poolDispatchLock) (h : WaitEnd p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + stop) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ (∀ y ∈ rv, reg st'.data y.1 = y.2.eval (joEnv B p st.data)) ∧
      Released p st.data.dmem st'.data.dmem) st := by
  have hm0 : Match (joEnv B p st.data) (joinS pR lk) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, ?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show reg st.data pR = p + BitVec.ofInt 64 0
      rw [hpR, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show lk.eval (joEnv B p st.data) = p + BitVec.ofInt 64 536
      exact hlk
    · show B + BitVec.ofInt 64 616 = B + BitVec.ofNat 64 616 + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      rfl
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok (joinBad_off h) hlf hcs
  simp only [joinGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hrsp⟩, hrv⟩, hwi⟩, hpw⟩, w536⟩, w544⟩, w552⟩ := hg
  rw [hstop] at hpc'
  have hb3 : (joEnv B p st.data).regions[3]? = some (p, poolBytes) := rfl
  have hw0 : ∀ {o n : Nat}, o + n ≤ poolBytes → ProverX64V3Clmul.Runtime.wroteAt 3 o n (.lit 0) lf.S.mem = true →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 o) n 0 := fun ho hw =>
    ProverX64V3Clmul.DispKit.wordAt_of_bytesAt' (x := BitVec.ofNat 64 0)
      (hm.bytesAt_write hb3 ho (ProverX64V3Clmul.Runtime.wroteAt_get hw)) (Nat.pow_pos (by decide))
  refine .done _ ⟨hpc', hm.regs .rsp _ hrsp, hm.df, fun y hy =>
    hm.regs y.1 _ (of_decide_eq_true (List.all_eq_true.mp hrv y hy)), fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_,
    fun i hi hn => ?_, hw0 (by decide) w536, hw0 (by decide) w544, hw0 (by decide) w552⟩
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => ?_
    rw [List.mem_singleton] at hr
    subst hr
    rw [hb3] at hb
    cases hb
    exact hq hin
  · have := hm.mem 3 p poolBytes hb3 i hi
    unfold memByte at this
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hpw hi (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
    exact this

end

end

#guard_axioms join_run

end ProverX64V3Clmul.Ntt.RowsDisp
