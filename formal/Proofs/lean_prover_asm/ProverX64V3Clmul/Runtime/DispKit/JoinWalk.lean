module

public import ProverX64V3Clmul.Runtime.DispKit.End

/-!
# Inline pool dispatches: the locks' release (x86-64)

From the end of the site's wait: the panic lock taken and both locks released without a wake and no payload, `IN_TASK`
cleared, to the dispatch's end (`unlockGood`, `unS`: region `0` the frame, `1` `IN_TASK`, `2` the `Pool`, `3`
`GLOBAL_PANIC_COUNT`): `unlock_step`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange apart_symm)

@[expose] public section

/-- `IN_TASK`'s aliases at the locks' release: the frame word at `itO`, or the registers `itR`
where there are some (`DispSite.itRegs`). -/
def unAl (itO : Nat) : List Reg64 → List (Sym × Nat × Int)
  | [] => [(.load 0 itO 8, 1, 0)]
  | x :: l => (x :: l).map fun y ↦ (.reg y, 1, 0)

/-- The locks' release's state: the frame, `IN_TASK` (aliased by `unAl`), the `Pool` (`pR`, and
with `lk` the frame word at `lockO` its dispatch lock; without, the release computes the lock's
address from `pR`; the registers `lkR` its dispatch lock, `DispSite.lockRegs`),
`GLOBAL_PANIC_COUNT`. -/
def unS (fsz itO lockO : Nat) (pR : Reg64) (itR : List Reg64 := []) (lk : Bool := true)
    (lkR : List Reg64 := []) : SState :=
  initRo [3] [fsz, 1, 640, 8] [(.rsp, .ptr 0 16), (pR, .ptr 2 0)] [(globalPanicCountLabel, 3)] []
    (unAl itO itR ++ (if lk then [(.load 0 lockO 8, 2, 536)] else []) ++
      lkR.map fun y ↦ (.reg y, 2, 536))

/-- The release writes in the `Pool` only the two locks' futex words and the payload's first
word, `0`. -/
def poolW (S : SState) : Bool :=
  keepsOff 2 640 [(536, 540), (544, 548), (552, 560)] S.mem && wroteAt 2 536 4 (.lit 0) S.mem &&
    wroteAt 2 544 4 (.lit 0) S.mem && wroteAt 2 552 8 (.lit 0) S.mem

/-- The `Pool`'s offsets that the release writes (`poolW`). -/
def UnlockOff (i : Nat) : Prop := (536 ≤ i ∧ i < 540) ∨ (544 ≤ i ∧ i < 548) ∨ (552 ≤ i ∧ i < 560)

/-- **The release's way out**: at the dispatch's end (`endOk` with every slot), the `Pool`'s writes
`poolW`. -/
def unlockGood (K : DispSite) (kr : List Reg64) (lf : Leaf) : Bool :=
  endOk K (knDrain K kr) K.slots [2] lf.S lf.stop && poolW lf.S

end

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState}
  {n : Nat} {sh : MachineState}

omit [Host] in
/-- A pool byte off the counter. -/
theorem not_counter {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (h : i < 128 ∨ 136 ≤ i) :
    ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have e1 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add_ofNat _ _ (by omega)
  have e2 : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + 128 := toNat_add_ofNat _ _ (by
    unfold poolCounter; omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e1, e2] at hin
  omega

omit [Host] in
/-- The counter's bytes are the `Pool`'s. -/
theorem counter_pool {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange p poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
  rw [add_add_ofNat]
  exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolCounter poolBytes; omega)

/-- The locks' release's environment: the frame, `IN_TASK`, the `Pool`, `GLOBAL_PANIC_COUNT`. -/
@[expose] def unEnv [Kraken.Labels] (K : DispSite) (c : DispCtx) (p : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(c.base, K.fsz), (c.X.it, 1), (p, poolBytes), (addrOf globalPanicCountLabel, 8)]
    with roRegions := [3] }

/-- **The locks' release**: from the release's head (`un`) with the `Pool` at `p` (the dispatch
lock taken, the panic lock free and not poisoned, no payload, no panic), `IN_TASK`'s address in
the frame word `itO` (no `itRegs`) or in the registers `itRegs`, with `lk` the lock's in the frame
word `lockO`, and in the registers `lockRegs`, to the dispatch's end: `IN_TASK` cleared, the locks
released, the payload's word `0`, `outRegs` the named values. -/
theorem unlock_step (hp : Placed code k) {p : BitVec 64} {jt : List (Nat × Nat)}
    {cuts : List Nat} {pR : Reg64} {kr : List Reg64} {un lockO : Nat} {lk : Bool} {lvU : List Leaf}
    (hU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU)
    (okU : leavesOk (unlockGood K kr) unlockBad lvU = true) {d0 : MachineData} {st : MachineState}
    (hwf : (unEnv K c p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + un))
    (hrsp : reg st.data .rsp = c.base + 16#64) (hpR : reg st.data pR = p)
    (hitW : K.itRegs = [] → WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat)
    (hitR : ∀ r ∈ K.itRegs, reg st.data r = c.X.it)
    (hlockW : lk = true → WordAt st.data.dmem (c.base + BitVec.ofNat 64 lockO) 8
      (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hlockR : ∀ r ∈ K.lockRegs, reg st.data r = p + BitVec.ofNat 64 poolDispatchLock)
    (hl : WordAt st.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1)
    (hpl : WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0)
    (hpp : WordAt st.data.dmem (p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0)
    (hpay : WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0)
    (hnp : NoPanic st.data.dmem)
    (hkn : ∀ x v, knDrain K kr x v = true → reg st.data x = v.eval c d0)
    (hsl : ∀ s ∈ K.slots, s.2.1 = 8 →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      st.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i))) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + K.done) ∧
      rspOf st'.data = c.base + 16#64 ∧ st'.data.df = st.data.df ∧
      (∀ r ∈ K.outRegs, reg st'.data r.1 = r.2.eval c d0) ∧
      Kept st.data.dmem st'.data.dmem ∧ st'.data.dmem.get? c.X.it = some 0 ∧
      (∀ q, q ≠ c.X.it → ¬ InRange p poolBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ i < poolBytes, ¬ UnlockOff i →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0) st := by
  set env := unEnv K c p st.data with henv
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  have hb2 : env.regions[2]? = some (p, poolBytes) := rfl
  have hLlk (h : lk = true) : env.load 0 lockO 8 = p + BitVec.ofNat 64 poolDispatchLock := by
    rw [eval_load (v := (p + BitVec.ofNat 64 poolDispatchLock).toNat) (hlockW h),
      ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match env (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      (allOf_of_forall fun x hx ↦ ?_)
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact hrsp
    · show reg st.data pR = p + BitVec.ofInt 64 0
      rw [hpR, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · rcases List.mem_append.mp hx with hx | hx
      swap
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        show reg st.data r = p + BitVec.ofInt 64 536
        rw [hlockR r hr]; rfl
      rcases List.mem_append.mp hx with hx | hx
      · revert hx hitW hitR
        cases K.itRegs with
        | nil =>
          intro hitW _ hx
          obtain rfl := List.mem_singleton.mp hx
          show env.load 0 K.itO 8 = c.X.it + BitVec.ofInt 64 0
          rw [eval_load (v := c.X.it.toNat) (hitW rfl), ProverX64V3Clmul.Trace.ofNat_toNat',
            ProverX64V3Clmul.Trace.add_ofInt_zero]
        | cons y l =>
          intro _ hitR hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          show reg st.data r = c.X.it + BitVec.ofInt 64 0
          rw [hitR r hr, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · split at hx
        · next h =>
          obtain rfl := List.mem_singleton.mp hx
          show env.load 0 lockO 8 = p + BitVec.ofInt 64 536
          rw [hLlk h]; rfl
        · exact absurd hx List.not_mem_nil
  have hbad : ∀ cc ∈ unlockBad, cc.1.eval env = !cc.2 := by
    intro cc hcc
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
      rw [eval_load (v := 0) (by
        show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
        rw [BitVec.add_zero]; exact hnp)]
      decide
    · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 548 1))
        (UnOp.apply (.zext .W8) .W32 (env.load 2 548 1))) (BitVec.ofNat 64 0)) = false
      rw [eval_load (v := 0) hpp]; decide
    · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 2 544 4) = true
      rw [eval_load (v := 0) hpl]; decide
    · show CmpOp.apply .eq .W32 (env.load 2 536 4) (BitVec.ofNat 64 2) = false
      rw [eval_load (v := 1) hl]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 552 8) (env.load 2 552 8))
        (BitVec.ofNat 64 0) = true
      rw [eval_load (v := 0) hpay]; decide
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 552 8) (env.load 2 552 8))
        (BitVec.ofNat 64 0)) = false
      rw [eval_load (v := 0) hpay]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = true
      rw [eval_load (v := 0) (by
        show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
        rw [BitVec.add_zero]; exact hnp)]
      decide
  refine walk_cases hp hU hwf (leavesOk_retOk okU) hpc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good okU hbad hlf hcs
  simp only [unlockGood, Bool.and_eq_true] at hg
  obtain ⟨hend, hpw⟩ := hg
  simp only [poolW, Bool.and_eq_true] at hpw
  obtain ⟨⟨⟨hko, w536⟩, w544⟩, w552⟩ := hpw
  have hbase0 : env.base 0 = c.base := Env.base_eq hb0
  obtain ⟨e1, e2, e3, e4, e5⟩ := end_leaf (K := K) (d0 := d0) hwf hb0 hb1 (kn := knDrain K kr)
    hkn hsl hfr hend hm' hpc'
  have hw0 : ∀ {o m : Nat}, o + m ≤ poolBytes → m ≤ 8 → wroteAt 2 o m (.lit 0) lf.S.mem = true →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 o) m 0 := fun ho hm hw ↦
    wordAt_of_bytesAt' (x := BitVec.ofNat 64 0) (hm'.bytesAt_write hb2 ho (wroteAt_get hw))
      (Nat.pow_pos (by decide))
  refine .done _ ⟨e1, e2, hm'.df, e5, hm'.kept_ro hwf, e3, fun q hq hnp' ↦ e4 q hq fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb2] at hb; cases hb; exact hnp' hin,
    fun i hi hj ↦ ?_, hw0 (by decide) (by decide) w536, hw0 (by decide) (by decide) w544,
    hw0 (by decide) (by decide) w552⟩
  have := hm'.mem 2 p poolBytes hb2 i hi
  unfold memByte at this
  rw [keepsOff_none hko hi (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold UnlockOff at hj
    rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
  exact this

end

end ProverX64V3Clmul.DispKit
