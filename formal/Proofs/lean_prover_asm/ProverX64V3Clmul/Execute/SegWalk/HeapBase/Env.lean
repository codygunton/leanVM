module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.States
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Access
public import ProverX64V3Clmul.Execute.SegWalk.RunIn

/-!
# `heap_base::<Segment>` (x86-64): the walks' environment

`henv F sa out st rs ro`: the environment of a machine state `st` of `heap_base`'s body: region 0
the frame (the 88 bytes at `F`), region 1 the segment (272 bytes at `sa`), region 2 the result
(72 bytes at `out`), then the regions `rs`, those of `ro` read-only. RSP is `F + 8` in the body.

- `Base F sa out d`: the frame, the segment and the result data memory in `d`, not wrapping, apart.
- `Off`: a further region mapped, not wrapping, apart from the three.
- `henv_wf`: the environment is well formed when `Base` holds, each further region is `Off`, and
  a writable one is apart from the other further regions.
- `match_body`: `bodyS`'s state describes a body state.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime (RunCfg)

@[expose] public section

/-- The environment of `st` in `heap_base`'s body: the frame at `F`, the segment at `sa`, the
result at `out`, then `rs`, `ro` read-only. -/
abbrev henv (F sa out : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, frameBytes) :: (sa, 272) :: (out, 72) :: rs) vars ret with
    roRegions := ro }

/-- The frame, the segment and the result: data memory, not wrapping, apart, the run `E`'s. -/
structure Base (E : RunCfg) (F sa out : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d F frameBytes
  frameNw : NoWrap F frameBytes
  seg : Mapped d sa 272
  segNw : NoWrap sa 272
  res : Mapped d out 72
  resNw : NoWrap out 72
  fs : Apart F frameBytes sa 272
  fo : Apart F frameBytes out 72
  so : Apart sa 272 out 72
  own : ∀ d q, InRange F frameBytes q ∨ InRange sa 272 q ∨ InRange out 72 q → E.Rd d q ∧ E.Wr d q

/-- A further region: mapped, not wrapping, apart from the frame, the segment and the result, the run `E`'s to read. -/
def Off (E : RunCfg) (F sa out : BitVec 64) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F frameBytes b n ∧ Apart sa 272 b n ∧ Apart out 72 b n ∧
    ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i)

end

public section

theorem apart_symm' {a c : BitVec 64} {n k : Nat} (h : Apart a n c k) : Apart c k a n := by
  unfold Apart at *; omega

/-- **The environment is well formed**: each further region `rs[i]` is `Off`; a writable one
(`i + 3 ∉ ro`) is apart from the others. -/
theorem henv_wf {E : RunCfg} {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa out st.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa out st.dmem e.1 e.2)
    (hw : ∀ i (hi : i < rs.length), i + 3 ∉ ro →
      ∀ j (hj : j < rs.length), j ≠ i → Apart rs[i].1 rs[i].2 rs[j].1 rs[j].2) :
    (henv F sa out st rs ro vars ret).WFRo := by
  have hget : ∀ r b n, (henv F sa out st rs ro vars ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = frameBytes) ∨ (r = 1 ∧ b = sa ∧ n = 272) ∨
        (r = 2 ∧ b = out ∧ n = 72) ∨ (∃ i, ∃ hi : i < rs.length, r = i + 3 ∧ rs[i] = (b, n)) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | _ | _ | i
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h
      exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
    · simp only [List.getElem?_cons_succ] at h
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
      exact .inr (.inr (.inr ⟨i, hi, rfl, e⟩))
  have hoff : ∀ i (hi : i < rs.length), Off E F sa out st.dmem rs[i].1 rs[i].2 := fun i hi ↦
    hrs _ (List.getElem_mem hi)
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hwr hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frameNw
    · exact hb.segNw
    · exact hb.resNw
    · have := (hoff i hi).2.1; rw [he] at this; exact this
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frame
    · exact hb.seg
    · exact hb.res
    · have := (hoff i hi).1; rw [he] at this; exact this
  · rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨j, hj, rfl, he'⟩
    all_goals try exact absurd rfl hne
    · exact hb.fs
    · exact hb.fo
    · have := (hoff j hj).2.2.1; rw [he'] at this; exact this
    · exact apart_symm' hb.fs
    · exact hb.so
    · have := (hoff j hj).2.2.2.1; rw [he'] at this; exact this
    · exact apart_symm' hb.fo
    · exact apart_symm' hb.so
    · have := (hoff j hj).2.2.2.2.1; rw [he'] at this; exact this
    · have := (hoff i hi).2.2.1; rw [he] at this; exact apart_symm' this
    · have := (hoff i hi).2.2.2.1; rw [he] at this; exact apart_symm' this
    · have := (hoff i hi).2.2.2.2.1; rw [he] at this; exact apart_symm' this
    · have := hw i hi hwr j hj (fun e ↦ hne (by rw [e])); rw [he, he'] at this; exact this

/-- **The environment's regions are the run's**: the further ones to read, a writable one to write. -/
theorem henv_in {E : RunCfg} {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base E F sa out st.dmem)
    (hrs : ∀ e ∈ rs, Off E F sa out st.dmem e.1 e.2)
    (hw : ∀ i (hi : i < rs.length), i + 3 ∉ ro → ∀ j < rs[i].2, E.Wr st.dmem (rs[i].1 + BitVec.ofNat 64 j)) :
    Callee.OIn E (henv F sa out st rs ro vars ret) := by
  intro r b n h i hi
  match r, h with
  | 0, h => cases h; exact (hb.own _ _ (.inl (ProverAsm.Runtime.inRange_at _ hi))).imp_right fun h _ ↦ h
  | 1, h => cases h; exact (hb.own _ _ (.inr (.inl (ProverAsm.Runtime.inRange_at _ hi)))).imp_right fun h _ ↦ h
  | 2, h => cases h; exact (hb.own _ _ (.inr (.inr (ProverAsm.Runtime.inRange_at _ hi)))).imp_right fun h _ ↦ h
  | r + 3, h =>
    obtain ⟨hr, e⟩ := List.getElem?_eq_some_iff.mp (show rs[r]? = some (b, n) from h)
    have ho := hrs _ (List.getElem_mem hr)
    have hw' := hw r hr
    rw [e] at ho hw'
    exact ⟨ho.2.2.2.2.2 i hi, fun hro ↦ hw' hro i hi⟩

/-- `henv_in` with no further region. -/
theorem henv_in0 {E : RunCfg} {F sa out : BitVec 64} {st : MachineData} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hb : Base E F sa out st.dmem) : Callee.OIn E (henv F sa out st [] ro vars ret) :=
  henv_in hb (fun _ h ↦ nomatch h) fun _ h ↦ absurd h (Nat.not_lt_zero _)

/-- `henv_in` with one further region, to read. -/
theorem henv_in1 {E : RunCfg} {F sa out b : BitVec 64} {n : Nat} {st : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hb : Base E F sa out st.dmem) (ho : Off E F sa out st.dmem b n) : Callee.OIn E (henv F sa out st [(b, n)] [3] vars ret) :=
  henv_in hb (fun e he ↦ by rw [List.mem_singleton.1 he]; exact ho) fun i hi hw ↦ absurd (by
    have : i = 0 := Nat.lt_one_iff.1 hi
    rw [this]; exact List.mem_singleton_self _) hw

variable [Kraken.Labels]

/-- RSP at the frame's offset `8`. -/
theorem henv_rsp {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = F + 8#64) :
    st.regs.get64 .rsp = (Sym.ptr 0 8).eval (henv F sa out st rs ro vars ret) := by
  show rspOf st = F + BitVec.ofInt 64 8
  rw [h]; rfl

/-- A register at a region's base. -/
theorem henv_ptr {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Reg64} {i : Nat}
    {b : BitVec 64} (hb : (henv F sa out st rs ro vars ret).base i = b) (h : st.regs.get64 r = b) :
    st.regs.get64 r = (Sym.ptr i 0).eval (henv F sa out st rs ro vars ret) := by
  show st.regs.get64 r = _ + BitVec.ofInt 64 0
  rw [hb, h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Kraken.Labels] in
/-- The base of region `r + 3`. -/
theorem henv_base {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) : (henv F sa out st rs ro vars ret).base (r + 3) = b := by
  simp [Env.base, Env.ofMachine, hr]

omit [Kraken.Labels] in
theorem henv_base0 {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (henv F sa out st rs ro vars ret).base 0 = F := by
  simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem henv_base1 {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (henv F sa out st rs ro vars ret).base 1 = sa := by
  simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem henv_base2 {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (henv F sa out st rs ro vars ret).base 2 = out := by
  simp [Env.base, Env.ofMachine]

/-- A leaf's register at a region pointer `ptr i o`. -/
theorem leaf_ptr {env : Env} {S : SState} {st' : MachineData} (hm : Match env S st') {r : Reg64}
    {i : Nat} {o : Int} (h : S.reg r = some (.ptr i o)) :
    st'.regs.get64 r = env.base i + BitVec.ofInt 64 o :=
  hm.regs r _ h

/-- A leaf's vector register as its atom keeps its lanes. -/
theorem leaf_vreg {env : Env} {S : SState} {st' : MachineData} (hm : Match env S st') {r : RegMm}
    (h : S.vreg r = some (xL r)) : ∀ j < 8, lane64 (st'.zmms.get512 r) j = lane64 (env.zmms r) j := by
  intro j hj
  rw [hm.vregs r _ h j (by rw [show AvxWidth.W512.bits = 512 from rfl]; omega)]
  simp [vlaneAt, xL, mkLanes, hj, Sym.eval]

omit [Kraken.Labels] in
theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' →
    AllOf P (l ++ l')
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

/-- **`bodyS`'s state describes a body state**: RSP at the frame's offset `8`, R12 the segment,
R14 the result; the further regions `rs` of sizes `sizes`, the registers `k` and the aliases `al`
as given. -/
theorem match_body {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro sizes : List Nat} {k : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    {ret : BitVec 64} (hreg : RegionsOk sizes rs)
    (hk : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (henv F sa out st rs ro (fun _ ↦ 0) ret)) k)
    (hrsp : rspOf st = F + 8#64) (hr12 : reg st .r12 = sa) (hr14 : reg st .r14 = out)
    (hal : AllOf (fun p => p.1.eval (henv F sa out st rs ro (fun _ ↦ 0) ret) =
      (henv F sa out st rs ro (fun _ ↦ 0) ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (henv F sa out st rs ro (fun _ ↦ 0) ret) (bodyS ro sizes k al) st := by
  have hk' : AllOf (fun p => st.regs.get64 p.1 =
      p.2.eval (henv F sa out st rs ro (fun _ ↦ 0) ret)) (k ++ body) :=
    allOf_append hk ⟨henv_rsp hrsp, henv_ptr henv_base1 hr12, henv_ptr henv_base2 hr14, trivial⟩
  exact match_ofMachine_ro (m := st) (regions := (F, frameBytes) :: (sa, 272) :: (out, 72) :: rs)
    (vars := fun _ ↦ 0) (ret := ret) (ro := ro) (sregions := [frameBytes, 272, 72] ++ sizes)
    (known := k ++ body) (labels := []) (bounds := []) (aliases := al)
    (by simp only [List.cons_append, List.nil_append, RegionsOk, true_and]; exact hreg)
    hk' trivial trivial hal

/-- **`withX`'s body state describes a body state**, XMM0 to XMM3 their atoms. -/
theorem match_bodyX {F sa out : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro sizes : List Nat} {k : List (Reg64 × Sym)} {al : List (Sym × Nat × Int)}
    {ret : BitVec 64} (hm : Match (henv F sa out st rs ro (fun _ ↦ 0) ret) (bodyS ro sizes k al) st) :
    Match (henv F sa out st rs ro (fun _ ↦ 0) ret) (withX (bodyS ro sizes k al)) st :=
  (((hm.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
    (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
