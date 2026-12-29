module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.States
public import ProverX64V3Clmul.Pool.Fixups.Common

/-!
# `Mem::spread` (x86-64): the walks' environment

`senv F ma vp st rs ro`: the environment of a machine state `st` of `spread`'s body: region 0 the
frame (the 360 bytes at `F`: a callee's return address, the 296 bytes of locals, the six pushes,
the return address), region 1 the `Mem` (768 bytes at `ma`, R12), region 2 `v` (24 bytes at `vp`,
R15, read-only), then the regions `rs`, those of `ro` read-only. RSP is `F + 8` in the body.

- `Base F ma vp d`: the frame, the `Mem` and `v` data memory in `d`, not wrapping, apart.
- `senv_wf`: the environment is well formed when `Base` holds, each further region is mapped, does
  not wrap and is apart from the frame and the `Mem`, and a writable one is apart from `v` and
  from the other further regions.
- `match_body`: `bodyS`'s state describes a body state.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The environment of `st` in `spread`'s body: the frame at `F`, the `Mem` at `ma`, `v` at `vp`
(read-only), then `rs`, `ro` read-only. -/
abbrev senv (F ma vp : BitVec 64) (st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((F, frameBytes) :: (ma, 768) :: (vp, 24) :: rs) vars ret with
    roRegions := 2 :: ro }

/-- The frame, the `Mem` and `v`: data memory, not wrapping, apart. -/
structure Base (F ma vp : BitVec 64) (d : DataMem) : Prop where
  frame : Mapped d F frameBytes
  frameNw : NoWrap F frameBytes
  mem : Mapped d ma 768
  memNw : NoWrap ma 768
  v : Mapped d vp 24
  vNw : NoWrap vp 24
  fm : Apart F frameBytes ma 768
  fv : Apart F frameBytes vp 24
  mv : Apart ma 768 vp 24

/-- A further region: mapped, not wrapping, apart from the frame and the `Mem`. -/
def Off (F ma : BitVec 64) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop :=
  Mapped d b n ∧ NoWrap b n ∧ Apart F frameBytes b n ∧ Apart ma 768 b n

end

public section

theorem Base.kept {F ma vp : BitVec 64} {d d' : DataMem} (h : Base F ma vp d) (hk : Kept d d') :
    Base F ma vp d' :=
  ⟨fun i hi ↦ hk _ (h.frame i hi), h.frameNw, fun i hi ↦ hk _ (h.mem i hi), h.memNw,
    fun i hi ↦ hk _ (h.v i hi), h.vNw, h.fm, h.fv, h.mv⟩

theorem Off.kept {F ma b : BitVec 64} {n : Nat} {d d' : DataMem} (h : Off F ma d b n)
    (hk : Kept d d') : Off F ma d' b n :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2⟩

theorem apart_symm' {a c : BitVec 64} {n k : Nat} (h : Apart a n c k) : Apart c k a n := by
  unfold Apart at *; omega

/-- **The environment is well formed**: each further region `rs[i]` is `Off`; a writable one
(`i + 3 ∉ ro`) is apart from `v` and from the others. -/
theorem senv_wf {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hb : Base F ma vp st.dmem)
    (hrs : ∀ e ∈ rs, Off F ma st.dmem e.1 e.2)
    (hw : ∀ i (hi : i < rs.length), i + 3 ∉ ro →
      Apart vp 24 rs[i].1 rs[i].2 ∧ ∀ j (hj : j < rs.length), j ≠ i → Apart rs[i].1 rs[i].2 rs[j].1 rs[j].2) :
    (senv F ma vp st rs ro vars ret).WFRo := by
  have hget : ∀ r b n, (senv F ma vp st rs ro vars ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = frameBytes) ∨ (r = 1 ∧ b = ma ∧ n = 768) ∨ (r = 2 ∧ b = vp ∧ n = 24) ∨
        (∃ i, ∃ hi : i < rs.length, r = i + 3 ∧ rs[i] = (b, n)) := by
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
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hwr hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frameNw
    · exact hb.memNw
    · exact hb.vNw
    · have := (hrs _ (he ▸ List.getElem_mem hi)).2.1
      exact this
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨i, hi, -, he⟩
    · exact hb.frame
    · exact hb.mem
    · exact hb.v
    · exact (hrs _ (he ▸ List.getElem_mem hi)).1
  · have hro : r ∉ 2 :: ro := hwr
    have hoff : ∀ i (hi : i < rs.length), Off F ma st.dmem rs[i].1 rs[i].2 := fun i hi ↦
      hrs _ (List.getElem_mem hi)
    rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨i, hi, rfl, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨j, hj, rfl, he'⟩
    all_goals try first
      | exact absurd rfl hne
      | exact absurd (List.mem_cons_self) hro
    · exact hb.fm
    · exact hb.fv
    · have := (hoff j hj).2.2.1; rw [he'] at this; exact this
    · exact apart_symm' hb.fm
    · exact hb.mv
    · have := (hoff j hj).2.2.2; rw [he'] at this; exact this
    · have := (hoff i hi).2.2.1; rw [he] at this; exact apart_symm' this
    · have := (hoff i hi).2.2.2; rw [he] at this; exact apart_symm' this
    · have hro' : i + 3 ∉ ro := fun h ↦ hro (List.mem_cons_of_mem _ h)
      have := (hw i hi hro').1; rw [he] at this; exact apart_symm' this
    · have hro' : i + 3 ∉ ro := fun h ↦ hro (List.mem_cons_of_mem _ h)
      have := (hw i hi hro').2 j hj (fun e ↦ hne (by rw [e])); rw [he, he'] at this; exact this

variable [Kraken.Labels]

/-- RSP at the frame's offset `8`. -/
theorem senv_rsp {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = F + 8#64) :
    st.regs.get64 .rsp = (Sym.ptr 0 8).eval (senv F ma vp st rs ro vars ret) := by
  show rspOf st = F + BitVec.ofInt 64 8
  rw [h]; rfl

/-- A register at a region's base. -/
theorem senv_ptr {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Reg64} {i : Nat} {b : BitVec 64}
    (hb : (senv F ma vp st rs ro vars ret).base i = b) (h : st.regs.get64 r = b) :
    st.regs.get64 r = (Sym.ptr i 0).eval (senv F ma vp st rs ro vars ret) := by
  show st.regs.get64 r = _ + BitVec.ofInt 64 0
  rw [hb, h, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Kraken.Labels] in
/-- The base of region `r + 3`. -/
theorem senv_base {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) : (senv F ma vp st rs ro vars ret).base (r + 3) = b := by
  simp [Env.base, Env.ofMachine, hr]

omit [Kraken.Labels] in
/-- The `Mem`'s region's base. -/
theorem senv_base1 {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (senv F ma vp st rs ro vars ret).base 1 = ma := by
  simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem senv_base2 {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (senv F ma vp st rs ro vars ret).base 2 = vp := by
  simp [Env.base, Env.ofMachine]

omit [Kraken.Labels] in
theorem senv_base0 {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (senv F ma vp st rs ro vars ret).base 0 = F := by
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

/-- A register a state keeps as its atom is the environment's. -/
theorem reg_of_keepsAll {env : Env} {S : SState} {m : MachineData}
    {rs : List Reg64} (hregs : ∀ r v, S.reg r = some v → reg m r = v.eval env)
    (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) : reg m r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hregs r _ this

omit [Kraken.Labels] in
theorem allOf_append {α : Type} {P : α → Prop} : ∀ {l l' : List α}, AllOf P l → AllOf P l' →
    AllOf P (l ++ l')
  | [], _, _, h' => h'
  | _ :: _, _, h, h' => ⟨h.1, allOf_append h.2 h'⟩

/-- **`bodyS`'s state describes a body state**: RSP at the frame's offset `8`, R12 the `Mem`, R15
`v`; the further regions `rs` of sizes `sizes`, the registers `k` and the aliases `al` as given;
XMM0 to XMM3 their atoms. -/
theorem match_body {F ma vp : BitVec 64} {st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro sizes : List Nat} {k : List (Reg64 × Sym)} {lab : List (Label × Nat)}
    {al : List (Sym × Nat × Int)} {ret : BitVec 64} (hreg : RegionsOk sizes rs)
    (hk : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (senv F ma vp st rs ro (fun _ ↦ 0) ret)) k)
    (hrsp : rspOf st = F + 8#64) (hr12 : reg st .r12 = ma) (hr15 : reg st .r15 = vp)
    (hlab : AllOf (fun p => (senv F ma vp st rs ro (fun _ ↦ 0) ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec) lab)
    (hal : AllOf (fun p => p.1.eval (senv F ma vp st rs ro (fun _ ↦ 0) ret) =
      (senv F ma vp st rs ro (fun _ ↦ 0) ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al) :
    Match (senv F ma vp st rs ro (fun _ ↦ 0) ret) (bodyS ro sizes k lab al) st := by
  have hk' : AllOf (fun p => st.regs.get64 p.1 = p.2.eval (senv F ma vp st rs ro (fun _ ↦ 0) ret)) (k ++ body) := by
    refine allOf_append hk ⟨senv_rsp hrsp, senv_ptr senv_base1 hr12, senv_ptr senv_base2 hr15, trivial⟩
  exact (((match_ofMachine_ro (m := st) (regions := (F, frameBytes) :: (ma, 768) :: (vp, 24) :: rs)
    (vars := fun _ ↦ 0) (ret := ret) (ro := 2 :: ro) (sregions := [frameBytes, 768, 24] ++ sizes)
    (known := k ++ body) (labels := lab) (bounds := []) (aliases := al)
    (by simp only [List.cons_append, List.nil_append, RegionsOk, true_and]; exact hreg)
    hk' hlab trivial hal).withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)
      |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
