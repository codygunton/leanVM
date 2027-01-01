module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Calls
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Witness.X64.FromCommitted.Tail.Walks

/-!
# `from_committed` after the tasks: to the padding's end

- `t331_step`: `IN_TASK` cleared; no padding if every block holds an input, else `malloc` of its extent;
- `t344_step`: `block_lanes_into` into it; `t354_step`: the lanes' `free`; `t359_step`: to the join (`t362`).

At the join `PadSt` is the padding: its tag and buffer (ghosts `31`, `32`) and the extent's words, or none.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (Regions InRegions)
open ProverAsm.Contract.KeccakGkr (BlockLanesSpec BlockLanesPre BlockLanesPost SlotAt slotRegions)
open ProverAsm.Contract.Layout (blockLanesWords)
open ProverAsm.Witness.X64.BlockLanes.Into (tabs tls0 usizeAt_of_wordAt wordAt_of_usizeAt wordAt_of_write eq_of_test
  ne_of_apart)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {x : Ctx} {g : Nat → BitVec 64} {st : MachineState}

/-- At directive `331`. -/
def P331 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop := BaseG x g ∧ RtNow x [] d.dmem ∧ d.df = false

/-- What holds from the padding's branch on. -/
def PB (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ g 30 = BitVec.ofNat 64 x.nB ∧ d.df = false

/-- After the `malloc` of the padding's extent. -/
def P344 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ x.written < x.nB ∧
    (g 33 = 0 ∨ (g 33 ≠ 0 ∧ (g 33).toNat % 8 = 0 ∧ RtNow x [(g 33, 2560000)] d.dmem))

/-- The padding's extent built. -/
def PPad (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ x.written < x.nB ∧ g 33 ≠ 0 ∧ (g 33).toNat % 8 = 0 ∧ PadDone x.depth (g 33) d.dmem

/-- After `block_lanes_into`: its lanes live. -/
def P354 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PPad x g d ∧ g 34 ≠ 0 ∧ g 35 ≠ 0 ∧ RtNow x [(g 35, 8 * (g 34).toNat), (g 33, 2560000)] d.dmem

/-- After the lanes' `free`. -/
def P359 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PPad x g d ∧ RtNow x [(g 33, 2560000)] d.dmem

/-- **The padding**, at its join: with blocks after the inputs its capacity and its extent at ghost `32`; else the tag. -/
def PadSt (x : Ctx) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  (x.written < x.nB → g 31 = 320000#64 ∧ g 32 ≠ 0 ∧ (g 32).toNat % 8 = 0 ∧ PadDone x.depth (g 32) d) ∧
    (¬ x.written < x.nB → g 31 = 18446744073709551615#64)

/-- The padding's block. -/
def padBs (x : Ctx) (b : BitVec 64) : List (BitVec 64 × Nat) :=
  if x.written < x.nB then [(b, 2560000)] else []

/-- At the join (`.LBB205_102`). -/
def P362 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ PadSt x g d.dmem ∧ RtNow x (padBs x (g 32)) d.dmem

theorem Ok.nB_lt (hx : Ok x) : x.nB < 2 ^ 64 := blocks_lt hx.nLog60

theorem Ok.written_lt (hx : Ok x) : x.written < 2 ^ 64 := Nat.lt_of_le_of_lt hx.writtenLe hx.nB_lt

omit [Host] in
/-- `malloc`'s block of `8` bytes or more is aligned to `8`. -/
theorem aligned8 {n : Nat} {p : BitVec 64} (h : MallocAligned n p) (hn : 8 ≤ n) : p.toNat % 8 = 0 :=
  h 3 (by decide) hn

/-- **From the tasks' end**: `IN_TASK` cleared, then the padding or none. -/
theorem t331_step (hp : Placed code k) (hx : Ok x) (hms : MallocSpec x.rt x.S')
    (hA : At2 k x.m0 224 x.Out Hn t331 (P331 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 224 x.Out Hn t362 (P362 x) g' st' (rtRel x.own)) ∨
        ∃ g', At2 k x.m0 224 x.Out Hn t344 (P344 x) g' st' (rtRel x.own)) st := by
  obtain ⟨hB, hrt, hdf⟩ := hA.p
  have h25 := hB.2.2.2.1
  have h29 := hB.2.2.2.2.2.2.2
  have hbl : blocksS.eval (t331.envAt k g st.data) = BitVec.ofNat 64 x.nB := blocksS_eval h25 hx.nLog60
  have hult := ult_eval (env := t331.envAt k g st.data) (a := .var 29) (b := blocksS) h29 hbl hx.written_lt hx.nB_lt
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v331 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- every block holds an input
    have hw : ¬ x.written < x.nB := fun h ↦ by
      have h1 : (!(SBool.cmp .ult .W64 (.var 29) blocksS).eval (t331.envAt k g st.data)) = true := hc.1
      rw [hult, decide_eq_true h] at h1; cases h1
    have hl := hx.leaf5 hA rfl hB hm (lim := LI) (by decide) chk_331.1
    have hB' : BaseG x (gOf σNone (t331.envAt k g st.data)) := hB.congr fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := t362) (σ := σNone) (p := 5) (lim := LI) chk_331.2.1
      (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (frameAlign_ok hx (.inl rfl) rfl hB')
      (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h)) ⟨⟨hB', hbl, hm.df.trans hdf⟩,
        ⟨fun h ↦ absurd h hw, fun _ ↦ rfl⟩, ?_⟩⟩)
    unfold padBs
    rw [ite_eq_right hw]
    exact hrt.leaf (hm.kept_ro hA.wf) hl
  · -- `malloc` of the padding's extent
    have hw : x.written < x.nB := by
      have h1 : (!(SBool.cmp .ult .W64 (.var 29) blocksS).eval (t331.envAt k g st.data)) = false := hc.1
      rw [hult] at h1
      exact of_decide_eq_true (by simpa using h1)
    have hl := hx.leaf5 hA rfl hB hm (lim := LI) (by decide) chk_331.2.2.1
    have hr := rsp_call (.inl rfl) hB hm chk_331.2.2.2.1
    have hrdi : (reg st1.data .rdi).toNat = 2560000 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ chk_331.2.2.2.2.1]; rfl
    obtain ⟨σ, hpre, -, hpost⟩ := hx.mallocEff hA rfl hB hm hr (hrt.leaf (hm.kept_ro hA.wf) hl)
    refine (At2.call hA hm hpc (B := t344) (hms σ) ⟨hpre, by rw [hrdi]; decide,
      .of_sub hx.align hr (by decide) (hm.df.trans hdf)⟩ rfl (σ := σ344)
      (res := [(.rax, 33)]) (resM := []) (p := 5) (lim := LI) (clim := []) (cp := [])
      (Rc := Rc x σ (fun _ ↦ False) st1.data) chk_331.2.2.2.2.2 fun st2 ⟨hal, hdf2⟩ ↦ ?_).mono
      fun st2 h ↦ .inr ⟨_, h⟩
    obtain ⟨heff, -, hres⟩ := hpost st2 hal
    have hB' : BaseG x (gC σ344 [(.rax, 33)] [] (t331.envAt k g st.data) st2.data) := hB.congr fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
      frameAlign_ok hx (.inl rfl) rfl hB',
      fun a h ↦ (covered_cov (gC_gok σ344 [(.rax, 33)] [] (t331.envAt k g st.data) st2.data) rfl
        (H' := Hn (gC σ344 [(.rax, 33)] [] (t331.envAt k g st.data) st2.data)) (fun a h ↦ h) a h).elim .inl
          fun h ↦ .inr (.inl h), ⟨hB', hbl, hdf2⟩, hw, ?_⟩
    rcases hres with ⟨h0, -⟩ | ⟨h0, hal8, h⟩
    · exact .inl h0
    · rw [hrdi] at hal8 h
      exact .inr ⟨h0, aligned8 hal8 (by decide), h⟩

/-- **The join with the padding.** -/
theorem t359_edge (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {st1 : MachineState}
    {S : SState} (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs) (hborn : A.dirty = t362.dirty)
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 362))
    (hw : writesWithin S [] = true) (he : edgeOk2 σPad A t362 5 S [] = true) (h : P359 x g st.data) :
    ∃ g', At2 k x.m0 224 x.Out Hn t362 (P362 x) g' st1 (rtRel x.own) := by
  obtain ⟨⟨⟨hB, h30, hdf⟩, hlt, h33, hal, hpad⟩, hrt⟩ := h
  have hl := hx.leaf5 hA hrs hB hm (lim := []) (by decide) hw
  have hB' : BaseG x (gOf σPad (A.envAt k g st.data)) := hB.congr fun j hj ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨_, hA.next hm hpc (B := t362) (σ := σPad) (p := 5) (lim := []) he (fresh2_none (Nat.le_refl _))
    (fun q hq ↦ by cases hq) (frameAlign_ok hx (.inl rfl) rfl hB')
    (covered_cov (ex := []) (fun _ _ ↦ rfl) (by
      rw [List.append_nil, hborn, List.all_eq_true]
      intro q hq
      have hr : ∀ r, rmap σPad [] A.toCut t362.toCut r = rmap σPad [] t362.toCut t362.toCut r := fun r ↦ by
        unfold rmap; rw [hrs]; rfl
      have : (covered σPad [] t362 t362 q) = true := by
        revert q; decide
      unfold covered at this ⊢
      simpa only [hr] using this) (fun _ h ↦ h))
    ⟨⟨hB', h30, hm.df.trans hdf⟩, ⟨fun _ ↦ ⟨rfl, h33, hal, hpad.leaf hrt (List.mem_singleton_self _) hl⟩,
      fun h ↦ absurd hlt h⟩, ?_⟩⟩
  unfold padBs
  rw [ite_eq_left hlt]
  exact hrt.leaf (hm.kept_ro hA.wf) hl

/-- **After the lanes' `free`.** -/
theorem t359_step (hp : Placed code k) (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn t359 (P359 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 224 x.Out Hn t362 (P362 x) g' st' (rtRel x.own)) st :=
  At2.walk hp hA (cuts := cuts) (jt := jt) v359 ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ .done _ (t359_edge hx hA rfl rfl hm hpc chk_359.1 chk_359.2 hA.p), trivial⟩

/-- **The lanes' `free`**: their capacity is not `0`. -/
theorem t354_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S')
    (hA : At2 k x.m0 224 x.Out Hn t354 (P354 x) g st (rtRel x.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 224 x.Out Hn t359 (P359 x) g' st' (rtRel x.own)) st := by
  obtain ⟨⟨⟨hB, h30, hdf⟩, hlt, h33, hal, hpad⟩, h34, h35, hrt⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) v354 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · refine absurd ?_ h34
    have h : (SBool.cmp .eq .W64 (.var 34) (.lit 0)).eval (t354.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq] at h
    exact eq_of_beq h
  have hl := hx.leaf5 hA rfl hB hm (lim := LF) (by decide) chk_354.1
  have hr := rsp_call (.inl rfl) hB hm chk_354.2.1
  have hrdi : reg st1.data .rdi = g 35 := hm.regs .rdi _ chk_354.2.2.1
  obtain ⟨σ, hpre, hmiss, hpost⟩ := hx.freeEff hA rfl hB hm hr (hrt.leaf (hm.kept_ro hA.wf) hl) hrdi h35
  refine (At2.call hA hm hpc (B := t359) (hfs σ _) ⟨hpre, .of_sub hx.align hr (by decide) (hm.df.trans hdf)⟩ rfl (σ := [])
    (res := []) (resM := []) (p := 5) (lim := LF) (clim := []) (cp := [])
    (Rc := Rc x σ (InRange (g 35) (8 * (g 34).toNat)) st1.data) chk_354.2.2.2 fun st2 ⟨hfp, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ ⟨_, h⟩
  obtain ⟨heff, hso, hrt2⟩ := hpost st2 hfp
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (Nat.le_refl _), (fun q hq ↦ by cases hq),
    frameAlign_ok hx (.inl rfl) rfl hB,
    fun a h ↦ (covered_cov (gC_gok [] [] [] (t354.envAt k g st.data) st2.data) rfl
      (H' := Hn (gC [] [] [] (t354.envAt k g st.data) st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h),
    ⟨⟨hB, h30, hdf2⟩, hlt, h33, hal, ((hpad.leaf hrt (by simp) hl).keep hso
      (hmiss (List.mem_singleton_self _)))⟩, hrt2⟩

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail
