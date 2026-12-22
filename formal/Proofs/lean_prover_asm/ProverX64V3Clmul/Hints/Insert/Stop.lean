module

public import ProverX64V3Clmul.Hints.Insert.Exec
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `Index::insert`'s paths to a stop (x86-64)

Each panic of `Index::insert` (`capacity_overflow`, `handle_error`, `panic_bounds_check`) is a call
at a cut (`18`, `170`, `173`, `177`, `181`): from there the call's walk (`s18`, ...) reaches the stop
entry, in the environment of the return slot below RSP alone.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Execute.IndexInsert
open ProverAsm.Runtime

public section

variable [Host] {k : Nat}

/-- **A call to a stop entry**: from directive `i`, whose walk is one call of the stop entry `l`,
the machine reaches the stop, the 8 bytes below RSP data memory. -/
theorem to_stop (hp : Placed code k) {i j : Nat} {l : Label} {cs : List (SBool × Bool)}
    {S' : SState} (hw : run code (jumpTable code) [] i stopS = some [⟨cs, S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hnw : NoWrap (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.WF.toWFRo (Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (.cons (fun _ h ↦ by cases h) .nil))
  have hm : Match env stopS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = rspOf st.data - 8#64 + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 by decide, BitVec.sub_add_cancel]
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st' ⟨_, _, hok⟩ ↦ .done _ ⟨l, hl, hok.1⟩, trivial⟩

omit [Host] in
/-- The walk at each stop. -/
theorem stop_walks :
    (∀ (i : Nat), i ∈ [18, 170, 173, 177, 181] → ∃ cs S' l j,
      run code (jumpTable code) [] i stopS = some [⟨cs, S', .call l j⟩] ∧ l ∈ stopEntries) := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, s18, by simp [stopEntries]⟩
  · exact ⟨_, _, _, _, s170, by simp [stopEntries]⟩
  · exact ⟨_, _, _, _, s173, by simp [stopEntries]⟩
  · exact ⟨_, _, _, _, s177, by simp [stopEntries]⟩
  · exact ⟨_, _, _, _, s181, by simp [stopEntries]⟩

/-- **The stops**: at a stop cut, the 8 bytes below RSP data memory, the machine reaches a stop. -/
theorem at_stop (hp : Placed code k) {i : Nat} (hi : i ∈ [18, 170, 173, 177, 181])
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) (hnw : NoWrap (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  obtain ⟨cs, S', l, j, hw, hl⟩ := stop_walks i hi
  exact to_stop hp hw hl hpc hmap hnw

/-- **A leaf at a stop cut**: from a cut whose region 0 is the frame (ghost 17, 88 bytes), a leaf
with RSP at the frame's `8` reaches a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 80 Out H c P g st)
    (h0 : c.rs[0]? = some (17, 88)) {S : SState} (hm : Match (c.envAt k g st.data) S st'.data)
    (hsp : S.reg .rsp = some (.ptr 0 8)) {i : Nat} (hi : i ∈ [18, 170, 173, 177, 181])
    (hpc : st'.pc = Host.addrOf (k + i)) : Eventually (step1 Host.exe) AtStop st' := by
  have hb : (c.envAt k g st.data).regions[0]? = some (g 17, 88) := by
    show (c.regions g)[0]? = _
    rw [Cut.regions_get, h0]; rfl
  have hr : rspOf st'.data = g 17 + 8#64 := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]; exact eval_ptr hb 8
  have hr8 : rspOf st'.data - 8#64 = g 17 := by rw [hr, BitVec.add_sub_cancel]
  have hnw := hA.wf.noWrap 0 _ _ hb
  refine at_stop hp hi hpc (fun j hj ↦ ?_) ?_
  · rw [hr8]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hb j (by omega))
  · rw [hr8]; unfold NoWrap; omega

end

end ProverX64V3Clmul.Hints.Insert
