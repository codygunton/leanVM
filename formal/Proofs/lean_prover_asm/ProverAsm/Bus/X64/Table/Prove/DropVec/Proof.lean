module

public import ProverAsm.Bus.X64.Table.Prove.DropVec
import ProverAsm.Bus.X64.Table.Prove.DropVec.Steps
import all ProverAsm.Bus.X64.Table.Prove.DropVec.Steps
import ProverAsm.Bus.X64.Table.Prove.DropVec.Walks
import all ProverAsm.Bus.X64.Table.Prove.DropVec.Walks
import ProverX64V3Clmul.DropGlue.RowSet.Exec
import ProverX64V3Clmul.Shim.Drop.Compiled.Spec
import ProverX64V3Clmul.Runtime.Ghost.Rt
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The drop of the `Vec` of tables meets its contract

- `last_step`: the free of the tables' buffer, a jump. `head_step`: the prologue.
- `tableVecDrop_spec`: the contract, from that of `free`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.DropVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Model.Table ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Bus.TableSumcheckTableVec (code jumpTargets)

set_option Elab.async false

/-- The state at the jump to `free`. Region 1 is the GOT slot. -/
abbrev jumpS : SState := (init [88, 8] [(.rsp, .ptr 0 8)] [] [] [(.label (gotLabel "free"), 1, 0)]).withKnownBytes 1 0 8 (.label "free")

/-- The epilogue and the jump. -/
def JumpOk : Bool := match exec ((code.drop 70).take 9) jumpS with
  | some (S', .jump l) => decide (l = "free") && decide (S'.mem = []) && decide (S'.reg .rsp = some (.ptr 0 80)) && dF.saved.all (fun x ↦ decide (S'.reg x.1 = some (.load 0 x.2 8))) && decide (S'.reg .rdi = some (.load 0 8 8))
  | _ => false

theorem jumpOk : JumpOk = true := by decide +kernel

theorem label0 : ProverX64V3Clmul.Bus.TableSumcheckTableVec.code[0]? = some (.label dropTablesSym) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sf k i : Nat} {σ : RtState} {m0 mp : MachineData} {d r : List Blk} {st : MachineState} {a : TableArgs} {Pt : Ptrs} {rows : Nat → Nat} {ts : List Table}

/-- The `Vec`. -/
abbrev vecO (m0 : MachineData) : List Blk := [(reg m0 .rdi, 24)]

omit [Host] in
theorem within_self (x : BitVec 64) (n : Nat) : Within x n x n := ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **The tables' buffer** (66 to the end). -/
theorem last_step (Q : TabIn k Sf rt S σ (vecO m0) a Pt rows ts m0 mp) (h6 : ByteWord m0.dmem (reg m0 .rdi) 8 6#64) (I : Inv rt S σ (allB Pt) m0 mp Pt.tables 6 (Pt.bufs.flatMap TableBufs.blocks) st)
    (hpc : st.pc = Host.addrOf (k + 66)) : Eventually (step1 Host.exe) (Done dF rt S σ (allB Pt) m0) st := by
  have hv : ByteWord st.data.dmem (stackBelow m0 80 + BitVec.ofNat 64 16) 8 (reg m0 .rdi + BitVec.ofInt 64 0) := by
    rw [add_ofInt_zero]
    exact I.loc.vec
  have h6' : ByteWord st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 8 6#64 := fun j hj ↦ by
    have e : reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi := BitVec.add_zero _
    rw [e]
    exact (I.tail.get_obj Q.V Q.P (List.mem_singleton_self _) (inRange_lt' (show j < 24 by omega))).trans (h6 j hj)
  refine walk_tail (A := lastT) (vs := [reg m0 .rdi]) (x := [(reg m0 .rdi, 24)]) I.tail Q.hp wLast rfl Q.V Q.P (fun y hy ↦ by
      rw [List.mem_singleton.mp hy]
      exact Q.V.area_obj (I.tail.kept Q.P) (List.mem_singleton_self _) (within_self _ _) (Nat.succ_pos _))
    (List.pairwise_singleton _ _) hpc rfl trivial ⟨hv, h6', trivial⟩ trivial rfl rfl rfl ⟨trivial, trivial⟩ (by decide +kernel) ⟨fun st1 hl1 B1 hd1 ↦ ?_, trivial⟩
  have h := jumpOk
  unfold JumpOk at h
  split at h
  swap
  · cases h
  rename_i SC l hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨rfl, hm⟩, hsp⟩, hsv⟩, hdi⟩ := h
  have hg := Q.V.area_got (B1.kept Q.P)
  have hwf : (frameEnv m0 st1.data (dF.P + 8) [(gotAddr "free", 8)]).WF := by
    refine wf_of_list (fun y hy ↦ ?_) (.cons (fun y hy ↦ ?_) (List.pairwise_singleton _ _))
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨Q.V.frm_mapped (B1.kept Q.P), Q.V.frm_noWrap⟩
      · rw [List.mem_singleton.mp hy]
        exact hg.1
    · rw [List.mem_singleton.mp hy]
      exact hg.2
  have hM : Match (frameEnv m0 st1.data (dF.P + 8) [(gotAddr "free", 8)]) jumpS st1.data := by
    have hm0 := match_ofMachine (m := st1.data) (regions := [frm dF m0, (gotAddr "free", 8)]) (vars := fun _ ↦ 0) (ret := 0) (sregions := [88, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := [])
      (aliases := [(.label (gotLabel "free"), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨B1.rsp.trans frm8.symm, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hm0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    rw [Nat.zero_add]
    exact (B1.get_got Q.V Q.P hi).trans (ByteWord.of (v := freeA) (Q.V.pre.2.2.2.2.1.1 "free" (by decide)).1 rfl i hi)
  have ht : ByteWord st1.data.dmem (stackBelow m0 80 + BitVec.ofNat 64 8) 8 Pt.tables := hd1 ▸ I.loc.tables
  refine free_done Q.V Q.P Q.hSf Q.hfree (b := (Pt.tables, 6 * tableBytes)) rfl B1 (rest := [(gotAddr "free", 8)]) ((show ((code.drop 70).take 9).IsInfixAt code 70 from List.take_prefix _ _).trans Q.hp.1 (by decide +kernel)) hx hwf hM hm hsp hsv
    (Cover.of fun r hr ↦ ?_) hdi ?_ hl1.2.2
  · left
    revert hr
    cases r <;> first
      | exact fun hr ↦ absurd hr (by decide)
      | exact fun _ ↦ ⟨32, .head _⟩
      | exact fun _ ↦ ⟨40, .tail _ (.head _)⟩
      | exact fun _ ↦ ⟨48, .tail _ (.tail _ (.head _))⟩
      | exact fun _ ↦ ⟨56, .tail _ (.tail _ (.tail _ (.head _)))⟩
      | exact fun _ ↦ ⟨64, .tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩
      | exact fun _ ↦ ⟨72, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  · exact (LibcWitness.load_of_wordAt (env := frameEnv m0 st1.data (dF.P + 8) [(gotAddr "free", 8)]) (r := 0) (off := 8) ht.word).trans (ofNat_self _)

/-- **What the precondition gives the run.** -/
theorem pre_of (hS : 80 ≤ S) (h : TableVecDropPre rt S σ a Pt rows ts m0) : Pre dF rt (S - 80) σ (vecO m0) (allB Pt) m0 := by
  obtain ⟨h1, h2, ⟨w0, w1, w2⟩, hnw, hgot, hoff, -, hnd, hlive, hstk⟩ := h
  have eS : S - 80 + dF.P + 8 = S := by show S - 80 + 72 + 8 = S; omega
  have hmem : ∀ {b}, b ∈ allB Pt ↔ b ∈ Pt.tabs := (allB_perm Pt).mem_iff
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact h1
      df := h2
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ hlive b (hmem.mp hb)
      nodup := (allB_perm Pt).nodup_iff.mpr hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact hstk _ ⟨b, hmem.mp hb, inRange_lt' hi⟩, fun o ho hin ↦ ?_⟩ }
  · rw [List.mem_singleton.mp ho]
    refine ⟨fun i hi ↦ ?_, hnw, fun i hi ↦ ?_, hgot⟩
    · simp only at hi
      rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h | h | h
      · exact w0.1 i h
      · have := w1.1 (i - 8) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      · have := w2.1 (i - 16) (by omega)
        rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this
    · have := hoff _ (inRange_lt' (a := reg m0 .rdi) hi)
      rw [eS]
      exact ⟨this.1, this.2.1⟩
  · rw [List.mem_singleton.mp ho] at hin
    exact (hoff _ hin).2.2 ⟨b, hmem.mp hb, inRange_lt' hi⟩

/-- **The prologue** (0 to 23). -/
theorem head_step (V : Pre dF rt S σ (vecO m0) (allB Pt) m0) (hp : Placed code k) (w1 : ByteWord m0.dmem (reg m0 .rdi + BitVec.ofNat 64 8) 8 Pt.tables) (w2 : ByteWord m0.dmem (reg m0 .rdi + BitVec.ofNat 64 16) 8 6#64) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 23) ∧ Pushed dF rt S σ m0 st.data ∧ Inv rt S σ (allB Pt) m0 st.data Pt.tables 0 [] st) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hk : Left σ (allB Pt) [] m0 m0.dmem := Left.of_kept fun _ h ↦ h
  have ho := V.area_obj (st := ⟨m0, 0⟩) hk (List.mem_singleton_self _) (within_self (reg m0 .rdi) 24) (Nat.succ_pos _)
  have hg := V.area_got (st := ⟨m0, 0⟩) hk
  let g := gd m0 [reg m0 .rdi, gotAddr "free", Pt.tables]
  have hwf : (entryT.envAt k g m0).WF := by
    refine wf_ro (wf_of_list (fun y hy ↦ ?_) (.cons (fun y hy ↦ ?_) (.cons (fun y hy ↦ ?_) (List.pairwise_singleton _ _))))
    · change y ∈ [frm dF m0, (reg m0 .rdi, 24), (gotAddr "free", 8)] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) hk, V.frm_noWrap⟩
      · exact ho.1
      · exact hg.1
    · change y ∈ [(reg m0 .rdi, 24), (gotAddr "free", 8)] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ho.2
      · exact hg.2
    · change y ∈ [(gotAddr "free", 8)] at hy
      rw [List.mem_singleton.mp hy]
      exact V.apart_og (List.mem_singleton_self _) (within_self _ _) (Nat.succ_pos _)
  have hm : Match (entryT.envAt k g m0) entryT.S m0 := by
    refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) fun p hp ↦ by cases hp
    · refine mem_of_allOf (l := entryT.regs) (P := fun p : Reg64 × Sym ↦ m0.regs.get64 p.1 = p.2.eval (entryT.envAt k g m0)) ⟨?_, (add_ofInt_zero _).symm, trivial⟩ hp
      exact ((frame_rsp (m := m0) (rest := []) 80 0).trans (BitVec.add_zero _)).symm
    · have hg0 : ByteWord m0.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 freeA := by
        rw [show gotAddr "free" + BitVec.ofNat 64 0 = gotAddr "free" from BitVec.add_zero _]
        exact .of (V.pre.2.2.2.2.1.1 "free" (by decide)).1 rfl
      have := mem_of_allOf (l := entryT.words) (P := fun w : Write ↦ ByteWord m0.dmem ((entryT.envAt k g m0).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (entryT.envAt k g m0))) ⟨w1, w2, hg0, trivial⟩ hw j hj
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    · rw [List.mem_singleton.mp hp]
      rfl
  refine walk_step hp wEntry (st := ⟨m0, Host.addrOf (k + 0)⟩) rfl hwf.toWFRo hm ⟨trivial, trivial⟩ (Reaches.refl _) ⟨fun st1 hl1 _ ↦ ?_, trivial⟩
  have hM := hl1.1
  have P : Pushed dF rt S σ m0 st1.data := V.pushed (rest := [(reg m0 .rdi, 24), (gotAddr "free", 8)]) (v := g) hwf hM (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have lw : ∀ {o : Nat} {v : Sym}, hasWord entryT wEntry.S0 0 o v = true → ByteWord st1.data.dmem (stackBelow m0 80 + BitVec.ofNat 64 o) 8 (v.eval (entryT.envAt k g m0)) := fun h ↦ .of (leaf_word hM h (b := stackBelow m0 80) (n := 88) rfl) rfl
  refine .done _ ⟨hl1.2.2, P, ⟨P.rsp, hM.df.trans V.df.2, ⟨σ, Frame.refl P.pre, rfl⟩, List.nil_prefix, ProverAsm.Runtime.HoleKept.refl _⟩, hM.regs _ _ (show wEntry.S0.reg .rbp = some (.label "free") by decide +kernel),
    hM.regs _ _ (show wEntry.S0.reg .r13 = some (.lit 0) by decide +kernel), ⟨lw (v := .var 21) (by decide +kernel), ?_, lw (v := .lit 6) (by decide +kernel)⟩⟩
  have := lw (o := 16) (v := .ptr 1 0) (by decide +kernel)
  rwa [show (Sym.ptr 1 0).eval (entryT.envAt k g m0) = reg m0 .rdi from add_ofInt_zero _] at this

/-- The blocks go to the runtime in any order. -/
theorem post_of {m : MachineData} (V : Pre dF rt (S - 80) σ (vecO m) (allB Pt) m) (hS : 80 ≤ S) (h : Done dF rt (S - 80) σ (allB Pt) m st) : TableVecDropPost rt S σ Pt m st.data := by
  obtain ⟨-, -, σ', hp, hlv, hdf⟩ := h.spec
  have eS : S - 80 + dF.P + 8 = S := by show S - 80 + 72 + 8 = S; omega
  have hmem : ∀ {b}, b ∈ allB Pt ↔ b ∈ Pt.tabs := (allB_perm Pt).mem_iff
  have hfun : InBlocks (allB Pt) = InRegions Pt.tabs := funext fun p ↦ propext ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hmem.mp hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hmem.mpr hb, h⟩⟩
  rw [eS, hfun] at hp
  have hnd : σ.live.Nodup := ProverAsm.Runtime.live_nodup V.pre.2.2.1
  refine ⟨⟨σ', hp, fun b ↦ ?_, h.hole⟩, hdf⟩
  rw [hlv, ← hmem]
  exact ⟨fun h ↦ ProverX64V3Clmul.Shim.Drop.Compiled.mem_eraseAll_nodup hnd h, fun h ↦ ProverX64V3Clmul.KeccakGkr.mem_eraseAll h.1 h.2⟩

end

public section

/-- **The drop of the `Vec` of six tables meets its contract**: 80 bytes of stack above `free`'s. -/
theorem tableVecDrop_spec [Host] {rt : Runtime} {S Sf k : Nat} (hp : Placed code k) (hfree : FreeSpec rt Sf) (hS : Sf + 80 ≤ S) : TableVecDropSpec rt S := by
  intro σ a Pt rows ts hlen m0 hpre
  have V := pre_of (by omega) hpre
  obtain ⟨-, -, ⟨w0, w1, w2⟩, -, -, -, hT, -⟩ := hpre
  rw [hp.label label0]
  refine Eventually.bind (head_step V hp (.of w1 rfl) (.ofNat w2)) fun st1 ⟨hpc1, P, I⟩ ↦ ?_
  have Q : TabIn k Sf rt (S - 80) σ (vecO m0) a Pt rows ts m0 st1.data := ⟨V, P, hp, hfree, by omega, hlen, hT⟩
  exact Eventually.bind (tables_loop Q 6 0 st1 rfl (by decide) I hpc1) fun st2 ⟨hpc2, I2⟩ ↦ Eventually.bind (last_step Q (.ofNat w0) I2 hpc2) fun st3 h3 ↦ .done _ ⟨h3.spec.1, h3.spec.2.1, post_of V (by omega) h3⟩

end

#guard_axioms tableVecDrop_spec

end ProverAsm.Bus.X64.Table.Prove.DropVec
