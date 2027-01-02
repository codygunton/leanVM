module

public import ProverAsm.Whir.Rec.Commit.Copy

/-!
# A walk whose template reads only the frame

`walk0`: from a cut's memory facts. `leaf0`: what a leaf of it keeps, its words and its registers.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k : Nat} {st s0 st' : MachineState} {A : Cut2} {g : Nat → BitVec 64}

theorem walk0 (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    (hrs : A.rs = [(17, recFrame + 16 + 8)]) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (hal : A.aliases = []) (hla : A.labels = []) (hvr : A.vregs = []) (hbd : A.bounds = [])
    (hpc : st.pc = Host.addrOf (k + A.i)) (hregs : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ (∃ o : Nat, p.2 = .ptr 0 ((o + 8 : Nat) : Int) ∧ reg st.data p.1 = fr m0 o) ∨ reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.r = 0 ∧ w.n = 8 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k g st.data)).toNat st.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hA : Reads A recFrame 8 S m0 st.data.dmem g [] := reads0 hrs h17
  refine ro_walk H hAr hA hk hS hp hw hpc (fun p hp' ↦ ?_) (fun w hw _ ↦ ?_) (fun w hw h0 ↦ absurd (hwords w hw).1 h0) (fun p hp ↦ ?_) (fun p hp ↦ ?_) hvr hbd hret hr cont
  · rcases hregs p hp' with rfl | ⟨o, h1, h2⟩ | h
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
      exact hk.rsp.trans (by unfold slot; simp)
    · rw [h1, hA.eval_ptr (k := k) o]
      exact h2
    · exact h
  · exact (hwords w hw).2
  · rw [hla] at hp
    exact absurd hp List.not_mem_nil
  · rw [hal] at hp
    exact absurd hp List.not_mem_nil

/-- **A leaf of such a walk.** -/
theorem leaf0 (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hrs : A.rs = [(17, recFrame + 16 + 8)]) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) {lf : Leaf}
    (hl : lf.Holds (A.envAt k g st.data) k st') {f' o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : frameLim recFrame lim = true) :
    Mid rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own f' σ' lines' own (frOf lim) st'.data ∧
      (∀ {o : Nat} {v : Sym}, hasWord A lf.S 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k g st.data)).toNat st'.data) ∧
      (∀ r {v : Sym}, lf.S.reg r = some v → reg st'.data r = v.eval (A.envAt k g st.data)) ∧ ∀ r {o : Nat}, lf.S.reg r = some (.ptr 0 ((o + 8 : Nat) : Int)) → reg st'.data r = fr m0 o := by
  have hA : Reads A recFrame 8 S m0 st.data.dmem g [] := reads0 hrs h17
  exact ⟨(Mid.start hk).leaf H hAr hS hA hl hsp ho hw hlim, fun h ↦ ro_fr hA hl h, fun r v h ↦ hl.1.regs r v h, fun r o h ↦ (hl.1.regs r _ h).trans (hA.eval_ptr (k := k) o)⟩

end

end

end ProverAsm.Whir.Rec.Commit
