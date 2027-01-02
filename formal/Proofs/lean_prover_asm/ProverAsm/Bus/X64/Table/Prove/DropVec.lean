module

public import ProverAsm.Bus.X64.Table.Prove.Step
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The frees of the end

- `TableVecDropSpec`: the contract of the drop of the `Vec<Table>` (`Code/Bus/TableSumcheckTableVec`): it gives the runtime the blocks of the tables and the tables' buffer (`Ptrs.tabs`), and nothing else.
- `free_rest`, `drop_rest`: a call of `free` and of this drop from the body, for held blocks in any order. The rest is held as before.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table

@[expose] public section

/-- `drop_glue::<Vec<table_sumcheck::Table>>`. -/
def dropTablesSym : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck5TableEEB1c_"

/-- **What the drop of the tables asks**: the `Vec` of the six tables at RDI, off the stack and the GOT slots and in none of the blocks; the tables in their blocks, which are live, each once, and off the stack. -/
def TableVecDropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : TableArgs) (P : Ptrs) (rows : Nat → Nat) (ts : List Table) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ (WordAt m.dmem (reg m .rdi) 8 6 ∧ WordAt m.dmem (reg m .rdi + 8#64) 8 P.tables.toNat ∧ WordAt m.dmem (reg m .rdi + 16#64) 8 6) ∧ NoWrap (reg m .rdi) 24 ∧ GotApart (reg m .rdi) 24 ∧
    (∀ q, InRange (reg m .rdi) 24 q → ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ InRegions P.tabs q) ∧ TablesAt m.dmem P.tables a P.bufs rows ts ∧ P.tabs.Nodup ∧ (∀ b ∈ P.tabs, b ∈ σ.live) ∧
    ∀ q, InRegions P.tabs q → ¬ scratchRet m S q

/-- **What it gives**: the runtime took the blocks back. -/
def TableVecDropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (P : Ptrs) (m m' : MachineData) : Prop :=
  (∃ σ', RtPostRel rt S σ σ' (InRegions P.tabs) (InRegions P.tabs) m m' ∧ (∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∧ b ∉ P.tabs) ∧ HoleKept m m') ∧ m'.df = false

/-- **The contract of the drop of the `Vec` of six tables.** -/
def TableVecDropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a P rows ts, ts.length = 6 → Spec (Kraken.label! dropTablesSym) (TableVecDropPre rt S σ a P rows ts) (TableVecDropPost rt S σ P)

end

public section

variable [Host] {c : TCall} {Sr : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own rest : List (BitVec 64 × Nat)} {s0 st : MachineState} {R : MachineState → Prop}

/-- **`free`** of a held block, the others in any order. -/
theorem free_rest (H : HomeC c) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (h : KeptC c (depth c.m0 + 8) σ' lines own st.data) {b : BitVec 64 × Nat} (hperm : own.Perm (b :: rest))
    (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', KeptC c (depth c.m0) σ'' lines rest st'.data → Stay c [] rest st.data st'.data → st'.pc = retOf st.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hn := List.nodup_cons.mp (hperm.nodup_iff.mp (own_nodup h))
  have hs : ∀ x ∈ rest, x ∈ own.filter (· ∉ [b]) := fun x hx ↦ List.mem_filter.mpr ⟨hperm.mem_iff.mpr (.tail _ hx), by simpa using fun e : x = b ↦ hn.1 (e ▸ hx)⟩
  exact free_step H hfree hSr h (hperm.mem_iff.mpr (.head _)) hpc hdi hr fun st' σ'' hk ha ↦ cont st' σ'' (hk.sub hs hn.2) ((Stay.after ha).sub hs) ha.pc ha.reach

/-- **The drop of the tables**, their `Vec` at the word `1344` of the frame. -/
theorem drop_rest (H : HomeC c) (hdrop : TableVecDropSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (h : KeptC c (depth c.m0 + 8) σ' lines own st.data) {P : Ptrs} {rows : Nat → Nat} {ts : List Table}
    (h6 : ts.length = 6) (hT : TablesAt st.data.dmem P.tables c.a P.bufs rows ts) (hw : FW c st.data 1344 6 ∧ FW c st.data 1352 P.tables.toNat ∧ FW c st.data 1360 6) (hperm : own.Perm (P.tabs ++ rest))
    (hpc : st.pc = Kraken.label! dropTablesSym) (hdi : reg st.data .rdi = tf c.m0 1344) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', KeptC c (depth c.m0) σ'' lines rest st'.data → Stay c [] rest st.data st'.data → st'.pc = retOf st.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hn := List.nodup_append.mp (hperm.nodup_iff.mp (own_nodup h))
  have mt : ∀ b ∈ P.tabs, b ∈ own := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_left _ hb)
  have mr : ∀ b ∈ rest, b ∈ own ∧ b ∉ P.tabs := fun b hb ↦ ⟨hperm.mem_iff.mpr (List.mem_append_right _ hb), fun hx ↦ hn.2.2 b hx b hb rfl⟩
  have hd := H.depth
  refine rt_step H (hdrop σ' c.a P rows ts h6) hSr h hpc (fun h1 h2 ↦ ⟨h1, h2, ?_, ?_, ?_, fun q hq ↦ ?_, hT, hn.1, fun b hb ↦ h.own.live b (mt b hb), fun q ⟨b, hb, hq⟩ hx ↦ ?_⟩) hr fun m' ⟨⟨σ'', hp, hlv, hh⟩, hdf⟩ ↦ ?_
  · rw [hdi]
    refine ⟨hw.1, ?_, ?_⟩
    · rw [show tf c.m0 1344 + 8#64 = tf c.m0 1352 from (gf_add c.m0 1344 8).symm]; exact hw.2.1
    · rw [show tf c.m0 1344 + 16#64 = tf c.m0 1360 from (gf_add c.m0 1344 16).symm]; exact hw.2.2
  · rw [hdi]
    exact gf_wrap (m0 := c.m0) (o := 1344) (n := 24) H (by decide)
  · rw [hdi]
    intro l hl i hi hin
    obtain ⟨j, hj, e, -⟩ := gf_in (m0 := c.m0) (o := 1344) (n := 24) hin (by decide)
    exact H.rt.2.2.2.2.2 l hl i hi (e ▸ gf_slot H hj)
  · rw [hdi] at hq
    obtain ⟨i, hi, rfl, -⟩ := gf_in (m0 := c.m0) (o := 1344) (n := 24) hq (by decide)
    have hs : scratchRet c.m0 c.S (gf c.m0 i) := gf_slot H hi
    exact ⟨fun hx ↦ h.still_rt (H.still hs) (.inl hx), gf_ret H h.rsp hSr hi, fun ⟨b, hb, hq⟩ ↦ h.own_stk H (mt b hb) hq hs⟩
  · exact h.own_stk H (mt b hb) hq (callee_off H h hSr hx)
  · refine ⟨σ'', InRegions P.tabs, InRegions P.tabs, P.tabs, [], rest, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, mt, fun _ hq ↦ .inl hq, fun _ hq _ ↦ hq, fun _ hq ↦ hq, fun _ hb ↦ absurd hb List.not_mem_nil,
      fun b hb ↦ .inl (mr b hb), hn.2.1, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' hk ((Stay.after ha).sub fun b hb ↦ List.mem_filter.mpr ⟨(mr b hb).1, by simpa using (mr b hb).2⟩) ha.pc ha.reach

end

#guard_axioms free_rest
#guard_axioms drop_rest

end ProverAsm.Bus.X64.Table.Prove
