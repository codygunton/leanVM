module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Ks
public import ProverAsm.Heavy

/-!
# `drop_glue::<Form>`: the entry

The entry cut from the precondition (`entry_at`); its walk builds the iterator in the frame: a taken
front for an empty form (to `top`), else the form's root word (to `nz`), whose walk writes the lazy
root, its height and the length (to `top`) (`entry_step`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt Hn count restBlocks
  nodeBlocks inRange_off inRange_nat usize_wrote load_usize frontAt_zero frontAt_congr restBlocks_zero)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

/-- The form's root word: `0` for an empty form. -/
def rootOf : Option Node → Nat
  | none => 0
  | some n => n.addr.toNat

/-- A tree's root is one of its blocks. -/
theorem addr_mem (n : Node) : ∃ sz, (n.addr, sz) ∈ formBlocks (some n) := by
  obtain ⟨a, keys, edges⟩ := n
  exact ⟨Node.size edges, by simp [formBlocks, Clone.blocks_mk, Node.addr]⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {t : Option Node} {h : Nat}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 128 (gotLabs ["free"])

omit [Host] in
theorem g0_17 : g0 m0 17 = base m0 := by rw [g0, entryG_low (by decide)]; rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(base m0, 136), (reg m0 .rdi, 8), (gotAddr "free", 8)] := by
  show [(g0 m0 17, 136), (g0 m0 5, 8), (g0 m0 18, 8)] = _
  have h5 : g0 m0 5 = reg m0 .rdi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rdi
  have h18 : g0 m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [g0_17, h5, h18]

variable (C : Ctx rt S σ0 (formBlocks t) m0)
include C

/-- The frame is data memory. -/
theorem frame_mapped : Mapped m0.dmem (base m0) 136 := fun i hi => by
  have := C.T; have := C.top; have := C.S128
  have hx : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 128 + i := by
    rw [toNat_add_ofNat _ _ (by rw [C.base_toNat]; omega), C.base_toNat]
  exact (frame_facts C (by omega) (by omega)).1

/-- **The entry's environment is well formed**, the form's root word data memory. -/
theorem entry_wf (hF8 : Mapped m0.dmem (reg m0 .rdi) 8) : (entry.envAt k (g0 m0) m0).WFRo := by
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hbase := C.base_toNat
  obtain ⟨hnwF, hapF, -, -⟩ := C.form
  have hgs := C.pre.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
  have hGS : Apart (gotAddr "free") 8 (base m0) 136 :=
    got_apart_stack C (by decide) (by rw [hbase]; omega) (by rw [hbase]; omega)
  unfold NoWrap at hnwF
  unfold Apart at hapF hGS
  rw [C.stk] at hapF
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; rw [hbase]; omega
    | 1, hb => cases hb; omega
    | 2, hb => cases hb; exact hgs.2.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact frame_mapped C
    | 1, hb => cases hb; exact hF8
    | 2, hb => cases hb; exact hgs.1.1
  · rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hbase]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hbase]; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => exact absurd List.mem_cons_self hro
    | 2, _, _, _ => exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hro

/-- The memory at the entry: nothing freed. -/
theorem mem_entry : Mem rt σ0 m0 (formBlocks t) [] m0 :=
  ⟨C.df, ⟨σ0, ⟨C.pre.2.1, C.pre.2.2.1, C.pre.2.2.2.2.1⟩, fun _ h => .inl h, rfl⟩, fun _ _ _ _ _ => rfl⟩

/-- A byte of the form: none of the runtime's, off the stack, in no tree block. -/
theorem form_byte {i : Nat} (hi : i < 24) :
    ¬Out σ0 S m0 (formBlocks t) (reg m0 .rdi + BitVec.ofNat 64 i) ∧
      (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i := by
  have hT := C.T; have htop := C.top
  obtain ⟨hnwF, hapF, hbF, hoF⟩ := C.form
  unfold NoWrap at hnwF
  have hx : (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun ho => ?_, hx⟩
  rcases ho with ho | ho | ⟨b, hb, hin⟩
  · exact hoF i hi ho
  · unfold Apart at hapF
    rw [C.stk] at hapF
    rw [inRange_iff (by rw [C.stk]; omega), C.stk, hx] at ho
    omega
  · have hap := hbF b hb
    obtain ⟨-, -, hnw, -⟩ := C.blk b hb
    have := inRange_nat hnw hin
    unfold Apart at hap
    omega

/-- **At the entry.** -/
theorem entry_at (hF8 : Mapped m0.dmem (reg m0 .rdi) 8) :
    At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn entry (fun _ d => Mem rt σ0 m0 (formBlocks t) [] d)
      (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hgs := C.pre.2.2.2.2.1
  refine At2.entry2 (entry_wf C hF8) (fun w hw i hi => ?_) (fun r b n hr i hi => ?_) (mem_entry C)
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hw
    subst hw
    have hb : (entry.envAt k (g0 m0) m0).base 2 = gotAddr "free" :=
      Env.base_eq (n := 8) (by rw [entry_regions]; rfl)
    show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
    rw [hb, Nat.zero_add]
    exact LayoutTables.GotSlots.byte hgs (by simp [runtimeSyms]) hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr =>
      cases hr
      have hx : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 128 + i := by
        rw [toNat_add_ofNat _ _ (by rw [C.base_toNat]; omega), C.base_toNat]
      exact (frame_facts C (by omega) (by omega)).2.2.2.2
    | 1, hr =>
      cases hr
      exact (form_byte C (by omega)).1
    | 2, hr =>
      cases hr
      have hgf := hgs.1 "free" (by simp [runtimeSyms])
      have hnwg := hgf.2.1
      unfold NoWrap at hnwg
      rintro (ho | ho | ⟨b, hb, hin⟩)
      · exact hgf.2.2 i hi ho
      · refine C.pre.2.2.2.2.2 "free" (by simp [runtimeSyms]) i hi ?_
        unfold scratchRet
        rw [inRange_iff (by rw [C.stk]; omega)] at ho ⊢
        omega
      · exact (C.blk b hb).2.2.2.2.2.2.1 "free" (by simp [runtimeSyms]) i hi hin

end

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
