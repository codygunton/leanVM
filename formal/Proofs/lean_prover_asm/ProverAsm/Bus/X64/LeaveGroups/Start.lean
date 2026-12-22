module

public import ProverAsm.Bus.X64.LeaveGroups.Inv

/-!
# `leave_groups`: the entry cut

`entry_at`: at the entry, the cut `entry` (the frame, the state, the GOT slots of `malloc`, `free`, `memset` and
`F192::ONE`), its regions data memory, not wrapping, pairwise apart and none outer memory.
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Commit.X64 (Apart.symm)

set_option Elab.async false

@[expose] public section

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 256 labRs

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData} {k : Nat}

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 256 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 256 r

theorem g0_lab (j : Nat) (hj : j < 4) : g0 m0 (18 + j) = (Kraken.label! labRs[j].1).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by simp [labRs, gotLabs, gots]; omega⟩]
  simp only [show 18 + j - 18 = j by omega]
  rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} : (entry.envAt k (g0 m0) d).regions = baseRegs m0 := by
  show [(g0 m0 17, 264), (g0 m0 5, 104), (g0 m0 (18 + 0), 8), (g0 m0 (18 + 1), 8), (g0 m0 (18 + 2), 8),
    (g0 m0 (18 + 3), 24)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, g0_lab 0 (by decide), g0_lab 1 (by decide),
    g0_lab 2 (by decide), g0_lab 3 (by decide)]
  rfl

variable (I : Inp rt S σ0 ly b m0)
include I

/-- The GOT slots of `malloc`, `free` and `memset` are pairwise apart. -/
theorem Inp.gots_apart : gots.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8 :=
  I.rt.2.2.2.2.1.2.2.sublist (by decide)

omit [Host] I in
theorem gots_sub {l : Label} (hl : l ∈ gots) : l ∈ runtimeSyms := by
  simp only [gots, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> decide

/-- The state and `F192::ONE` are apart. -/
theorem Inp.one_state : Apart oneAddr 24 (reg m0 .rdi) 104 := by
  have h := I.pairwise
  simp only [preRegs, ProverAsm.Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.pairwise_cons] at h
  exact h.1 _ List.mem_cons_self

/-- A GOT slot's byte is no byte of a region of the precondition. -/
theorem Inp.got_ne {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b) {l : Label} (hl : l ∈ runtimeSyms) {i j : Nat}
    (hi : i < x.2) (hj : j < 8) : x.1 + BitVec.ofNat 64 i ≠ gotAddr l + BitVec.ofNat 64 j :=
  (I.reg_facts hx hi).2.2 l hl j hj

/-- The stack below the frame is the stack's. -/
theorem Inp.low_stack {a : BitVec 64} (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 256) a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := I.stack
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-- A byte neither the runtime's, the stack's nor a block's is not outer memory. -/
theorem Inp.not_out {a : BitVec 64} (h1 : ¬σ0.own a) (h2 : ¬scratchRet m0 S a) (h3 : ¬InRegions b.blocks a) :
    ¬Out σ0 S m0 b a := fun ho ↦ ho.elim h1 fun ho ↦ ho.elim (fun ho ↦ h2 (I.low_stack ho)) h3

/-- A block of the state's is apart from the state, the `ones` and the constant. -/
theorem Inp.apart_blocks {y : BitVec 64 × Nat} (hy : y ∈ b.blocks) :
    Apart oneAddr 24 y.1 y.2 ∧ Apart (reg m0 .rdi) 104 y.1 y.2 ∧ Apart b.op (16 * ly.ones.length) y.1 y.2 := by
  have h := I.pairwise
  simp only [preRegs, ProverAsm.Statement.tableRegions, leaveGroupsRodata, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.pairwise_cons] at h
  exact ⟨h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)), h.2.1 _ (List.mem_cons_of_mem _ hy),
    h.2.2.1 _ hy⟩

/-- A byte of a range apart from every block, none wrapping, is in no block. -/
theorem Inp.not_in_blocks {x : BitVec 64 × Nat} (hnw : NoWrap x.1 x.2)
    (hap : ∀ y ∈ b.blocks, Apart x.1 x.2 y.1 y.2) {i : Nat} (hi : i < x.2) :
    ¬InRegions b.blocks (x.1 + BitVec.ofNat 64 i) := by
  rintro ⟨y, hy, hyi⟩
  obtain ⟨⟨hnwy, -⟩, -⟩ := I.region (blocks_regs (m0 := m0) (ly := ly) hy)
  have := hap y hy
  unfold NoWrap at hnw hnwy
  unfold Apart at this
  rw [inRange_iff hnwy, toNat_add_ofNat _ _ (by omega)] at hyi
  omega

/-- A frame byte is not outer memory. -/
theorem Inp.frame_not_out (hS : 256 ≤ S) {j : Nat} (hj : j < 264) :
    ¬Out σ0 S m0 b (rspOf m0 - BitVec.ofNat 64 256 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := I.stack
  obtain ⟨-, hn, hb, -⟩ := I.stack_facts (I.frame_scr hS hj)
  have ht := I.frame_toNat hS hj
  rintro (h | h | h)
  · exact hn h
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht] at h
    omega
  · exact hb h

/-- A byte of a region of the precondition's, other than a block, is not outer memory. -/
theorem Inp.reg_not_out {x : BitVec 64 × Nat} (hx : x ∈ preRegs m0 ly b)
    (hap : ∀ y ∈ b.blocks, Apart x.1 x.2 y.1 y.2) {i : Nat} (hi : i < x.2) :
    ¬Out σ0 S m0 b (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hn, hs, -⟩ := I.reg_facts hx hi
  exact I.not_out hn hs (I.not_in_blocks (I.region hx).1.1 hap hi)

/-- A GOT slot's byte is not outer memory. -/
theorem Inp.got_not_out {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬Out σ0 S m0 b (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, hn, hs, hb⟩ := I.got_facts hl hi
  exact I.not_out hn hs hb

/-- **Each region of the entry**: not wrapping, data memory, not outer memory. -/
theorem Inp.entry_region (hS : 256 ≤ S) {x : BitVec 64 × Nat} (hx : x ∈ baseRegs m0) :
    NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ ∀ i < x.2, ¬Out σ0 S m0 b (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := I.stack
  have hgot : ∀ l ∈ gots, NoWrap (gotAddr l) 8 ∧ Mapped m0.dmem (gotAddr l) 8 ∧
      ∀ i < 8, ¬Out σ0 S m0 b (gotAddr l + BitVec.ofNat 64 i) := fun l hl ↦
    ⟨(I.rt.2.2.2.2.1.1 l (gots_sub hl)).2.1, fun i hi ↦ (I.got_facts (gots_sub hl) hi).1,
      fun i hi ↦ I.got_not_out (gots_sub hl) hi⟩
  simp only [baseRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by unfold NoWrap; rw [rsp_sub (by omega)]; omega,
      fun i hi ↦ (I.stack_ok (I.frame_scr hS hi)).1, fun i hi ↦ I.frame_not_out hS hi⟩
  · exact ⟨(I.region (state_mem m0 ly b)).1.1, I.mapped,
      fun i hi ↦ I.reg_not_out (state_mem m0 ly b) (fun y hy ↦ (I.apart_blocks hy).2.1) hi⟩
  · exact hgot _ (by simp [gots])
  · exact hgot _ (by simp [gots])
  · exact hgot _ (by simp [gots])
  · exact ⟨(I.region (one_mem m0 ly b)).1.1, I.one_bytes.2,
      fun i hi ↦ I.reg_not_out (one_mem m0 ly b) (fun y hy ↦ (I.apart_blocks hy).1) hi⟩

/-- The frame is apart from a range none of whose bytes is the stack's. -/
theorem Inp.frame_apart (hS : 256 ≤ S) {x : BitVec 64 × Nat} (hn : 0 < x.2)
    (h : ∀ i < x.2, ¬scratchRet m0 S (x.1 + BitVec.ofNat 64 i)) :
    Apart (rspOf m0 - BitVec.ofNat 64 256) 264 x.1 x.2 :=
  apart_of_pt (by decide) hn fun i hi j hj he ↦ h j hj (he ▸ I.frame_scr hS hi)

/-- **The entry's regions are pairwise apart.** -/
theorem Inp.entry_pairwise (hS : 256 ≤ S) :
    (baseRegs m0).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2 := by
  have hg := I.gots_apart
  simp only [gots, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hg
  have hgs : ∀ l ∈ gots, l ∈ runtimeSyms := fun l hl ↦ gots_sub hl
  have gs : ∀ l ∈ gots, ∀ i < 8, ¬scratchRet m0 S (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi ↦ (I.got_facts (hgs l hl) hi).2.2.1
  have rg : ∀ {x}, x ∈ preRegs m0 ly b → ∀ l ∈ gots, 0 < x.2 → Apart x.1 x.2 (gotAddr l) 8 := fun hx l hl hn ↦
    apart_of_pt hn (by decide) fun i hi j hj ↦ I.got_ne hx (hgs l hl) hi hj
  simp only [baseRegs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true]
  refine ⟨⟨I.frame_apart hS (x := (_, 104)) (by simp) fun i hi ↦ (I.reg_facts (state_mem m0 ly b) hi).2.1,
      I.frame_apart hS (x := (_, 8)) (by simp) (gs _ (by simp [gots])),
      I.frame_apart hS (x := (_, 8)) (by simp) (gs _ (by simp [gots])),
      I.frame_apart hS (x := (_, 8)) (by simp) (gs _ (by simp [gots])),
      I.frame_apart hS (x := (_, 24)) (by simp) fun i hi ↦ (I.reg_facts (one_mem m0 ly b) hi).2.1⟩,
    ⟨rg (state_mem m0 ly b) "malloc" (by simp [gots]) (by simp), rg (state_mem m0 ly b) "free" (by simp [gots]) (by simp),
      rg (state_mem m0 ly b) "memset" (by simp [gots]) (by simp), I.one_state.symm⟩,
    ⟨hg.1.1, hg.1.2, (rg (one_mem m0 ly b) "malloc" (by simp [gots]) (by simp)).symm⟩,
    ⟨hg.2.1, (rg (one_mem m0 ly b) "free" (by simp [gots]) (by simp)).symm⟩,
    ⟨(rg (one_mem m0 ly b) "memset" (by simp [gots]) (by simp)).symm, fun _ h ↦ h.elim⟩⟩

/-- **The entry's words**: the GOT slots hold their functions, `F192::ONE` its limbs. -/
theorem Inp.entry_words : ∀ w ∈ labW, ∀ i < w.n,
    m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hb : ∀ r x, (baseRegs m0)[r]? = some x → (entry.envAt k (g0 m0) m0).base r = x.1 := fun r x h ↦ by
    rw [Env.base_eq (n := x.2) (by show (entry.envAt k (g0 m0) m0).regions[r]? = _; rw [entry_regions, h])]
  have hg : ∀ l ∈ runtimeSyms, ∀ i < 8, m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      some (byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi ↦ GotSlots.byte I.rt.2.2.2.2.1 hl hi
  have ho := I.one_bytes.1
  intro w hw i hi
  simp only [labW, gotWords, oneW, gots, List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hb 2 _ rfl]; simpa [Sym.eval] using hg "malloc" (by decide) i hi
  · rw [hb 3 _ rfl]; simpa [Sym.eval] using hg "free" (by decide) i hi
  · rw [hb 4 _ rfl]; simpa [Sym.eval] using hg "memset" (by decide) i hi
  all_goals
    have hi' : i < 8 := hi
    rw [hb 5 _ rfl, ho _ ?_, ← List.getElem?_eq_getElem]
    · simp only [Sym.eval]
      revert i
      decide
    · show _ < (wordsLE [1, 0, 0]).length
      rw [show (wordsLE [1, 0, 0]).length = 24 by decide]
      simp only at hi' ⊢
      omega

/-- **At the entry.** -/
theorem Inp.entry_at (hS : 256 ≤ S) :
    AtL k S σ0 b m0 entry (fun _ d ↦ d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hwf : (entry.envAt k (g0 m0) m0).WFRo := by
    have h := entry_regions (k := k) (m0 := m0) (d := m0)
    refine wfro_of (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · rw [h] at hx; exact (I.entry_region hS hx).1
    · rw [h] at hx; exact (I.entry_region hS hx).2.1
    · rw [h]; exact I.entry_pairwise hS
  exact At2.entry2 hwf I.entry_words (fun r x n hr i hi ↦ by
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (x, n) := hr
      rw [entry_regions] at hr'
      exact (I.entry_region hS (List.mem_of_getElem? hr')).2.2 i hi) I.df

end

end

end ProverAsm.Bus.X64.LeaveGroups
