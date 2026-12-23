module

public import ProverX64V3Clmul.Shim.ProgramNew.Entry.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Call
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# `Program::new`'s entry (P0): at the entry cut

`entry_at`: the caller's state at `Program::new`'s address is at `entry` (`At2.entry2`). Its
regions (`entry_regions`): the frame, the slot, the compiled program, the five GOT slots, `TABLES`
and the two jump tables, at their labels. Each is data memory, does not wrap and misses the outer
memory: the frame's bytes are on the call's stack (`frame_ok`), every other byte is the function's to
read (`entry_mine`). The writable ones (the frame, the slot, `TABLES`) are apart from every other
(`entry_apart`), from `ProgramNewPre`'s `CallerObjs`, `GotApart`, `TablesOk` and `JumpTablesOk`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz labs

/-- The entry's regions, as `ProgramNewPre` names them. -/
def entryRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 216), (reg m0 .rsi, 128),
    (gotAddr "calloc", 8), (gotAddr "malloc", 8), (gotAddr "free", 8), (gotAddr "memcpy", 8),
    (gotAddr "memmove", 8), (addrOf gPowTablesLabel, 56), (addrOf ".LJTI188_0", 24),
    (addrOf ".LJTI188_1", 24)]

theorem entry_regions [Kraken.Labels] {m0 : MachineData} : entry.regions (g0 m0) = entryRs m0 := rfl

/-- Two ranges apart, when no byte of the first is in the second. -/
theorem apart_of_notIn {x y : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m) (hy : NoWrap y m)
    (h : ∀ i < n, ¬InRange y m (x + BitVec.ofNat 64 i)) : Apart x n y m :=
  Iv.apart_of_bytes hn hm fun i hi _j hj he => h i hi (he ▸ Iv.inRange_self hy hj)

/-- Two ranges apart, when the first's bytes miss regions holding the second. -/
theorem apart_of_regions {x y : BitVec 64} {n m : Nat} {rs : List (BitVec 64 × Nat)} (hn : 0 < n)
    (hm : 0 < m) (hx : NoWrap x n) (hy : NoWrap y m) (h : RegionsApart [(x, n)] rs)
    (hmem : (y, m) ∈ rs) : Apart x n y m :=
  apart_of_notIn hn hm hy fun _i hi hin =>
    h _ ⟨_, List.mem_singleton_self _, Iv.inRange_self hx hi⟩ ⟨_, hmem, hin⟩

/-- A range apart from the runtime's GOT slots is apart from slot `l`. -/
theorem apart_got [Kraken.Labels] {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (hg : GotApart a n) {l : Label} (hl : l ∈ runtimeSyms) : Apart (gotAddr l) 8 a n :=
  apart_of_notIn (by decide) hn hnw fun i hi => hg l hl i hi

theorem Apart.symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := Or.symm h

/-- The GOT symbols `Program::new` calls are the runtime's. -/
theorem gotSyms_rt : ∀ l ∈ gotSyms, l ∈ runtimeSyms := by decide

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- The slot's and the compiled program's facts: not wrapping, apart. -/
theorem objs_nw (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    NoWrap (reg m0 .rdi) 216 ∧ NoWrap (reg m0 .rsi) 128 ∧ Apart (reg m0 .rdi) 216 (reg m0 .rsi) 128 := by
  obtain ⟨hnw, hpw⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [List.cons_append, List.nil_append, List.pairwise_cons] at hpw
  exact ⟨hnw (reg m0 .rdi, 216) (by simp), hnw (reg m0 .rsi, 128) (by simp),
    hpw.1 (reg m0 .rsi, 128) (by simp)⟩

/-- A GOT slot does not wrap. -/
theorem got_nw (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {l : Label}
    (hl : l ∈ runtimeSyms) : NoWrap (gotAddr l) 8 :=
  ((pre_rt hpre).2.2.2.2.1.1 l hl).2.1

/-- `TABLES`' facts in `ProgramNewPre`. -/
theorem tables_ok (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    TablesOk σ0 m0 S ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl) :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A jump table of `jumpTables`, its facts. -/
theorem jt_ok (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {t : Label × List Label}
    (ht : t ∈ jumpTables) :
    NoWrap (Kraken.label! t.1).toBitVec (4 * t.2.length) ∧
      RegionsApart [((Kraken.label! t.1).toBitVec, 4 * t.2.length)]
        (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) := by
  obtain ⟨⟨hnw, -⟩, -, hap, -⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
  exact ⟨hnw, hap⟩

theorem jt0_mem : jumpTables[0] ∈ jumpTables := List.getElem_mem (by decide)
theorem jt1_mem : jumpTables[1] ∈ jumpTables := List.getElem_mem (by decide)

/-- `.LJTI188_0`'s facts. -/
theorem jt0_ok (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    NoWrap (addrOf ".LJTI188_0") 24 ∧ RegionsApart [(addrOf ".LJTI188_0", 24)]
      (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) :=
  jt_ok hpre jt0_mem

/-- `.LJTI188_1`'s facts. -/
theorem jt1_ok (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    NoWrap (addrOf ".LJTI188_1") 24 ∧ RegionsApart [(addrOf ".LJTI188_1", 24)]
      (tablesRegion :: ([(reg m0 .rdi, 216), (reg m0 .rsi, 128)] ++ cbl)) :=
  jt_ok hpre jt1_mem

/-- **A byte of a region of the entry but the frame** is the function's to read. -/
theorem entry_mine (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {r : Nat} {b : BitVec 64}
    {n : Nat} (h : (entryRs m0)[r]? = some (b, n)) (hr : r ≠ 0) {i : Nat} (hi : i < n) :
    Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hr11 : r < 11 := by
    by_contra h11
    rw [List.getElem?_eq_none (by simp [entryRs]; omega)] at h
    cases h
  interval_cases r <;> simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact absurd rfl hr
  · exact res_mine hpre hi
  · exact cp_mine hpre hi
  · exact got_mine hpre (by decide) hi
  · exact got_mine hpre (by decide) hi
  · exact got_mine hpre (by decide) hi
  · exact got_mine hpre (by decide) hi
  · exact got_mine hpre (by decide) hi
  · exact (tables_safe hpre hi).1
  · exact (jt_safe hpre jt0_mem (by show i < 4 * 6; omega)).1
  · exact (jt_safe hpre jt1_mem (by show i < 4 * 6; omega)).1

/-- The frame's bytes: on the call's stack, data memory, not the outer memory. -/
theorem frame_byte (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) {i : Nat}
    (hi : i < fsz + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)).isSome ∧
      ¬Out σ0 S m0 (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hx : (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - fsz + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  obtain ⟨hm, -, ho⟩ := frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)
    (by omega) (by omega)
  exact ⟨frame_stack hpre hS (by omega) (by omega), hm, ho⟩

/-- Every region of the entry does not wrap. -/
theorem entry_nw (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) :
    ∀ x ∈ entryRs m0, NoWrap x.1 x.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnr, hnc, -⟩ := objs_nw hpre
  have hT := (tables_ok hpre).2.1.1
  have hj0 := (jt0_ok hpre).1
  have hj1 := (jt1_ok hpre).1
  simp only [entryRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨by unfold NoWrap; rw [toNat_sub_ofNat (by omega)]; omega, hnr, hnc,
    got_nw hpre (by decide), got_nw hpre (by decide), got_nw hpre (by decide),
    got_nw hpre (by decide), got_nw hpre (by decide), hT, hj0, hj1⟩

/-- **The frame is apart from every other region of the entry**: its bytes are on the call's stack,
theirs not. -/
theorem frame_apart (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (entryRs m0)[r]? = some (b, n)) (hr : r ≠ 0) (hn : 0 < n) :
    Apart (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) b n :=
  Iv.apart_of_bytes (by decide) hn fun i hi j hj he =>
    (entry_mine hpre h hr hj).2.2 (he ▸ (frame_byte hpre hS hi).1)

/-- **The slot is apart from every region of the entry but the frame and itself.** -/
theorem slot_apart (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (entryRs m0)[r]? = some (b, n)) (hr : 1 < r) :
    Apart (reg m0 .rdi) 216 b n := by
  obtain ⟨hnr, hnc, hrc⟩ := objs_nw hpre
  have hT := tables_ok hpre
  have hr11 : r < 11 := by
    by_contra h11
    rw [List.getElem?_eq_none (by simp [entryRs]; omega)] at h
    cases h
  have hg := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  interval_cases r <;> simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact hrc
  · exact (apart_got (by decide) hnr hg (by decide)).symm
  · exact (apart_got (by decide) hnr hg (by decide)).symm
  · exact (apart_got (by decide) hnr hg (by decide)).symm
  · exact (apart_got (by decide) hnr hg (by decide)).symm
  · exact (apart_got (by decide) hnr hg (by decide)).symm
  · exact (apart_of_regions (by decide) (by decide) hT.2.1.1 hnr hT.2.2.2.1 (by simp)).symm
  · obtain ⟨hnw, hap⟩ := jt0_ok hpre
    exact (apart_of_regions (by decide) (by decide) hnw hnr hap (by simp)).symm
  · obtain ⟨hnw, hap⟩ := jt1_ok hpre
    exact (apart_of_regions (by decide) (by decide) hnw hnr hap (by simp)).symm

/-- **`TABLES` is apart from every region of the entry past the slot but itself.** -/
theorem tables_apart (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (entryRs m0)[r]? = some (b, n)) (hr : 1 < r) (h8 : r ≠ 8) :
    Apart (addrOf gPowTablesLabel) 56 b n := by
  obtain ⟨hnr, hnc, hrc⟩ := objs_nw hpre
  have hT := tables_ok hpre
  have hr11 : r < 11 := by
    by_contra h11
    rw [List.getElem?_eq_none (by simp [entryRs]; omega)] at h
    cases h
  have hg := hT.2.2.1
  interval_cases r <;> simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
  · exact apart_of_regions (by decide) (by decide) hT.2.1.1 hnc hT.2.2.2.1 (by simp)
  · exact (apart_got (by decide) hT.2.1.1 hg (by decide)).symm
  · exact (apart_got (by decide) hT.2.1.1 hg (by decide)).symm
  · exact (apart_got (by decide) hT.2.1.1 hg (by decide)).symm
  · exact (apart_got (by decide) hT.2.1.1 hg (by decide)).symm
  · exact (apart_got (by decide) hT.2.1.1 hg (by decide)).symm
  · exact absurd rfl h8
  · obtain ⟨hnw, hap⟩ := jt0_ok hpre
    exact (apart_of_regions (by decide) (by decide) hnw hT.2.1.1 hap List.mem_cons_self).symm
  · obtain ⟨hnw, hap⟩ := jt1_ok hpre
    exact (apart_of_regions (by decide) (by decide) hnw hT.2.1.1 hap List.mem_cons_self).symm

/-- An entry region, its size positive. -/
theorem entryRs_pos {r : Nat} {b : BitVec 64} {n : Nat} [Kraken.Labels]
    (h : (entryRs m0)[r]? = some (b, n)) : 0 < n := by
  have hr11 : r < 11 := by
    by_contra h11
    rw [List.getElem?_eq_none (by simp [entryRs]; omega)] at h
    cases h
  interval_cases r <;> simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h <;> decide

/-- **The entry's environment is well formed**: the writable regions (the frame, the slot,
`TABLES`) apart from every other. -/
theorem entry_wf (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hE : ∀ r : Nat, (entry.envAt k (g0 m0) m0).regions[r]? = (entryRs m0)[r]? := fun r => by
    show (entry.regions (g0 m0))[r]? = _
    rw [entry_regions]
  -- the writable regions' pairs
  have hW : ∀ r r' b b' n n', r ∈ [0, 1, 8] → r ≠ r' → (entryRs m0)[r]? = some (b, n) →
      (entryRs m0)[r']? = some (b', n') → Apart b n b' n' := by
    intro r r' b b' n n' hr hne h h'
    have hn' := entryRs_pos h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp only [entryRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact frame_apart hpre hS h' (Ne.symm hne) hn'
    · simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases Nat.lt_or_ge 1 r' with h1 | h1
      · exact slot_apart hpre h' h1
      · obtain rfl : r' = 0 := by omega
        simp only [entryRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact (frame_apart hpre hS (r := 1) rfl (by decide) (by decide)).symm
    · simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases Nat.lt_or_ge 1 r' with h1 | h1
      · exact tables_apart hpre h' h1 (Ne.symm hne)
      · rcases Nat.lt_or_ge r' 1 with h0 | h0
        · obtain rfl : r' = 0 := by omega
          simp only [entryRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact (frame_apart hpre hS (r := 8) rfl (by decide) (by decide)).symm
        · obtain rfl : r' = 1 := by omega
          simp only [entryRs, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
            Prod.mk.injEq] at h'
          obtain ⟨rfl, rfl⟩ := h'
          exact (slot_apart hpre (r := 8) rfl (by decide)).symm
  refine ⟨fun r b n h => ?_, fun r b n h i hi => ?_, fun r r' b b' n n' hro hne h h' => ?_⟩
  · rw [hE] at h
    exact entry_nw hpre hS _ (List.mem_of_getElem? h)
  · rw [hE] at h
    show (m0.dmem.get? _).isSome
    by_cases h0 : r = 0
    · subst h0
      simp only [entryRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact (frame_byte hpre hS hi).2.1
    · exact (entry_mine hpre h h0 hi).1
  · rw [hE] at h h'
    have hr11 : r < 11 := by
      by_contra h11
      rw [List.getElem?_eq_none (by simp [entryRs]; omega)] at h
      cases h
    have hro' : r ∉ roBase := hro
    have hr : r ∈ [0, 1, 8] := by
      simp only [roBase, List.mem_cons, List.not_mem_nil, or_false] at hro'
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    exact hW r r' b b' n n' hr hne h h'

/-- The GOT slots' words at the entry. -/
theorem entry_words (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) :
    ∀ w ∈ gotWords 2 gotSyms, ∀ i < w.n, m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  have hgs := (pre_rt hpre).2.2.2.2.1
  have hE : (entry.envAt k (g0 m0) m0).regions = entryRs m0 := entry_regions
  intro w hw i hi
  simp only [gotWords, gotSyms, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.zero_add] at hi ⊢
  · rw [Env.base_eq (b := gotAddr "calloc") (n := 8) (by rw [hE]; rfl)]
    exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs (by decide) hi
  · rw [Env.base_eq (b := gotAddr "malloc") (n := 8) (by rw [hE]; rfl)]
    exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs (by decide) hi
  · rw [Env.base_eq (b := gotAddr "free") (n := 8) (by rw [hE]; rfl)]
    exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs (by decide) hi
  · rw [Env.base_eq (b := gotAddr "memcpy") (n := 8) (by rw [hE]; rfl)]
    exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs (by decide) hi
  · rw [Env.base_eq (b := gotAddr "memmove") (n := 8) (by rw [hE]; rfl)]
    exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs (by decide) hi

/-- The entry's regions miss the outer memory. -/
theorem entry_out (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.regions (g0 m0))[r]? = some (b, n) →
      ∀ i < n, ¬Out σ0 S m0 (b + BitVec.ofNat 64 i) := by
  intro r b n h i hi
  rw [entry_regions] at h
  by_cases h0 : r = 0
  · subst h0
    simp only [entryRs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact (frame_byte hpre hS hi).2.2
  · exact (entry_mine hpre h h0 hi).not_out hpre

/-- **At the entry.** -/
theorem entry_at (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) (hS : fsz ≤ S) :
    At2 k m0 fsz (Out σ0 S m0) (Hp σ0 m0) entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf hpre hS) (entry_words hpre) (entry_out hpre hS) trivial

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Entry
