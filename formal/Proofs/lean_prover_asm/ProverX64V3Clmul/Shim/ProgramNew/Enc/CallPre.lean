module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Regions

/-!
# The preconditions of the encode loop's calls

At a call from the loop (the callee entered `fsz` below the entry's RSP, `Sc + fsz ≤ S`), with
the runtime along the function (`RtIn`'s parts) and the bytes the function only reads as at the
entry (`hkeep`): the parts of the precondition of `g_pow`'s and `TABLES`' initializer's calls
(`stackOffLive_call`, `tablesOk_call`, `constsOk_call`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## Ranges -/

/-- Ranges none of whose bytes the other holds are apart. -/
theorem apart_of_bytes {x y : BitVec 64} {n m : Nat} (hy : NoWrap y m)
    (hn : 0 < n) (hm : 0 < m)
    (h : ∀ i < n, ¬InRange y m (x + BitVec.ofNat 64 i)) : Apart x n y m := by
  by_contra hap
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by omega) (by omega) hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  unfold NoWrap at hy
  exact h i hi ((inRange_iff hy).mpr ⟨h3, h4⟩)

/-- A range apart from the caller's stack is apart from a callee's, entered `fsz` below. -/
theorem apart_call {S Sc : Nat} (hS : Sc + fsz ≤ S) {m0 d : MachineData}
    (hS0 : S ≤ (rspOf m0).toNat) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {x : BitVec 64}
    {n : Nat} (h : Apart x n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart x n (rspOf d - BitVec.ofNat 64 Sc) (Sc + 8) := by
  have h1 : (rspOf d).toNat = (rspOf m0).toNat - fsz := by rw [hrsp, toNat_sub_ofNat (by omega)]
  unfold Apart at h ⊢
  rw [toNat_sub_ofNat hS0] at h
  rw [toNat_sub_ofNat (by omega), h1]
  omega

/-- `OffStack` for a callee entered `fsz` below. -/
theorem offStack_call {S Sc : Nat} (hS : Sc + fsz ≤ S) {m0 d : MachineData}
    (hS0 : S ≤ (rspOf m0).toNat) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {x : BitVec 64}
    {n : Nat} (h : OffStack m0 S x n) : OffStack d Sc x n :=
  ⟨h.1, apart_call hS hS0 hrsp h.2⟩

/-- A word in memory that agrees on its bytes. -/
theorem wordAt_congr {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    WordAt d' a n v :=
  ⟨fun i hi => by rw [he i hi]; exact h.1 i hi, (ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq he).trans h.2⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8} {prog : List Op}
  {hints : List (Nat × List RHint)} {cbl : List HeapBlock} {m0 : MachineData}

/-- A byte the function only reads, none of `TABLES`', as at the entry. -/
abbrev Keep (σ0 : RtState) (S : Nat) (m0 d : MachineData) : Prop :=
  ∀ a, Mine σ0 S m0 a → ¬InRange (addrOf gPowTablesLabel) 56 a → d.dmem.get? a = m0.dmem.get? a

/-- **A live block is off a callee's stack.** -/
theorem stackOffLive_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {σ : RtState} {d : MachineData} (hla : LiveApart σ d.dmem)
    (hnf : NewFrom σ0 m0 σ) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) :
    StackOffLive σ (rspOf d - BitVec.ofNat 64 Sc) (Sc + 8) := fun b hb => by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine apart_call hS hS0 hrsp (apart_of_bytes
    (by unfold NoWrap; rw [toNat_sub_ofNat hS0]; omega) (hla.2.2 b hb).2.2.2.2.1 (by omega)
    fun i hi hin => ?_)
  exact live_off_stack hpre hnf hb hi hin

omit [Host] in
/-- A byte the function only reads is none of a live block's at `σ` when new since the entry. -/
theorem mine_not_new {σ : RtState} (hnf : NewFrom σ0 m0 σ) {b : HeapBlock} (hb : b ∈ σ.live)
    (h0 : b ∉ σ0.live) {i : Nat} (hi : i < b.2) (h : Mine σ0 S m0 (b.1 + BitVec.ofNat 64 i)) :
    False :=
  (hnf b hb h0 i hi).elim h.2.1 h.not_unm

/-- **A live block is apart from `TABLES`**: live at the entry (`TablesOk`), or handed out since
(`NewFrom`), its bytes then none of the function's to read. -/
theorem live_tables_apart (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {σ : RtState}
    {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d) (hnf : NewFrom σ0 m0 σ)
    {b : HeapBlock} (hb : b ∈ σ.live) : Apart b.1 b.2 tablesRegion.1 56 := by
  obtain ⟨-, hoff, -, -, hlive, -⟩ := pre_tables hpre
  have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := hoff.1
  by_cases h0 : b ∈ σ0.live
  · exact hlive b h0
  · refine apart_of_bytes hnwT (hrt.2.1.1.2.2 b hb).2.2.2.2.1 (by omega) fun i hi hin => ?_
    have hnwT' := hnwT
    unfold NoWrap at hnwT'
    rw [show tablesRegion.1 = addrOf gPowTablesLabel from rfl, inRange_iff hnwT'] at hin
    obtain ⟨j, hj, he⟩ := addr_of_range hin.1 hin.2
    exact mine_not_new hnf hb h0 hi (by rw [he]; exact (tables_safe hpre hj).1)

/-- **`g_pow`'s `TABLES` facts** at a call from the loop. -/
theorem tablesOk_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {σ : RtState} {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d)
    (htab : GPowTablesAt σ d.dmem) (hnf : NewFrom σ0 m0 σ)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hkeep : Keep σ0 S m0 d) :
    TablesOk σ d Sc [] := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, hoff, hgot, -, -, hvt, hvoff, hvown, hvap, -, herr, heown, heap, -⟩ := pre_tables hpre
  have hnwT : NoWrap (addrOf gPowTablesLabel) 56 := hoff.1
  have hvmine : ∀ i < 8, Mine σ0 S m0 (addrOf gPowInitVtableLabel + 32#64 + BitVec.ofNat 64 i) :=
    fun i hi => ⟨hvt.1.1 i hi, hvown i hi,
      not_scratch_of_offStack hS0 hS1 hvoff hi⟩
  have hemine : ∀ i < 8, Mine σ0 S m0 (gotAddr "__errno_location" + BitVec.ofNat 64 i) := fun i hi =>
    ⟨herr.1 i hi, heown i hi, herr.2.2 i hi⟩
  have hnil : ∀ x : BitVec 64 × Nat, RegionsApart [x] [] := fun _ _ _ h => by
    obtain ⟨_, h, _⟩ := h; cases h
  refine ⟨htab, offStack_call hS hS0 hrsp hoff, hgot, hnil _,
    fun b hb => live_tables_apart hpre hrt hnf hb, ?_,
    offStack_call hS hS0 hrsp hvoff,
    fun i hi ho => (hrt.2.2 _ ho).elim (hvmine i hi).2.1 (hvmine i hi).not_unm, hvap, hnil _,
    ⟨fun i hi => ?_, herr.2.1, fun i hi h => herr.2.2 i hi (scratch_call hpre hS hrsp h)⟩,
    fun i hi ho => (hrt.2.2 _ ho).elim (hemine i hi).2.1 (hemine i hi).not_unm, heap, hnil _⟩
  · exact ⟨wordAt_congr hvt.1 fun i hi => hkeep _ (hvmine i hi)
      (not_inRange_of_apart hvoff.1 hnwT hvap hi), hvt.2⟩
  · rw [hkeep _ (hemine i hi) (not_inRange_of_apart herr.2.1 hnwT (Or.symm heap) hi)]
    exact herr.1 i hi

/-- **The callees' constants** at a call from the loop. -/
theorem constsOk_call (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {Sc : Nat}
    (hS : Sc + fsz ≤ S) {σ : RtState} {d : MachineData} (hrt : ProverAsm.Bus.X64.RtAt rt σ0 m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hkeep : Keep σ0 S m0 d) : ConstsOk σ d Sc [tablesRegion] := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  intro ts hts
  obtain ⟨hta, hap, hown⟩ := pre_consts hpre ts hts
  have hmine : ∀ t ∈ ts, ∀ i < t.2.length,
      Mine σ0 S m0 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
        ¬InRange (addrOf gPowTablesLabel) 56 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    fun t ht i hi => by
      obtain ⟨⟨hb, -⟩, hmap, hnw, hst⟩ := hta t ht
      refine ⟨⟨hmap i hi, hown t ht i hi,
        not_scratch_of_offStack hS0 hS1 ⟨hnw, hst⟩ hi⟩, fun hin => ?_⟩
      refine hap _ ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩ ⟨_, List.mem_cons_self .., hin⟩
      unfold NoWrap at hnw
      exact (inRange_iff hnw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine ⟨fun t ht => ?_, fun p hp hp' => hap p hp (by
      obtain ⟨q, hq, hin⟩ := hp'
      simp only [List.mem_singleton] at hq
      exact ⟨q, by rw [hq]; exact List.mem_cons_self .., hin⟩),
    fun t ht i hi ho => (hrt.2.2 _ ho).elim (hmine t ht i hi).1.2.1 (hmine t ht i hi).1.not_unm⟩
  obtain ⟨⟨hb, hal⟩, hmap, hnw, hst⟩ := hta t ht
  refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => hk.getRt (hown t ht i hi) (hmap i hi), hnw, apart_call hS hS0 hrsp hst⟩
  rw [hkeep _ (hmine t ht i hi).1 (hmine t ht i hi).2]
  exact hb i hi

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
