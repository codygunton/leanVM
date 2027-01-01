module

public import ProverAsm.Layout.X64.Build.Kit
public import ProverAsm.Runtime.ThereOf

/-!
# The build fragment as a call that dispatches (`EntryOk`)

A dispatch's pool facts (`poolThere_of_since`, `barFix_of_since`) are stated from the entry of the function that
dispatches, whose frame is on
its own stack. The fragment runs inside `prove_execution`, whose frame is above RSP. `entryM m` is the state `m` seen
as such an entry: RSP is
`2880` higher, so that the frame's `2888` bytes, and the `S` bytes below, are its stack of `S + 2880` bytes with the
return address
(`entry_scratch`). `BuildPre.entryOk`: from `BuildPre`, `EntryOk` there, with the blocks that the fragment frees as
given blocks, for
the vtable of each job that the build publishes. It serves the build's five dispatches.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions dispatchVtables)
open ProverAsm.Statement.Build.X64

@[expose] public section

/-- The fragment's state `m` as the entry of a function whose stack holds the frame. -/
def entryM (m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m + 2880#64) }

end

public section

theorem entryM_rsp (m : MachineData) : rspOf (entryM m) = rspOf m + 2880#64 := by
  show (m.regs.set64 .rsp (rspOf m + 2880#64)).get64 .rsp = _
  rfl

theorem entryM_dmem (m : MachineData) : (entryM m).dmem = m.dmem := by
  unfold entryM
  rfl

theorem entryM_toNat {m : MachineData} (h : (rspOf m).toNat + 2888 ≤ 2 ^ 64) : (rspOf (entryM m)).toNat =
    (rspOf m).toNat + 2880 := by
  rw [entryM_rsp]
  exact toNat_add_ofNat (rspOf m) 2880 (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) _) h)

theorem gotApart_byte [Kraken.Labels] {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) :
    GotApart q 1 :=
  fun l hl i hi hin ↦ h l hl i hi (BarFix.one hin ▸ hq)

theorem jobVtable_mem {v : Label × Label} (hv : v ∈ buildJobVtables) : (v.1, vtableCall + 8) ∈ buildVtables :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun v : Label × Label ↦ (v.1,
      vtableCall + 8))
    (List.mem_append_left _ hv)))

theorem slot_vtable {x q : BitVec 64} (hq : InRange (x + BitVec.ofNat 64 vtableCall) 8 q) : InRange x
    (vtableCall + 8) q :=
  BarFix.sub hq (Nat.le_refl _) (by decide)

/-- The stack of `S + k` bytes from `k` above an address `x`, with its return address. -/
theorem raise_iff {x y q : BitVec 64} {S k : Nat} (hS : S ≤ x.toNat) (hy : y.toNat = x.toNat + k)
    (hk : x.toNat + (k + 8) ≤ 2 ^ 64) :
    InRange (y - BitVec.ofNat 64 (S + k)) (S + k + 8) q ↔ x.toNat - S ≤ q.toNat ∧ q.toNat < x.toNat + (k + 8) := by
  have e : (y - BitVec.ofNat 64 (S + k)).toNat = x.toNat - S := by
    rw [Fragment.sub_toNat (by omega)]
    omega
  rw [inRange_iff (by rw [e]; omega), e]
  omega

theorem stackOk_of {m : MachineData} {n : Nat} (h1 : n ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (h : ∀ q, scratchRet m n q → (m.dmem.get? q).isSome) : StackOk m n :=
  ⟨h1, h2, fun _ hi ↦ h _ (inRange_ofLt hi)⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64} {sc : Scratches}
  {a : BuildArgs} {m : MachineData}

/-- **The entry's stack** is the fragment's and its frame. -/
theorem entry_scratchCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {q : BitVec 64} :
    scratchRet (entryM m) (S + 2880) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 2888 := by
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  exact raise_iff (k := 2880) h.rtPre.1.1 (entryM_toNat hnw) hnw

/-- `entry_scratch` from `BuildPreCore` (`entry_scratchCore`). -/
theorem entry_scratch (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {q : BitVec 64} :
    scratchRet (entryM m) (S + 2880) q ↔ (rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 2888 :=
  entry_scratchCore (h := h.core)

/-- A byte of it is on the fragment's stack or in the frame. -/
theorem entry_orCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {q : BitVec 64}
    (hq : scratchRet (entryM m) (S + 2880) q) : scratchRet m S q ∨ Fragment.InFrag m 2888 q := by
  rw [entry_scratchCore h] at hq
  have hst := h.rtPre.1
  have h1 := hst.1
  have h2 := hst.2.1
  by_cases hlt : q.toNat < (rspOf m).toNat + 8
  · left
    unfold scratchRet
    rw [inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega
  · right
    rw [h.frame.inFrag_iff]
    omega

/-- `entry_or` from `BuildPreCore` (`entry_orCore`). -/
theorem entry_or (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {q : BitVec 64}
    (hq : scratchRet (entryM m) (S + 2880) q) : scratchRet m S q ∨ Fragment.InFrag m 2888 q :=
  entry_orCore (h := h.core) (hq := hq)

/-- A region of the build's (`buildReads`, `IN_TASK`, the blocks, the vtables, the constants) is off that stack. -/
theorem region_offCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) {q : BitVec 64}
            (hq : InRange r.1 r.2 q) :
    ¬ scratchRet (entryM m) (S + 2880) q ∧ ¬ σ.own q ∧ GotApart q 1 := by
  obtain ⟨h1, h2, h3⟩ := h.entry hr
  have hst := h.rtPre.1
  refine ⟨fun hs ↦ ?_, ?_, gotApart_byte h3 hq⟩
  · have hn := Fragment.not_scratchRet_of_offStack hst h1 hq
    rcases entry_orCore h hs with hs | hf
    · exact hn hs
    · rw [h.frame.inFrag_iff] at hf
      by_cases hlt : (rspOf m).toNat ≤ q.toNat
      · exact h.apartFrame q ⟨_, List.mem_singleton_self _, (inRange_iff h.frame.2.1).mpr ⟨hlt, hf.2⟩⟩ ⟨r, hr, hq⟩
      · refine hn ?_
        rw [entry_scratchCore h] at hs
        have hS := hst.1
        unfold scratchRet
        rw [inRange_iff (by rw [Fragment.sub_toNat hS]; have := hst.2.1; omega), Fragment.sub_toNat hS]
        omega
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange h1.1 hq
    exact h2 i hi

/-- `region_off` from `BuildPreCore` (`region_offCore`). -/
theorem region_off (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) {q : BitVec 64}
            (hq : InRange r.1 r.2 q) :
    ¬ scratchRet (entryM m) (S + 2880) q ∧ ¬ σ.own q ∧ GotApart q 1 :=
  region_offCore (h := h.core) (hr := hr) (hq := hq)

/-- **A vtable, the `tls_index`, a table or a constant is off the pool's bytes and its threads'.** -/
theorem back_free (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem q := fun hb ↦
  (h.frame.sharedApart.2.2.2.1 q hb).2.2.2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_append_right _ hr))), hq⟩

/-- **The `call` slot of a job's vtable is off the pool's bytes and its threads'.** -/
theorem vtable_free (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {v : Label × Nat}
    (hv : v ∈ buildVtables)
    {q : BitVec 64} (hq : InRange (addrOf v.1) v.2 q) : ¬ PoolBytes σ T pool wp cell sc.tbs m.dmem q :=
  back_free h (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) hv))) hq

/-- **A vtable, the `tls_index`, a table or a constant is off the workers' scratches.** -/
theorem back_scratchCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ InRegions (sc.regions T) q := fun hs ↦
  h.scratchPre q hs ⟨r, List.mem_append_right _ hr, hq⟩

/-- `back_scratch` from `BuildPreCore` (`back_scratchCore`). -/
theorem back_scratch (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ InRegions (sc.regions T) q :=
  back_scratchCore (h := h.core) (hr := hr) (hq := hq)

/-- **A vtable, the `tls_index`, a table or a constant is off the blocks that the fragment frees.** -/
theorem back_takenCore (h : BuildPreCore cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ InRegions a.taken q := fun ⟨b, hb, hin⟩ ↦ by
  have hf : b ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) := List.mem_append_left _ (List.mem_append_right _ hb)
  exact Fragment.not_apart (h.entry (List.mem_append_left _ hf)).1.1 (h.entry (List.mem_append_right _ hr)).1.1 hin hq
    (h.front_apart hf hr)

/-- `back_taken` from `BuildPreCore` (`back_takenCore`). -/
theorem back_taken (h : BuildPreAt cold rt S σ T pool wp cell tb sc proveBuildLoc a m) {r : BitVec 64 × Nat}
    (hr : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : ¬ InRegions a.taken q :=
  back_takenCore (h := h.core) (hr := hr) (hq := hq)

theorem lateMem_bytes (hT : 2 ≤ T) {q : BitVec 64} (hq : LateMem σ T sc.tbs q) :
    PoolBytes σ T pool wp cell sc.tbs m.dmem q := by
  rcases hq with hq | ⟨w, -, hw, hq⟩
  · exact .inr (.inr ⟨hT, hq⟩)
  · exact .inr (.inl ⟨w, hw, .inr hq⟩)

/-- **The fragment's start is the entry of a call that dispatches**, for each job that the build publishes. -/
theorem _root_.ProverAsm.Contract.Layout.BuildPreAt.entryOk (h : BuildPreAt .none rt S σ T pool wp cell tb sc
    proveBuildLoc a m)
    {v : Label × Label} (hv : v ∈ buildJobVtables) :
    EntryOk rt (S + 2880) σ T pool wp cell sc a.taken (addrOf v.1) (entryM m) := by
  have hF := h.frame
  obtain ⟨hst, hinv, hla, hown, hgs, hgo⟩ := h.rtPre
  have hnw : (rspOf m).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hS := hst.1
  have eR : (rspOf (entryM m)).toNat = (rspOf m).toNat + 2880 := entryM_toNat hnw
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hF.sharedApart
  have hsome : ∀ q, scratchRet (entryM m) (S + 2880) q → (m.dmem.get? q).isSome := fun q hq ↦ by
    rcases entry_or h hq with hs | hf
    · exact BarFix.mapped hst.2.2 hs
    · by_cases hlt : (rspOf m).toNat ≤ q.toNat
      · rw [hF.inFrag_iff] at hf
        exact BarFix.mapped hF.2.2.1 ((inRange_iff hnw).mpr ⟨hlt, hf.2⟩)
      · refine BarFix.mapped hst.2.2 (a := rspOf m - BitVec.ofNat 64 S) ?_
        rw [entry_scratch h] at hq
        rw [inRange_iff (by rw [Fragment.sub_toNat hS]; have := hst.2.1; omega), Fragment.sub_toNat hS]
        omega
  have frameR : ∀ {q}, Fragment.InFrag m 2888 q → InRegions ((Fragment.fragBase m, 2888 + 8) ::
      (proveBuildLoc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ (vtableRegions buildVtables ++ tlsIndexRegions
            [addrOf inTaskTlsIndexLabel] ++ buildRod) ++
        [(addrOf gPowTablesLabel, 56)])) q := fun hf ↦ ⟨_, List.mem_cons_self, hf⟩
  have takenR : ∀ {q}, InRegions a.taken q → InRegions ((Fragment.fragBase m, 2888 + 8) ::
      (proveBuildLoc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ (vtableRegions buildVtables ++ tlsIndexRegions
            [addrOf inTaskTlsIndexLabel] ++ buildRod) ++
        [(addrOf gPowTablesLabel, 56)])) q := fun ⟨r, hr, hin⟩ ↦
    ⟨r, List.mem_cons_of_mem _ (by simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hr)))))), hin⟩
  have appR : ∀ {l l' : List (BitVec 64 × Nat)} {q}, InRegions (l ++ l') q → InRegions l q ∨ InRegions l' q := fun ⟨r,
      hr, hin⟩ ↦
    (List.mem_append.1 hr).imp (fun hr ↦ ⟨r, hr, hin⟩) fun hr ↦ ⟨r, hr, hin⟩
  have appL : ∀ {l l' : List (BitVec 64 × Nat)} {q}, InRegions l q → InRegions (l ++ l') q := fun ⟨r, hr, hin⟩ ↦
    ⟨r, List.mem_append_left _ hr, hin⟩
  have appRr : ∀ {l l' : List (BitVec 64 × Nat)} {q}, InRegions l' q → InRegions (l ++ l') q := fun ⟨r, hr, hin⟩ ↦
    ⟨r, List.mem_append_right _ hr, hin⟩
  have hor : ∀ q, scratchRet (entryM m) (S + 2880) q → scratchRet m S q ∨ Fragment.InFrag m 2888 q := fun _ ↦ entry_or h
  have hro : ∀ r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
        (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod), ∀ q,
            InRange r.1 r.2 q → ¬ scratchRet (entryM m) (S + 2880) q ∧ ¬ σ.own q ∧ GotApart q 1 :=
    fun _ hr _ ↦ region_off h hr
  have tlsOff : ∀ r ∈ a.taken, ∀ q, InRange r.1 r.2 q → r ∈ (Fragment.fragBase m, 2888 + 8) ::
      (proveBuildLoc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ (vtableRegions buildVtables ++ tlsIndexRegions
            [addrOf inTaskTlsIndexLabel] ++ buildRod) ++
        [(addrOf gPowTablesLabel, 56)]) → (∀ r ∈ (Fragment.fragBase m, 2888 + 8) ::
      (proveBuildLoc.frame m ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ (vtableRegions buildVtables ++ tlsIndexRegions
            [addrOf inTaskTlsIndexLabel] ++ buildRod) ++
        [(addrOf gPowTablesLabel, 56)]), InRange r.1 r.2 q → r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel]) →
            False :=
    fun r hr q hin hm a5 ↦ by
      have hx := a5 r hm hin
      have hf : r ∈ buildReads proveBuildLoc m ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
          traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) := List.mem_append_left _ (List.mem_append_right _ hr)
      have hb : r ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
        List.mem_append_left _ (List.mem_append_right _ hx)
      have hn := (h.entry (List.mem_append_left _ hf)).1.1
      exact Fragment.not_apart hn hn hin hin (h.front_apart hf hb)
  have hrd := h.2.2.2.2.1
  have ed := entryM_dmem m
  generalize entryM m = mE at eR hsome hor hro ed ⊢
  have h4 : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q →
      ¬ scratchRet mE (S + 2880) q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T ++ a.taken) q := fun q hq ↦ by
    obtain ⟨a1, a2, a3, a4⟩ := s4 q hq
    exact ⟨fun hs ↦ (hor q hs).elim a1 fun hf ↦ a4 (appRr (frameR hf)), a2, a3,
      fun hr ↦ a4 ((appR hr).elim appL fun hr ↦ appRr (takenR hr))⟩
  refine ⟨⟨stackOk_of (by omega) (by omega) (by rw [ed]; exact hsome), by rw [ed]; exact hinv, by rw [ed]; exact hla,
      fun q hq ↦ ?_,
      by rw [ed]; exact hgs, fun l hl i hi hq ↦ ?_⟩,
    by rw [ed]; exact hrd, ⟨by rw [ed]; exact s1, s2, s3, by rw [ed]; exact h4, fun hT q hq ↦ ?_,
        by rw [ed]; exact s6⟩, fun q hq hs ↦ ?_, fun q ⟨r, hr, hin⟩ ↦ ?_, fun hT q hq hr ↦ ?_,
    fun q hq ↦ ?_⟩
  · exact (hor q hq).elim (hown q) fun hf ↦ (hF.byte hf).1
  · exact (hor _ hq).elim (hgo l hl i hi) fun hf ↦ hF.gotApart l hl i hi hf
  · obtain ⟨a1, a2, a3, a4, a5⟩ := s5 hT q hq
    refine ⟨fun hs ↦ (hor q hs).elim a1 fun hf ↦ ?_, a2, a3, a4, fun r hr hin ↦ ?_⟩
    · have := congrArg Prod.snd (List.mem_singleton.1 (a5 _ List.mem_cons_self hf))
      exact absurd this (by show ¬ 2888 + 8 = 16; decide)
    · exact (tlsOff r hr q hin ((List.mem_cons_of_mem _ (by
          simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hr)))))))) a5).elim
  · exact (hor q hs).elim (fun hs ↦ hF.stackScratch hs hq) fun hf ↦ (hF.byte hf).2 hq
  · have := hro r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))) q hin
    exact ⟨this.1, this.2.2⟩
  · obtain ⟨r, hr, hin⟩ := hr
    exact tlsOff r hr q hin (List.mem_cons_of_mem _ (by
        simp only [List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hr)))))))
      (s5 hT q hq).2.2.2.2
  · have hq' := slot_vtable hq
    have hm : (addrOf v.1, vtableCall + 8) ∈ vtableRegions buildVtables :=
      List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)
    obtain ⟨a1, a2, -⟩ := hro (addrOf v.1, vtableCall + 8) (List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_left _ hm))) q hq'
    have hsl := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv
    refine ⟨by rw [ed]; exact BarFix.mapped hsl.1.1 hq, a2, a1, fun hr ↦ (appR hr).elim (fun hr ↦ ?_) fun ⟨r, hr,
        hin⟩ ↦ ?_⟩
    · exact back_scratch h (List.mem_append_left _ (List.mem_append_left _ hm)) hq' hr
    · exact back_taken h (List.mem_append_left _ (List.mem_append_left _ hm)) hq' ⟨r, hr, hin⟩

end

#guard_axioms ProverAsm.Contract.Layout.BuildPreAt.entryOk

end

end ProverAsm.Layout.X64.Build
