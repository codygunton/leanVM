module

public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell

/-!
# `walk::<Mem>`'s inlined `Machine::put` (x86-64): the error exits

After `Mem::conflict` or `Mem::spread` returned an error (`NewErrAt` at `144(%rsp)`, its fault a
conflict, tag `0`), the put stages it (`ErrStaged`: at `464(%rsp)` after the conflict, then
`.LBB484_1179`'s copy to `752(%rsp)`; at `752(%rsp)` directly after the spread) and writes it to
the walk's result (`.LBB484_1186`), then jumps to the error exit (7658): `PutPost`'s error branch.

- `staged_leaf`: a walk's leaf that staged the error (`stagedOk`).
- `err_760`: from the error staged at `752(%rsp)` at `iE`, `PutPost`.
- `err_472`: from the error staged at `464(%rsp)` at `iSt`, `PutPost`.
- `staged_leafE`, `err_760E`, `err_472E`: the same in `E3/ErrExit`'s shape (`eShape`; `stage_8094`,
  `exit_8113`).
- `err_direct`: a direct tail (`direct`), from the call's return with the error at the result slot
  `eo`, to the error exit (`err_tailG`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes NewErrAt faultBytes)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverAsm.Model.Execute (maxCells Cell Fault)
open LeanVM.Parameters (E)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat} {hl : Bool}

/-- **A leaf that staged the error** (`stagedOk`) from the loop at `s` at `m`: the loop still at
`s`, the locals kept, a step lifted, the error of `m`'s slot `144` staged at `o`. -/
theorem staged_leaf {P : PutCode} {s : LS} {m m' : MachineData} (h : On c s L m) {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m [] [] ret) S m') {o : Nat} (hok : stagedOk P hl o S = true)
    (ho : o + 95 ≤ frameBytes) :
    On c s L m' ∧ KeepsLocals c hl m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ ErrStaged c m.dmem o P.ra P.rb m' := by
  simp only [stagedOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hra, hrb⟩, hcp⟩, hww⟩, hff⟩, hrsp⟩ := hok
  have hwf : (c.env m [] [] ret).WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  obtain ⟨hon', kl, -⟩ := h.leaf hwf hm hrsp hww hff
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hww
  have hok' := h.spills_ok (ex := []) (ret := ret) hff
  exact ⟨hon', kl, fun hst ↦ hst.then_fixed h hk hs fun p hp ↦ c.frame_or_name (hok' p hp).1.1,
    ErrStaged.of_leaf h hm hra hrb hcp ho⟩

omit [Host] in
/-- The conflict's tag `0`, the fault's first word. -/
theorem tag0 {d0 : DataMem} {eo : Nat} {f : Nat → Option UInt8} {pc : Nat} {eb : List Region}
    (hnew : NewErrAt d0 (c.slot eo) f pc eb) (htag : ∀ i < 4, f i = some 0) :
    WordAt d0 (c.slot eo + 24#64) 4 0 := by
  obtain ⟨-, -, -, -, -, -, hf, -⟩ := hnew
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  rw [BitVec.add_assoc, show (24#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (24 + i) by
    rw [BitVec.ofNat_add], hf i (by have : faultBytes = 72 := rfl; omega), htag i hi, Nat.zero_div]
  rfl

/-- **The error to `tE` by a direct tail** (`direct`): from a call's return (`i`) with the error
at the result slot `eo` (`NewErrAt`, a conflict's, tag `0`), the walk whose leaves copy it to the
result at `tE` (`exitLeafOkAt tE eo lim2`, `err_tailF`): `PutPostF`'s error branch, the frame from the
put's start `m1` kept off the result and `lim2` (`hfr` to the call's return), or a stop. -/
theorem err_direct (hpl : Placed ExecuteMem.code k) {P : PutCode}
    (hooF : P.eo + 8 + 104 ≤ frameBytes) {s0 s s2 : LS} {m0 m1 : MachineData} {a : Nat} {v : E}
    {fl : Fault} (hput : s.mem.put a v = .error fl) {eb : List Region} {st : MachineState} {i : Nat}
    (hpc : st.pc = Host.addrOf (k + i)) (hon : On c s2 L st.data)
    (hstep : Step c s0 s2 eb m0 st.data) (hkl : KeepsLocals c hl m0 st.data)
    (hfresh : ∀ b ∈ eb, b ∉ s2.blocks) (hks : s2.ks = s0.ks) (hes : s2.es = s0.es)
    (hfr : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot P.eo) errBytes p →
      st.data.dmem.get? p = m1.dmem.get? p)
    {f : Nat → Option UInt8} {pc : Nat} (hnew : NewErrAt st.data.dmem (c.slot P.eo) f pc eb)
    (htag : ∀ i < 4, f i = some 0)
    (hpcI : c.PcIs pc) {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts i putS0 = some lv)
    (hlv : lv.all (exitLeafOkAt P.tE P.eo P.lim2) = true) :
    Eventually (step1 Host.exe) (PutPostF c k hl s0 L m0 P P.eo P.tE m1 s a v) st :=
  (err_tailF hpl hon hpc hooF hnew (tag0 hnew htag) (by decide) hpcI (bd := [])
    (fun _ h ↦ absurd h List.not_mem_nil) hw hlv).mono fun _ h ↦ match h with
    | .inl ⟨hpc', hon', kl, hlift, herr, hfr'⟩ => ⟨.inr (.inl ⟨hpc', KeepsLocals.trans hkl
        (KeepsLocals.of_true kl), s2, eb, fl, hon', hlift hstep, herr.congr (put_tag hput), hfresh, hput, hks, hes⟩),
        .inr fun _ p hp hn hl2 ↦ (hfr' p hp hl2).trans (hfr p hp hn)⟩
    | .inr hs => PutPostF.stop (.of_alloc ⟨_, hput⟩ hs)

/-- **The error exit** from the error staged at `752(%rsp)` (`iE`): the loop at `s2`, a step from
the handler's entry handing out the error's blocks `eb`, none of `s2`'s; the put failing. -/
theorem err_760 (hpl : Placed ExecuteMem.code k) {P : PutCode} {SE : SState}
    (hwE : run code jt [7658] P.iE putS0 = some [⟨[], SE, .at 7658⟩])
    (hcE : (∀ i < 8, findWrite 1 (0 + i) SE.mem = some (.reg P.ra, i)) ∧
      findWrite 1 8 SE.mem = some (.un .trunc .W8 (.reg P.rb), 0) ∧
      copiesAt SE.mem 1 9 95 760 = true ∧ writesWithin SE [(1, 0, 104)] = true ∧
      SE.reg .rsp = some (.ptr 0 8))
    {s0 s s2 : LS} {m0 m1 : MachineData} {a : Nat} {v : E} {fl : Fault}
    (hput : s.mem.put a v = .error fl) {eb : List Region} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + P.iE)) (hon : On c s2 L st.data)
    (hstep : Step c s0 s2 eb m0 st.data) (hkl : KeepsLocals c hl m0 st.data)
    (hfresh : ∀ b ∈ eb, b ∉ s2.blocks) (hks : s2.ks = s0.ks) (hes : s2.es = s0.es)
    {d0 : DataMem} (hE : ErrStaged c d0 760 P.ra P.rb st.data) {f : Nat → Option UInt8} {pc : Nat}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (htag : ∀ i < 4, f i = some 0) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (PutPostAt c k hl s0 L m0 P P.eo 7658 m1 s a v) st :=
  (exit_at hpl hwE hcE hon hpc hE hnew (tag0 hnew htag) (by decide) hpcI).mono
    fun _ ⟨hpc', hon', kl, hlift, herr⟩ ↦ .inr (.inl ⟨hpc', KeepsLocals.trans hkl (KeepsLocals.of_true kl),
      s2, eb, fl, hon', hlift hstep, herr.congr (put_tag hput), hfresh, hput, hks, hes⟩)

/-- **The error exit** from the error staged at `464(%rsp)` (`iSt`, then `iE`). -/
theorem err_472 (hpl : Placed ExecuteMem.code k) {P : PutCode} {SSt : SState}
    (hwSt : run code jt [P.iE] P.iSt putS0 = some [⟨[], SSt, .at P.iE⟩])
    (hcSt : copiesAt SSt.mem 0 760 95 472 = true ∧
      writesWithin SSt [(0, 760, 855)] = true ∧ frameFree true [] [(0, 760, 855)] = true ∧
      SSt.reg P.ra = some (.reg P.ra) ∧ SSt.reg P.rb = some (.reg P.rb) ∧
      SSt.reg .rsp = some (.ptr 0 8))
    {SE : SState} (hwE : run code jt [7658] P.iE putS0 = some [⟨[], SE, .at 7658⟩])
    (hcE : (∀ i < 8, findWrite 1 (0 + i) SE.mem = some (.reg P.ra, i)) ∧
      findWrite 1 8 SE.mem = some (.un .trunc .W8 (.reg P.rb), 0) ∧
      copiesAt SE.mem 1 9 95 760 = true ∧ writesWithin SE [(1, 0, 104)] = true ∧
      SE.reg .rsp = some (.ptr 0 8))
    {s0 s s2 : LS} {m0 m1 : MachineData} {a : Nat} {v : E} {fl : Fault}
    (hput : s.mem.put a v = .error fl) {eb : List Region} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + P.iSt)) (hon : On c s2 L st.data)
    (hstep : Step c s0 s2 eb m0 st.data) (hkl : KeepsLocals c hl m0 st.data)
    (hfresh : ∀ b ∈ eb, b ∉ s2.blocks) (hks : s2.ks = s0.ks) (hes : s2.es = s0.es)
    {d0 : DataMem} (hE : ErrStaged c d0 472 P.ra P.rb st.data) {f : Nat → Option UInt8} {pc : Nat}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (htag : ∀ i < 4, f i = some 0) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (PutPostAt c k hl s0 L m0 P P.eo 7658 m1 s a v) st :=
  (stage_at hpl hwSt hcSt hon hpc hE).bind fun _ ⟨hpc', hon', kl, hlift, hE'⟩ ↦
    err_760 hpl hwE hcE hput hpc' hon' (hlift hstep) (KeepsLocals.trans hkl (KeepsLocals.of_true kl)) hfresh
      hks hes hE' hnew htag hpcI

/-- **A leaf that staged the error in `E3/ErrExit`'s shape** (`stagedOkE`): as `staged_leaf`. -/
theorem staged_leafE {s : LS} {m m' : MachineData} (h : On c s L m) {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m [] [] ret) S m') {o : Nat} (hok : stagedOkE hl o S = true)
    (ho : o + 92 ≤ frameBytes) :
    On c s L m' ∧ KeepsLocals c hl m m' ∧
      (∀ {s0 : LS} {eb0 : List Region} {m0 : MachineData}, Step c s0 s eb0 m0 m →
        Step c s0 s eb0 m0 m') ∧ E3.ErrStagedE c m.dmem o m' := by
  simp only [stagedOkE, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hrax, hrcx⟩, hrdx⟩, hcp⟩, hww⟩, hff⟩, hrsp⟩ := hok
  have hwf : (c.env m [] [] ret).WFRo := h.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  obtain ⟨hon', kl, -⟩ := h.leaf hwf hm hrsp hww hff
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hww
  have hok' := h.spills_ok (ex := []) (ret := ret) hff
  exact ⟨hon', kl, fun hst ↦ hst.then_fixed h hk hs fun p hp ↦ c.frame_or_name (hok' p hp).1.1,
    E3.ErrStagedE.of_leaf h hm hrax hrcx hrdx hcp ho⟩

/-- **The error exit** from the error staged at `752(%rsp)` in `E3/ErrExit`'s shape (`8113`). -/
theorem err_760E (hpl : Placed ExecuteMem.code k) {P : PutCode} {s0 s s2 : LS} {m0 m1 : MachineData}
    {a : Nat} {v : E} {fl : Fault} (hput : s.mem.put a v = .error fl) {eb : List Region}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 8113)) (hon : On c s2 L st.data)
    (hstep : Step c s0 s2 eb m0 st.data) (hkl : KeepsLocals c hl m0 st.data)
    (hfresh : ∀ b ∈ eb, b ∉ s2.blocks) (hks : s2.ks = s0.ks) (hes : s2.es = s0.es)
    {d0 : DataMem} (hE : E3.ErrStagedE c d0 760 st.data) {f : Nat → Option UInt8} {pc : Nat}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (htag : ∀ i < 4, f i = some 0) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (PutPostAt c k hl s0 L m0 P P.eo 7658 m1 s a v) st :=
  (E3.exit_8113 hpl hon hpc hE hnew (tag0 hnew htag) (by decide) hpcI).mono
    fun _ ⟨hpc', hon', kl, hlift, herr⟩ ↦ .inr (.inl ⟨hpc', KeepsLocals.trans hkl (KeepsLocals.of_true kl),
      s2, eb, fl, hon', hlift hstep, herr.congr (put_tag hput), hfresh, hput, hks, hes⟩)

/-- **The error exit** from the error staged at `464(%rsp)` in `E3/ErrExit`'s shape (`8094`, then
`8113`). -/
theorem err_472E (hpl : Placed ExecuteMem.code k) {P : PutCode} {s0 s s2 : LS} {m0 m1 : MachineData}
    {a : Nat} {v : E} {fl : Fault} (hput : s.mem.put a v = .error fl) {eb : List Region}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 8094)) (hon : On c s2 L st.data)
    (hstep : Step c s0 s2 eb m0 st.data) (hkl : KeepsLocals c hl m0 st.data)
    (hfresh : ∀ b ∈ eb, b ∉ s2.blocks) (hks : s2.ks = s0.ks) (hes : s2.es = s0.es)
    {d0 : DataMem} (hE : E3.ErrStagedE c d0 472 st.data) {f : Nat → Option UInt8} {pc : Nat}
    (hnew : NewErrAt d0 (c.slot 144) f pc eb) (htag : ∀ i < 4, f i = some 0) (hpcI : c.PcIs pc) :
    Eventually (step1 Host.exe) (PutPostAt c k hl s0 L m0 P P.eo 7658 m1 s a v) st :=
  (E3.stage_8094 hpl hon hpc hE).bind fun _ ⟨hpc', hon', kl, hlift, hE'⟩ ↦
    err_760E (P := P) (m1 := m1) hpl hput hpc' hon' (hlift hstep)
      (KeepsLocals.trans hkl (KeepsLocals.of_true kl)) hfresh hks hes hE' hnew htag hpcI

end

end ProverX64V3Clmul.Execute.WalkMem.E2
