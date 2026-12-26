module

public import ProverAsm.Commit.X64.NotWritten
public import ProverAsm.Contract.Commit.MleEvalPar
import Mathlib.Tactic.Tauto

/-!
# `ood_sample`'s read-only regions keep their bytes over a whole call

As `ProverAsm.Contract.Commit.ReadOnly` for `commit_keeping`, for the two contracts of `ood_sample` whose read-only
regions may share bytes: `ood_sample` (`OodPre`) and `mle_eval_par` (`MleEvalParPre`). What a call may write in all its
threads is one set, fixed at its entry; `IN_TASK`'s byte is in it, for a dispatch sets it and clears it. So the bytes
are the entry's at every moment of the call, and at its return.
-/

namespace ProverAsm.Contract.Commit.ReadOnly

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.MleEvalPar
open LeanVM.Protocol.Compile

public section

/-- The read-only parts are some of all the parts. -/
private theorem mem_of_ro {α : Type} {x : α} {A B C D E F : List α} (h : x ∈ B ++ C ++ D ++ F) :
    x ∈ A ++ B ++ C ++ D ++ E ++ F := by
  simp only [List.mem_append] at h ⊢
  tauto

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {m : MachineData}

/-! ## `ood_sample` -/

/-- `OodPre`'s read-only regions. -/
abbrev oodRoL : List (BitVec 64 × Nat) :=
  tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- What `ood_sample` may write from its start `m`, in all its threads: code that dispatches, its arguments' regions,
`IN_TASK`'s byte and the frame's slots. -/
def OodMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (loc : OodLoc) (buf : BitVec 64)
    (cap0 n : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  DispatchMem S σ pool wp T sc m p ∨
    InRegions (loc.regions m buf cap0 n ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) p ∨ InRegions (loc.frame m) p

variable {loc : OodLoc} {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K}

/-- **`ood_sample` writes no byte of its read-only regions**, in any thread. -/
theorem ood_ro_not_written (h : OodPre rt S σ T pool wp cell sc loc sponge proof buf cap0 stack m)
    {t : BitVec 64 × Nat} (ht : t ∈ oodRoL) {p : BitVec 64} (hp : InRange t.1 t.2 p) :
    ¬ OodMem S σ pool wp T sc loc buf cap0 stack.length m p := by
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, hap, hsp, -, hro, hin,
    htl, -⟩ := h
  have hsafe : Mapped m.dmem t.1 t.2 ∧
      ∀ i < t.2, ¬ σ.own (t.1 + BitVec.ofNat 64 i) ∧ ¬ PoolMem pool wp T m.dmem (t.1 + BitVec.ofNat 64 i) := by
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact hro t (List.mem_append_left _ ht)
        · exact hin.1 t (List.mem_append_left _ ht)
      · exact hro t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hin.1 _ (List.mem_append_right _ (by simp [tlsIndexRegions]))
      · exact htl _ (by simp [tlsIndexRegions])
  have hfull : t ∈ loc.regions m buf cap0 stack.length ++ tableRegions oodTables ++
      vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] := mem_of_ro ht
  have hpm : ¬ PoolMem pool wp T m.dmem p := by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hR.entry (List.mem_append_right _ ht)).1.1 hp
    exact (hsafe.2 i hi).2
  obtain ⟨h1, h2⟩ := hR.not_written (sc := sc) hRt.1 ht hsafe.1 hp (fun h ↦ h.elim hpm fun ⟨hT, h⟩ ↦
    hF.2.2.2.2.1.not_late hT h ⟨t, List.mem_cons_of_mem _ (List.mem_append_left _ hfull), hp⟩) fun hs ↦
    hsp p hs ⟨t, List.mem_append_left _ hfull, hp⟩
  rintro (hw | hw | hw)
  · exact h1 hw
  · exact h2 hw
  · exact hap p hw ⟨t, hfull, hp⟩

/-- **In every memory that `ood_sample` may leave, at any moment, its read-only regions hold the start's bytes.** -/
theorem ood_ro_kept (h : OodPre rt S σ T pool wp cell sc loc sponge proof buf cap0 stack m) {d : DataMem}
    (hd : SameOutside m.dmem d (OodMem S σ pool wp T sc loc buf cap0 stack.length m)) {p : BitVec 64}
    (hp : InRegions oodRoL p) : d.get? p = m.dmem.get? p :=
  let ⟨_, ht, hin⟩ := hp
  hd p (ood_ro_not_written h ht hin)

/-- **At `ood_sample`'s end** its read-only regions hold the start's bytes. -/
theorem ood_ro_post {m' : MachineData} (h : OodPre rt S σ T pool wp cell sc loc sponge proof buf cap0 stack m)
    (hq : OodPost rt S σ T pool wp cell sc loc sponge proof buf cap0 stack m m') {p : BitVec 64}
    (hp : InRegions oodRoL p) : m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨_, _, _, _, _, -, -, -, -, hs, -⟩ := hq
  refine ood_ro_kept h (fun q hout ↦ hs q fun hw ↦ hout ?_) hp
  rcases hw with hw | ⟨r, hr, hw⟩ | hw
  · exact .inl hw
  · refine .inr (.inl ⟨r, List.mem_append_left _ ?_, hw⟩)
    simp only [OodLoc.regions, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    exact hr.imp_right (Or.imp_right .inr)
  · exact .inr (.inr hw)

/-! ## `mle_eval_par` -/

/-- `MleEvalParPre`'s read-only regions. -/
abbrev mleEvalParRoL : List (BitVec 64 × Nat) :=
  tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]

/-- What `mle_eval_par` may write from its entry `m`, in all its threads: code that dispatches, the result and
`IN_TASK`'s byte. -/
def MleEvalParMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m : MachineData)
    (p : BitVec 64) : Prop :=
  DispatchMem S σ pool wp T sc m p ∨
    InRegions [(reg m .rdi, 24), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] p

variable {table : List K} {point : List E}

/-- **`mle_eval_par` writes no byte of its read-only regions**, in any thread. -/
theorem mleEvalPar_ro_not_written (h : MleEvalParPre rt S σ T pool wp cell sc table point m) {t : BitVec 64 × Nat}
    (ht : t ∈ mleEvalParRoL) {p : BitVec 64} (hp : InRange t.1 t.2 p) : ¬ MleEvalParMem S σ pool wp T sc m p := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, -, -, hro, hR, hsp, -, hsa, -⟩ := h
  have hsafe := hro t (List.mem_append_left _ ht)
  have hpm : ¬ PoolMem pool wp T m.dmem p := by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hR.entry (List.mem_append_right _ ht)).1.1 hp
    exact (hsafe.2 i hi).2
  obtain ⟨h1, h2⟩ := hR.not_written (sc := sc) hRt.1 ht hsafe.1 hp (fun h ↦ h.elim hpm fun ⟨hT, h⟩ ↦
    hsa.not_late hT h ⟨t, List.mem_append_right _ ht, hp⟩) fun hs ↦
    hsp p hs ⟨t, List.mem_append_right _ ht, hp⟩
  rintro (hw | ⟨r, hr, hw⟩)
  · exact h1 hw
  · refine h2 ⟨r, ?_, hw⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ hr

/-- **In every memory that `mle_eval_par` may leave, at any moment, its read-only regions hold the entry's bytes.** -/
theorem mleEvalPar_ro_kept (h : MleEvalParPre rt S σ T pool wp cell sc table point m) {d : DataMem}
    (hd : SameOutside m.dmem d (MleEvalParMem S σ pool wp T sc m)) {p : BitVec 64} (hp : InRegions mleEvalParRoL p) :
    d.get? p = m.dmem.get? p :=
  let ⟨_, ht, hin⟩ := hp
  hd p (mleEvalPar_ro_not_written h ht hin)

end

#guard_axioms ood_ro_post
#guard_axioms mleEvalPar_ro_kept

end ProverAsm.Contract.Commit.ReadOnly
