module

public import ProverX64V3Clmul.Runtime.Ghost.OnceStep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.QuietKit
import Elf.X64.Sym.AccFrame
import ProverAsm.Heavy

/-!
# A claim's ghost run that uses a shared `Once` cell, as a `RunCfg` (x86-64)

`onceCfg O F`: the run under `OnceStep`. The claim reads its own bytes, the shared blocks and its live blocks, and the cell's bytes where the ghost memory's word is COMPLETE. The blocks
`F` that all claims share, and a published value's, are live, and the claim may only read them (`Frozen`). The job's bytes `O.Z` are not the ghost runtime's, but the claim
has no right to them (`ModeOk.other`). `once_ok`, `once_full`: it is a run that a function's proof may
take.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- The blocks that a claim may only read in the ghost memory `d`. -/
def OnceCell.Froze (O : OnceCell) (F : List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) : Prop :=
  InWords F q ∨ WordAt d O.a 4 0 ∧ InWords (O.H d) q

/-- **A claim's ghost run that uses the cell `O`** (see the module's docstring). -/
def onceCfg [Host] (O : OnceCell) (F : List (BitVec 64 × Nat)) (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m : MachineData) : RunCfg where
  tr := OnceStep O F rt S tb R W m
  rt := ghostRt rt S tb R W O.B m
  Rd := fun d q ↦ GRd S R W m d q ∨ InWords F q ∨ WordAt d O.a 4 0 ∧ O.A q
  Wr := fun d q ↦ ¬ InHole q ∧ (W q ∨ scratchRet m S q ∨ Marked d q ∧ ¬ O.Froze F d q)
  RB := fun q ↦ R q ∨ W q ∨ InWords F q
  WB := W
  Stk := scratchRet m S
  Stp := AtAllocFailure
  Frozen := O.Froze F

end

public section

section
variable [Kraken.Labels] {O : OnceCell} {F : List (BitVec 64 × Nat)} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData} {md : OnceMode}
  {d : DataMem}

/-- In each mode, the blocks that the claim may only read. -/
theorem ModeOk.froze (h : ModeOk O F S tb R W m md d) {q : BitVec 64} : O.Froze F d q ↔ InWords (md.blocks F) q := by
  have hm := h.mode
  cases md with
  | closed => exact ⟨fun h' ↦ h'.elim id fun h' ↦ absurd h'.1 hm, .inl⟩
  | run o => exact nomatch h.open_
  | seen hs =>
    obtain ⟨h1, h2, -⟩ := hm
    rw [OnceMode.blocks, inWords_append, OnceCell.Froze, h2]
    exact or_congr .rfl (and_iff_right h1)

theorem ModeOk.rd (h : ModeOk O F S tb R W m md d) {q : BitVec 64} (hq : GRd S R W m d q ∨ InWords F q ∨ WordAt d O.a 4 0 ∧ O.A q) :
    GRd S (O.Rg md R) (O.Wr md W) m d q := by
  have hm := h.mode
  rcases hq with hq | hq | ⟨h1, h2⟩
  · exact hq.imp_left fun h ↦ h.imp .inl (Or.imp_left .inl)
  · obtain ⟨σ, hi, -, bs, hp⟩ := h.live
    have hl : ∀ q, InWords (md.blocks F) q → InWords σ.live q := fun q hq ↦ (inWords_append.mpr (.inr hq)).perm hp.symm
    refine .inr (hi.marked.mpr (hl q ?_))
    cases md with
    | seen hs => exact inWords_append.mpr (.inl hq)
    | _ => exact hq
  · cases md with
    | closed => exact absurd h1 hm
    | run o => exact absurd h1 hm
    | seen hs => exact .inl (.inl (.inr h2))

/-- **A claim has no right to the job's bytes `O.Z`**: in the ghost memory of its run, whose shared blocks are live, such a byte that is not among the claim's own is neither
read nor written, and it is in no block. The step rules (`Ok.run`) take these two sets, so a run that touches the byte has no step. -/
theorem ModeOk.other (h : ModeOk O F S tb R W m md d) {q : BitVec 64} (hq : O.Z q) (hA : ¬ O.A q) (hn : ¬ AllocRd S R W m [] q) :
    ¬ (GRd S R W m d q ∨ InWords F q ∨ WordAt d O.a 4 0 ∧ O.A q) ∧ ¬ (¬ InHole q ∧ (W q ∨ scratchRet m S q ∨ Marked d q ∧ ¬ O.Froze F d q)) := by
  obtain ⟨σ, hi, -, bs, hp⟩ := h.live
  have hl : ¬ InWords σ.live q := hi.base q (.inr (.inr (.inr hq)))
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ((h' | h') | h' | h')
    · exact hn h'
    · exact hl (hi.marked.mp h')
    · refine hl (InWords.perm hp.symm (inWords_append.mpr (.inr ?_)))
      cases md with
      | seen hs => exact inWords_append.mpr (.inl h')
      | _ => exact h'
    · exact hA h'.2
  · rcases hw.2 with h' | h' | h'
    · exact hn (.inr (.inl h'))
    · exact hn (.inr (.inr (.inl h')))
    · exact hl (hi.marked.mp h'.1)

/-- **Nor has it in the machine**: the bytes that its confined walk (`OnceGo`) may read or write with the blocks `bs`, in the mode `md`, have none of them. `hoff` is what
each end of a segment gives (`OnceCell.Off`, `SeenOk.other`). -/
theorem _root_.ProverAsm.Runtime.OnceCell.no_other {bs : List (BitVec 64 × Nat)} {q : BitVec 64} (hq : O.Z q) (hA : ¬ O.A q) (hn : ¬ AllocRd S R W m [] q)
    (hoff : O.Off bs) (hs : ∀ hs, md = .seen hs → ¬ InWords hs q) :
    ¬ AllocRd S (O.Rd md R) (O.Wr md W) m bs q ∧ ¬ AllocWr S (O.Wr md W) m bs q := by
  have hw : ¬ O.Wr md W q := fun h ↦ h.elim (fun h ↦ hn (.inr (.inl h))) fun h ↦ hA (.inr h.2)
  have hst : ¬ scratchRet m S q := fun h ↦ hn (.inr (.inr (.inl h)))
  have hb : ¬ InWords bs q := fun h ↦ hoff q h (.inr hq)
  refine ⟨?_, fun h ↦ h.elim hw fun h ↦ h.elim hst hb⟩
  rintro (h | h | h | h | h)
  · refine h.elim (fun h ↦ hn (.inl h)) fun h ↦ ?_
    cases md with
    | closed => exact h
    | run o => exact hA (.inr h)
    | seen hs' => exact h.elim (fun h ↦ hA (.inl h)) fun h ↦ h.elim (fun h ↦ hA (.inr h)) (hs _ rfl)
  · exact hw h
  · exact hst h
  · exact hn (.inr (.inr (.inr (.inl h))))
  · exact hb h

theorem ModeOk.wr (h : ModeOk O F S tb R W m md d) {q : BitVec 64} (hq : ¬ InHole q ∧ (W q ∨ scratchRet m S q ∨ Marked d q ∧ ¬ O.Froze F d q)) :
    GWr S (O.Wr md W) (md.blocks F) m d q :=
  ⟨hq.1, hq.2.imp .inl (Or.imp_right (And.imp_right (mt h.froze.mpr)))⟩

/-- **A memory that differs only where the claim may write is in the same mode**, and the claim may use the same bytes there. -/
theorem ModeOk.keep (hO : O.Ok S R W m) (h : ModeOk O F S tb R W m md d) {d' : DataMem}
    (hd : ∀ q, ¬ (¬ InHole q ∧ (W q ∨ scratchRet m S q ∨ Marked d q ∧ ¬ O.Froze F d q)) → d'.get? q = d.get? q) :
    ModeOk O F S tb R W m md d' ∧ (∀ q, Marked d' q ↔ Marked d q) ∧ ∀ q, O.Froze F d' q ↔ O.Froze F d q := by
  obtain ⟨σ, hi, hg, bs, hp⟩ := h.live
  have hl : ∀ q, InWords (md.blocks F) q → InWords σ.live q := fun q hq ↦ (inWords_append.mpr (.inr hq)).perm hp.symm
  have base : ∀ q, GBase S R W O.B m q → ¬ W q → ¬ scratchRet m S q → d'.get? q = d.get? q := fun q hb h1 h2 ↦ hd q fun hw ↦ by
    rcases hw.2 with hw | hw | hw
    · exact h1 hw
    · exact h2 hw
    · exact hi.base q hb (hi.marked.mp hw.1)
  have cell : ∀ q, O.A q → d'.get? q = d.get? q := fun q hq ↦ base q (.inr (.inr (.inl hq))) (fun h' ↦ hO.off q (.inr (.inl h')) hq)
    fun h' ↦ hO.off q (.inr (.inr (.inl h'))) hq
  have mode : O.ModeAt md d' := OnceCell.modeAt_congr hO.read h.mode fun q hq ↦ by
    cases md with
    | closed => exact cell q (.inl hq)
    | run o => exact cell q (.inl hq)
    | seen hs =>
      rcases hq with hq | hq | hq
      · exact cell q (.inl hq)
      · exact cell q (.inr hq)
      · have hb : InWords (OnceMode.blocks F (.seen hs)) q := inWords_append.mpr (.inr hq)
        refine hd q fun hw ↦ ?_
        rcases hw.2 with hw | hw | hw
        · exact hi.base q (.inl (.inr (.inl hw))) (hl q hb)
        · exact hi.base q (.inl (.inr (.inr (.inl hw)))) (hl q hb)
        · exact hw.2 (h.froze.mpr hb)
  have own : ∀ q, σ.own q → d'.get? q = d.get? q := fun q ho ↦ hd q fun hw ↦ by
    obtain ⟨h1, h2⟩ := (hi.own q).mp ho
    rcases hw.2 with hw | hw | hw
    · exact h1 (.inl (.inr (.inl hw)))
    · exact h1 (.inl (.inr (.inr (.inl hw))))
    · exact h2 (hi.marked.mp hw.1)
  have hi' : GInv S tb R W O.B m σ d' := ⟨hi.own, hi.hole, hi.base, fun q hq ↦ (own q (hi.hole q hq)).trans (hi.marks q hq), fun q hq ↦ own q hq ▸ hi.full q hq,
    hi.tls, hi.thr⟩
  have h' : ModeOk O F S tb R W m md d' := ⟨h.open_, mode, σ, hi', hg, bs, hp⟩
  exact ⟨h', fun q ↦ hi'.marked.trans hi.marked.symm, fun q ↦ h'.froze.trans h.froze.symm⟩

end

section
variable [Host] {O : OnceCell} {F : List (BitVec 64 × Nat)} {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

/-- One step of the claim in the mode that the ghost memory tells. -/
theorem OnceStep.one {g : MachineState} {Q : MachineState → Prop}
    (h : ∀ md, ModeOk O F S tb R W m md g.data.dmem → ClaimStep rt S tb (O.Rg md R) (O.Wr md W) (O.Held md) (md.blocks F) m g Q) :
    Eventually (OnceStep O F rt S tb R W m) Q g := by
  by_cases h' : ∃ md, ModeOk O F S tb R W m md g.data.dmem
  · obtain ⟨md, h'⟩ := h'
    exact .step _ Q (.own h'.open_ h'.mode (h md h')) fun _ h ↦ .done _ h
  · exact .step _ Q (.never fun md h ↦ h' ⟨md, h⟩) fun _ h ↦ .done _ h

private theorem once_steps (hO : O.Ok S R W m) {s : MachineState} {P : MachineState → Prop}
    (h : Eventually (step1Acc ((onceCfg O F rt S tb R W m).Rd s.data.dmem) ((onceCfg O F rt S tb R W m).Wr s.data.dmem) Host.exe) P s) :
    Eventually (OnceStep O F rt S tb R W m) P s := by
  have key : ∀ md d₀ s, ModeOk O F S tb R W m md d₀ →
      Eventually (step1Acc ((onceCfg O F rt S tb R W m).Rd d₀) ((onceCfg O F rt S tb R W m).Wr d₀) Host.exe) P s →
      (∀ q, ¬ (onceCfg O F rt S tb R W m).Wr d₀ q → s.data.dmem.get? q = d₀.get? q) → Eventually (OnceStep O F rt S tb R W m) P s := by
    intro md d₀ s hm h
    induction h with
    | done s hq => exact fun _ ↦ .done _ hq
    | step s mid hs _ ih =>
      intro hd
      obtain ⟨h1, h2, h3⟩ := hm.keep hO hd
      refine .step _ (fun s' ↦ mid s' ∧ ∀ q, ¬ (onceCfg O F rt S tb R W m).Wr d₀ q → s'.data.dmem.get? q = d₀.get? q) (.own h1.open_ h1.mode (ghost_lift ?_))
        fun s' h' ↦ ih s' h'.1 h'.2
      refine step1Acc_iff.mpr (allIn_mono (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun s' h' ↦ ⟨h'.1, fun q hq ↦ (h'.2 q hq).trans (hd q hq)⟩) _
        (step1Acc_iff.mp (step1Acc_frame hs)))
      · refine h1.rd (hq.imp (Or.imp_right (h2 q).mpr) (Or.imp_right fun hq ↦ ⟨?_, hq.2⟩))
        refine Classical.byContradiction fun hn ↦ ?_
        have := O.mode_eq (md' := .closed) h1.mode hn h1.open_ rfl
        subst this
        exact hm.mode hq.1
      · exact h1.wr ⟨hq.1, hq.2.imp_right (Or.imp_right (And.imp (h2 q).mpr (mt (h3 q).mp)))⟩
  by_cases h' : ∃ md, ModeOk O F S tb R W m md s.data.dmem
  · obtain ⟨md, h'⟩ := h'
    exact key md _ s h' h fun _ _ ↦ rfl
  · exact .step _ P (.never fun md h ↦ h' ⟨md, h⟩) fun _ h ↦ .done _ h

/-- **A claim's ghost run that uses the cell is a run that a function's proof may take**, its bytes off the hole. -/
theorem once_ok (hO : O.Ok S R W m) (hh : ∀ q, GBase S R W O.B m q → ¬ InHole q) : (onceCfg O F rt S tb R W m).Ok where
  stop _ h _ := h
  run _ _ h := once_steps hO h
  own _ q h := by
    rcases h with h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr (.inl h)))
    · exact .inr (.inl h)
  ownW _ q h := ⟨hh q (.inl (.inr (.inl h))), .inl h⟩
  stk _ q h := ⟨.inl (.inl (.inr (.inr (.inl h)))), hh q (.inl (.inr (.inr (.inl h)))), .inr (.inl h)⟩
  live σ d hi _ q hq := by
    have h : GInv S tb R W O.B m σ d := hi
    exact ⟨.inl (.inr (h.marked.mpr hq)), fun hf ↦ ⟨fun hq' ↦ ((h.own q).mp (h.hole q hq')).2 hq, .inr (.inr ⟨h.marked.mpr hq, hf⟩)⟩⟩
  got _ l hl hne q hq := .inl (.inl (.inr (.inr (.inr (.inl ⟨l, hl, hne, hq⟩)))))
  malloc S' hS σ m₁ h := OnceStep.one fun md _ ↦ .inr (.malloc (σ := σ) hS h.2 rfl (by rw [OnceCell.ghostRt_mode]; exact h.1)
    (by rw [OnceCell.ghostRt_mode]; exact fun _ h ↦ h))
  calloc S' hS σ m₁ h := OnceStep.one fun md _ ↦ .inr (.calloc (σ := σ) hS h.2 rfl (by rw [OnceCell.ghostRt_mode]; exact h.1)
    (by rw [OnceCell.ghostRt_mode]; exact fun _ h ↦ h))
  realloc S' hS σ n0 m₁ h := OnceStep.one fun md hm ↦ .inr (.realloc (σ := σ) (n0 := n0) hS h.2 rfl
    (by rw [OnceCell.ghostRt_mode]; exact ⟨h.1.1, h.1.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1⟩) (notH hm h.1.1 h.1.2.1 h.1.2.2.2.2.2)
    (by rw [OnceCell.ghostRt_mode]; exact fun _ h ↦ h))
  free S' hS σ n m₁ h := OnceStep.one fun md hm ↦ .inr (.free (σ := σ) (n := n) hS h.2 rfl
    (by rw [OnceCell.ghostRt_mode]; exact ⟨h.1.1, h.1.2.1, h.1.2.2.2.1⟩) (notH hm h.1.1 h.1.2.1 h.1.2.2.2.2)
    (by rw [OnceCell.ghostRt_mode]; exact fun _ h ↦ h))
  memcpy S' hS m₁ h := OnceStep.one fun md hm ↦ .inl (.inr (.inl ⟨S', hS, rfl, h.1.1.1, h.1.1.2.1, .loose h.1.1.2.2.call,
    fun q hq ↦ hm.rd (hq.elim (h.1.2.1 q) fun hq ↦ stk_rd (h.2 q hq)), fun q hq ↦ hm.wr (hq.elim (h.1.2.2 q) fun hq ↦
      stk_wr hh (h.2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)))), fun _ h ↦ h⟩))
  memmove S' hS m₁ h := OnceStep.one fun md hm ↦ .inl (.inr (.inr (.inl ⟨S', hS, rfl, h.1.1.1, .loose h.1.1.2.call,
    fun q hq ↦ hm.rd (hq.elim (h.1.2.1 q) fun hq ↦ stk_rd (h.2 q hq)), fun q hq ↦ hm.wr (hq.elim (h.1.2.2 q) fun hq ↦
      stk_wr hh (h.2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)))), fun _ h ↦ h⟩)))
  memset S' hS m₁ h := OnceStep.one fun md hm ↦ .inl (.inr (.inr (.inr (.inl ⟨S', hS, rfl, h.1.1.1, h.1.1.2.1, .loose h.1.1.2.2.call,
    fun q hq ↦ hm.rd (stk_rd (h.2 q hq)), fun q hq ↦ hm.wr (hq.elim (h.1.2 q) fun hq ↦
      stk_wr hh (h.2 q (Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)))), fun _ h ↦ h⟩))))
where
  notH {S' : Nat} {σ : RtState} {m₁ : MachineData} {b : BitVec 64 × Nat} {md : OnceMode} (hm : ModeOk O F S tb R W m md m₁.dmem)
      (hp : RtPre (ghostRt rt S tb R W O.B m) S' σ m₁) (hb : b ∈ σ.live) (hf : ∀ q, InRange b.1 b.2 q → ¬ O.Froze F m₁.dmem q) : b ∉ md.blocks F := fun h ↦
    have hs : InRange b.1 b.2 b.1 := by unfold InRange; rw [BitVec.sub_self]; exact (hp.2.2.1.2.2 b hb).2.2.2.2.1
    hf b.1 hs (hm.froze.mpr ⟨b, h, hs⟩)
  stk_rd {d : DataMem} {q : BitVec 64} (h : scratchRet m S q) : GRd S R W m d q ∨ InWords F q ∨ WordAt d O.a 4 0 ∧ O.A q := .inl (.inl (.inr (.inr (.inl h))))
  stk_wr {d : DataMem} {q : BitVec 64} (hh : ∀ q, GBase S R W O.B m q → ¬ InHole q) (h : scratchRet m S q) :
      ¬ InHole q ∧ (W q ∨ scratchRet m S q ∨ Marked d q ∧ ¬ O.Froze F d q) := ⟨hh q (.inl (.inr (.inr (.inl h)))), .inr (.inl h)⟩

/-- **No call takes a byte of the ghost memory away** (`GInv.kept`). -/
theorem once_full : (onceCfg O F rt S tb R W m).Full where
  kept h h' hl' hG hk := GInv.kept h h' hl' hG hk

end

end

#guard_axioms once_ok

end ProverAsm.Runtime
