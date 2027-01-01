module

public import ProverAsm.Runtime.X64.Fmt.Spec
public import ProverX64V3Clmul.Execute.ErrNew.Kit
public import ProverX64V3Clmul.Execute.FormatOf
import ProverAsm.Runtime.RunKept
import Elf.X64.Sym.AccFrame
import ProverAsm.Heavy

/-!
# `format_inner` under a run, from the pinned code (x86-64)

`formatInner_specV` proves `format_inner` under any step relation that takes the steps in a view, which is fixed at the entry. What a run
`E` lets its steps use depends on the memory: the runtime's state gives the live blocks, and a shared block may become frozen. So the relation
here, `Run`, is `E`'s with an invariant, `Good`: memory differs from the entry's only where the call may write, and it holds some state of
the runtime that owns no more than the runtime owned or could take at the entry and keeps the entry's live blocks. Under `Good` each step in the view is a step of `E`, and
the library's functions have `E`'s contracts.

- `formatInner_E`: `FormatInnerFn`; `siteFormat_E`: `ErrNew.SiteFormatFn`.
-/

namespace ProverX64V3Clmul.Execute.FormatRun

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.Fmt
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Runtime (LiveApart.of_kept)
open ProverAsm.Bus.X64.LayoutTables (rtPre_stack_ok)

set_option Elab.async false

@[expose] public section

variable [Host]

/-- What the functions' own steps write: the call's stack with its return address, and the result. -/
def Own1 (S : Nat) (m0 : MachineData) (q : BitVec 64) : Prop := scratchRet m0 S q ∨ InRange (reg m0 .rdi) 24 q

/-- The runtime's memory at the entry, and what was no data memory then. -/
def Lib (σ0 : RtState) (m0 : MachineData) (q : BitVec 64) : Prop := σ0.own q ∨ Unm m0 q

/-- **A memory along the call.** -/
structure Good (E : RunCfg) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : DataMem) : Prop where
  same : SameOutside m0.dmem d fun q ↦ Lib σ0 m0 q ∨ Own1 S m0 q
  kept : ∀ q, Own1 S m0 q → (d.get? q).isSome
  rt : ∃ σ, E.rt.Inv σ d ∧ LiveApart σ d ∧ (∀ q, σ.own q → Lib σ0 m0 q) ∧ ∀ b ∈ σ0.live, b ∈ σ.live

/-- **The run `E` with the invariant.** -/
def Run (E : RunCfg) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Steps := fun s P ↦
  Good E S σ0 m0 s.data.dmem → Eventually E.tr (fun s' ↦ Good E S σ0 m0 s'.data.dmem ∧ P s') s

/-- The call's bytes at the entry: its stack and its result are data memory and none of the runtime's. -/
structure At (E : RunCfg) (S : Nat) (σ0 : RtState) (ps : List FmtPiece) (xs : List FmtArg) (m0 : MachineData) : Prop where
  ok : E.Ok
  acc : FmtIn E S σ0 ps xs m0
  mapped : ∀ q, Own1 S m0 q → (m0.dmem.get? q).isSome
  apart : ∀ q, Lib σ0 m0 q → ¬Own1 S m0 q

/-- **The call's view.** -/
@[reducible] def At.view {E : RunCfg} {S : Nat} {σ0 : RtState} {ps : List FmtPiece} {xs : List FmtArg} {m0 : MachineData}
    (h : At E S σ0 ps xs m0) : View where
  rd := RdLive E σ0
  wr := Own1 S m0
  stk := scratchRet m0 S
  fr := Lib σ0 m0
  wr_rd q hq := .inl fun d ↦ hq.elim (fun hq ↦ (h.ok.stk d q (h.acc.stk q hq)).1) fun hq ↦ (h.acc.out d q hq).1
  stk_wr _ hq := .inl hq
  got l hl hn _ hi := .inl fun d ↦ h.ok.got d l hl hn _ (inRange_add hi)

end

public section

variable [Host] {E : RunCfg} {S S1 : Nat} {σ0 σ σ' : RtState} {ps : List FmtPiece} {xs : List FmtArg} {m0 m m' : MachineData} {d d' : DataMem}

omit [Host] in
/-- **From the run with the invariant to the run.** -/
theorem Run.out {P : MachineState → Prop} {s : MachineState} (h : Eventually (Run E S σ0 m0) P s) :
    Good E S σ0 m0 s.data.dmem → Eventually E.tr P s := by
  induction h with
  | done s h => exact fun _ ↦ .done _ h
  | step s mid h _ ih => exact fun hg ↦ Eventually.bindR (h hg) fun s' ⟨hg', hm⟩ ↦ ih s' hm hg'

/-- **A byte of the view is the run's to read.** -/
theorem Good.rd (hA : At E S σ0 ps xs m0) (hg : Good E S σ0 m0 d) {q : BitVec 64} (h : RdLive E σ0 q) : E.Rd d q := by
  obtain ⟨σ, h1, h2, -, h4⟩ := hg.rt
  exact h.elim (fun h ↦ h d) fun ⟨b, hb, hq⟩ ↦ (hA.ok.live σ d h1 h2 q ⟨b, h4 b hb, hq⟩).1

omit [Host] in
/-- What is no data memory now was none at the entry, or was the runtime's. -/
theorem Good.lib_of_none (hg : Good E S σ0 m0 d) {q : BitVec 64} (h : (d.get? q).isNone) : Lib σ0 m0 q := by
  refine Classical.byContradiction fun hl ↦ ?_
  by_cases ho : Own1 S m0 q
  · have := hg.kept q ho
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · have e := hg.same q fun h ↦ h.elim hl ho
    exact hl (.inr (show (m0.dmem.get? q).isNone by rw [← e]; exact h))

/-- **After the functions' own writes.** -/
theorem Good.write (hA : At E S σ0 ps xs m0) (hg : Good E S σ0 m0 d) (hs : SameOutside d d' (Own1 S m0)) (hk : Kept d d') :
    Good E S σ0 m0 d' := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := hg.rt
  exact ⟨(hg.same.trans hs).mono fun q h ↦ h.elim id .inr, fun q h ↦ hk q (hg.kept q h),
    σ, E.rt.inv_frame σ _ _ h1 fun q hq ↦ hs q (hA.apart q (h3 q hq)), LiveApart.of_kept h2 hk, h3, h4⟩

/-- **After a call of the allocator** that the call gives, or that may release, only the runtime's bytes. -/
theorem Good.call (hA : At E S σ0 ps xs m0) (hg : Good E S σ0 m0 m.dmem) (hs : StackOk m S1) (hst : ∀ q, scratchRet m S1 q → scratchRet m0 S q)
    (hown : ∀ q, σ.own q → Lib σ0 m0 q) {G Rel : BitVec 64 → Prop} (hG : ∀ q, G q → Lib σ0 m0 q) (hR : ∀ q, Rel q → Lib σ0 m0 q)
    (h : RtPostRel E.rt S1 σ σ' G Rel m m') (hl : ∀ b ∈ σ0.live, b ∈ σ'.live) : Good E S σ0 m0 m'.dmem := by
  refine ⟨(hg.same.trans h.2.2.2.1).mono fun q hq ↦ ?_, fun q hq ↦ h.1.2 q (fun hq' ↦ ?_) (hg.kept q hq), σ', h.2.1, h.2.2.1, fun q hq ↦ ?_, hl⟩
  · rcases hq with hq | hq | hq | hq | hq
    · exact hq
    · exact .inl (hown q hq)
    · exact .inr (.inl (hst q (scratch_ret hs hq)))
    · exact .inl (hG q hq)
    · exact .inl (hg.lib_of_none hq)
  · exact hA.apart q (hq'.elim (hown q) (hR q)) hq
  · rcases h.2.2.2.2.1 q hq with hq | hq | hq
    · exact hown q hq
    · exact hg.lib_of_none hq
    · exact hG q hq

/-- **No byte that the call may write is frozen.** -/
theorem Good.thaw (hA : At E S σ0 ps xs m0) (hg : Good E S σ0 m0 d) {q : BitVec 64} (hq : Lib σ0 m0 q) : ¬E.Frozen d q := by
  refine hA.acc.thaw d (hg.same.mono fun p hp ↦ ?_) q ?_
  · rcases hp with (hp | hp) | hp | hp
    · exact .inl hp
    · exact .inr (.inr (.inr hp))
    · exact .inr (.inr (.inl (.inr hp)))
    · exact .inr (.inr (.inl (.inl hp)))
  · exact hq.elim .inl fun hq ↦ .inr (.inr (.inr hq))

/-- **The run with the invariant takes the steps in the view.** -/
theorem At.takes (hA : At E S σ0 ps xs m0) : @TakesV _ hA.view (Run E S σ0 m0) :=
  letI := hA.view
  ⟨fun _ _ h hg ↦ by
    have hk := step1_kept (R := _root_.step1 Host.exe) (Kraken.Effects.AllAcc.all h)
    have h2 := step1Acc_iff.mpr (allIn_and (step1Acc_iff.mp (step1Acc_frame h)) hk)
    refine hA.ok.run _ _ (.step _ _ (Kraken.Effects.AllAcc.mono (fun _ ↦ hg.rd hA) (fun q hq ↦ ?_) h2) fun s' ⟨⟨hp, hs⟩, hk⟩ ↦
      .done _ ⟨hg.write hA hs hk, hp⟩)
    exact hq.elim (fun hq ↦ (hA.ok.stk _ q (hA.acc.stk q hq)).2) fun hq ↦ (hA.acc.out _ q hq).2⟩

/-- **A contract of the run is one of the run with the invariant**, which its precondition may use and its return keeps. -/
theorem lib_spec {l : Label} {P P' : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : SpecR E.tr (Kraken.label! l) P Q)
    (hP : ∀ m, P' m → Good E S σ0 m0 m.dmem → P m) (hQ : ∀ m m', P' m → Q m m' → Good E S σ0 m0 m.dmem → Good E S σ0 m0 m'.dmem) :
    SpecR (Run E S σ0 m0) (Kraken.label! l) P' Q := fun m hm ↦
  .step _ (fun s ↦ s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data)
    (fun hg ↦ (h m (hP m hm hg)).monoR fun s hs ↦ ⟨hQ m s.data hm hs.2.2 hg, hs⟩) fun _ hs ↦ .done _ hs

/-- **The library under the run with the invariant.** -/
theorem At.lib (hA : At E S σ0 ps xs m0) : @LibV _ hA.view (Run E S σ0 m0) E.rt E.rt.budget σ0.live :=
  letI := hA.view
  { malloc := fun σ ↦ lib_spec (hA.ok.malloc _ (Nat.le_refl _) σ) (fun m h _ ↦ ⟨h.1, fun q hq ↦ hA.acc.stk q (h.2.2.1 q hq)⟩)
      fun m m' h hq hg ↦ by
        obtain ⟨⟨σ', hpost, hc, -⟩, -⟩ := hq
        refine hg.call hA h.1.1.1 h.2.2.1 h.2.2.2 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hpost fun b hb ↦ ?_
        rw [← h.2.1] at hb
        rcases hc with ⟨-, hc⟩ | ⟨-, -, -, hc⟩ <;> rw [hc]
        · exact hb
        · exact List.mem_cons_of_mem _ hb
    realloc := fun σ n0 ↦ lib_spec (hA.ok.realloc _ (Nat.le_refl _) σ n0)
      (fun m ⟨⟨h1, h2, _, _, h5, h6, h7⟩, _, h9, _, h11⟩ hg ↦
        ⟨⟨h1, h2, h5, h6, h7, fun q hq ↦ hg.thaw hA (h11 q hq)⟩, fun q hq ↦ hA.acc.stk q (h9 q hq)⟩)
      fun m m' ⟨h1, h8, h9, h10, h11⟩ hq hg ↦ by
        obtain ⟨⟨σ', hq, -⟩, -⟩ := hq
        rcases hq with ⟨-, hpost, hl⟩ | ⟨-, hpost, -, -, -, hl⟩
        · exact hg.call hA h1.1.1 h9 h10 (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hpost fun b hb ↦ by
            rw [hl, h8]
            exact List.mem_cons_of_mem _ hb
        · exact hg.call hA h1.1.1 h9 h10 h11 h11 hpost fun b hb ↦ by
            rw [hl, h8, List.erase_cons_head]
            exact List.mem_cons_of_mem _ hb
    memcpy := lib_spec (hA.ok.memcpy _ (Nat.le_refl _))
      (fun m ⟨h1, h2, h3, σ, p, n, hi, hl, he, _, hf, hd⟩ hg ↦ ⟨⟨h1, fun q hq ↦ hg.rd hA (h3 q hq), fun q hq ↦
        (hA.ok.live σ _ hi hl q ⟨(p, n), by rw [he]; exact List.mem_cons_self, hd q hq⟩).2 (hg.thaw hA (hf q (hd q hq)))⟩,
          fun q hq ↦ hA.acc.stk q (h2 q hq)⟩)
      fun m m' ⟨h1, h2, _, σ, p, n, hi, hl, he, ho, hf, hd⟩ ⟨⟨⟨d, hq, hs⟩, hk⟩, _⟩ hg ↦ by
        have hso : SameOutside m.dmem m'.dmem fun q ↦ InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m E.rt.budget q := fun q hn ↦
          (hs q fun h ↦ hn (.inr h)).trans (hq.2.2.1 q fun h ↦ hn (.inl h))
        have hscr : ∀ q, scratch m E.rt.budget q → Own1 S m0 q := fun q h ↦ .inl (h2 q (scratch_ret h1.2.1 h))
        refine ⟨(hg.same.trans hso).mono fun q h ↦ h.elim id fun h ↦ h.elim (fun h ↦ .inl (hf q (hd q h))) fun h ↦ .inr (hscr q h),
          fun q h ↦ hk q (hg.kept q h), σ, E.rt.inv_frame σ _ _ hi fun q hq ↦ hso q fun h ↦ ?_, LiveApart.of_kept hl hk, ho,
            fun b hb ↦ by rw [he]; exact List.mem_cons_of_mem _ hb⟩
        rcases h with h | h
        · obtain ⟨i, hi, rfl⟩ := InRange.offset (hd q h)
          exact hl.1 (p, n) (by rw [he]; exact List.mem_cons_self) i hi hq
        · exact hA.apart q (ho q hq) (hscr q h) }

omit [Host] in
/-- A stop of `format_inner` at a failed allocation ends the process. -/
theorem abort_of_alloc [Kraken.Labels] {st : MachineState} (h : AllocStop st) : AbortStop st :=
  h.imp_left fun h ↦ ⟨_, by simp [abortEntries, handleAllocErrorLabel], h⟩

/-- **`format_inner` meets its contract under the run `E`** (`FormatInnerFn`). -/
theorem formatInner_E (hp : FmtPlaced) (hE : E.Ok) (hS : E.rt.budget + 400 ≤ S) (hS' : 416 ≤ S) : FormatInnerFn E E.rt S :=
  fun σ0 ps xs ts m0 ⟨⟨hpre, hin⟩, hsh⟩ ↦ by
    obtain ⟨hrt, -, -, -, -, -, -, -, -, ⟨o1, -, o3, -, -⟩, -⟩ := id hpre
    have hstk := fun q (h : scratchRet m0 S q) ↦ rtPre_stack_ok hrt h
    have hmap : ∀ q, Own1 S m0 q → (m0.dmem.get? q).isSome := fun q h ↦ h.elim (fun h ↦ (hstk q h).1) fun h ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.offset h
      exact o1 i hi
    have hA : At E S σ0 ps xs m0 := ⟨hE, hin, hmap, fun q h ho ↦ h.elim
      (fun h ↦ ho.elim (fun ho ↦ (hstk q ho).2 h) fun ho ↦ o3 q ho h) fun h ↦ by
        have := hmap q ho
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this⟩
    let _ := hA.view
    have _ := hA.takes
    refine (Run.out (formatInner_specV hp hA.lib hS hS' m0 ⟨hpre, fun _ h ↦ h, fun _ h ↦ .inr h, fun _ h ↦ h, fun r hr i hi ↦
      hin.rd r hr _ (inRange_add hi)⟩) ?_).monoR fun st h ↦
        h.imp_right fun h ↦ hsh.elim (fun hs ↦ hs st h.1) fun hs ↦ hE.stop st h.1 (abort_of_alloc (h.2 hs))
    exact ⟨SameOutside.refl _ _, hmap, σ0, hrt.2.1, hrt.2.2.1, fun _ ↦ .inl, fun _ hb ↦ hb⟩

/-- **`format_inner` on `ExecError::new`'s template under the run `E`.** -/
theorem siteFormat_E (hp : FmtPlaced) (hE : E.Ok) (hS : E.rt.budget + 400 ≤ S) (hS' : 416 ≤ S) (σ : RtState) :
    ErrNew.SiteFormatFn E.Stp E E.rt S σ := fun m ⟨⟨hpre, hin⟩, hstk⟩ ↦ by
  obtain ⟨xs, ts, hpre', hr, hsh⟩ := formatInnerPre_of_site hpre
  exact (formatInner_E hp hE hS hS' σ _ xs ts m
    ⟨⟨hpre', hstk, hin.out, fun r h q hq ↦ .inl fun d ↦ hin.rd r (hr r h) d q hq, hin.thaw⟩, hin.short.imp_right hsh⟩).monoR fun _ hs ↦
    hs.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, siteFormatPost_of_inner h3⟩) id

end

#guard_axioms formatInner_E
#guard_axioms siteFormat_E

end ProverX64V3Clmul.Execute.FormatRun
