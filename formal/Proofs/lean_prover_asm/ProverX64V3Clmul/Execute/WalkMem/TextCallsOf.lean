module

public import ProverX64V3Clmul.Execute.WalkMem.OfContractsAll
public import ProverX64V3Clmul.Execute.WalkMem.Wide
import ProverX64V3Clmul.Execute.ErrNew.Bare
import ProverX64V3Clmul.Execute.FormatRun
import ProverAsm.Heavy

/-!
# The callees of `walk::<Mem>` that make an error's text, for a program without a long name (x86-64)

Six callees put a text together: `ExecError::new`, `Mem::conflict`, `Mem::spread`, the fault of `KECCAK`'s cell, `KECCAK`'s iterator and `Stream::pop`. Only a long name in the call's own memory makes the text too long, and then the call may stop at a capacity overflow. Where there is no such name each stop is a
failed allocation.

- `narrowRun rt S0`: the program's own run with `AllocAbort` for its stops; `errNewE`, `formatE`: `ExecError::new` and `format_inner` on it;
- `keccakFault_short`, `shuntNext_short`, `popFail_few`, `memSpread_short`: four of the six;
- **`textCalls_of_lib`**, `textCalls_of_calls`: `TextCalls`, from the placed code and the C library's contracts, which `walkMemCallees_of_calls` takes too.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Runtime.X64.Fmt (FmtPlaced)
open ProverX64V3Clmul.Runtime (FailStop AllocAbort)
open ProverX64V3Clmul.Hints (HeapCalls)
open ProverX64V3Clmul.Execute.SegWalk

/-- The program's own run, each stop a failed allocation. -/
@[expose] public def narrowRun [Host] (rt : Runtime) (S0 : Nat) : RunCfg := { seqCfg (rt.withBudget (S0 + 32)) with Stp := AllocAbort }

public section

section
variable [Host] {rt : Runtime} {S0 S k : Nat}

theorem narrow_ok (hc : LibSpecs rt S0) : (narrowRun rt S0).Ok :=
  (hc.up (Nat.le_add_right S0 32)).seqOk.stopAt (Stp := AllocAbort) fun _ h h' ↦ ⟨h, h'⟩

theorem narrow_walks : (narrowRun rt S0).Walks := ⟨(seqStop_walks (rt.withBudget (S0 + 32))).run, (seqStop_walks (rt.withBudget (S0 + 32))).stk⟩

/-- `format_inner` on this run. -/
theorem format_narrow (hf : FmtPlaced) (hc : LibSpecs rt S0) (hS : S0 + 432 ≤ S) : FormatInnerFn (narrowRun rt S0) (narrowRun rt S0).rt S :=
  FormatRun.formatInner_E hf (narrow_ok hc) (show S0 + 32 + 400 ≤ S by omega) (by omega)

/-- `ExecError::new` on this run. -/
theorem errNew_narrow (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code k) (hf : FmtPlaced) (hc : LibSpecs rt S0) (hS : S0 + 576 ≤ S) :
    ExecErrorNewE (narrowRun rt S0) (narrowRun rt S0).rt S := by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 144 := ⟨S - 144, by omega⟩
  exact ErrNew.execErrorNew_E he (narrow_ok hc) (show S0 + 32 ≤ S' by omega) fun σ ↦ FormatRun.siteFormat_E hf (narrow_ok hc) (show S0 + 32 + 400 ≤ S' by omega) (by omega) σ

/-- **The fault of `KECCAK`'s cell.** -/
theorem keccakFault_short {ke : Nat} (hp : Placed ProverX64V3Clmul.Execute.MemClosure20.code k) (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code ke) (hf : FmtPlaced) (hc : LibSpecs rt S0) (hS : S0 + 656 ≤ S) :
    KeccakFaultShortSpec rt S := fun σ cell m hm ↦ by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 80 := ⟨S - 80, by omega⟩
  by_cases hb : NoLongName m.dmem (reg m .rsi)
  · exact (Closure20.keccakFault_E narrow_walks hp (errNew_narrow he hf hc (by omega)) σ cell m ⟨hm, fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ trivial,
      fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h, .inr hb⟩).mono fun _ h ↦ h.imp_right .inl
  · exact (Closure20.keccakFault_spec hp (ErrNew.execErrorNew_of_code he hf hc (by omega)) σ cell m hm).mono fun _ h ↦ h.imp_right (.of_alloc hb)

/-- **`KECCAK`'s iterator.** -/
theorem shuntNext_short {ke : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k) (he : Placed ProverX64V3Clmul.Execute.ExecErrorNew.code ke) (hf : FmtPlaced) (hc : LibSpecs rt S0) (hS : S0 + 800 ≤ S) :
    ShuntNextShortSpec rt S := fun σ env bp res prog pc base j n m hm ↦ by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 224 := ⟨S - 224, by omega⟩
  by_cases hb : NoLongName m.dmem prog
  · exact (ShuntNext.shuntNext_run narrow_walks hp (fun _ ↦ errNew_narrow he hf hc (by omega)) hm ⟨fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ _ ↦ ⟨trivial, trivial⟩,
      fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h⟩ fun _ ↦ .inr hb).mono fun _ h ↦
        h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) .inl
  · exact (ShuntNext.shuntNext_spec hp (ErrNew.execErrorNew_of_code he hf hc (by omega)) σ env bp res prog pc base j n m hm).mono fun _ h ↦ h.imp_right (·.imp fun h ↦ ⟨h, hb⟩)

/-- **`Stream::pop`'s failure.** -/
theorem popFail_few (hp : Placed ProverX64V3Clmul.Execute.StreamPop.code k) (hf : FmtPlaced) (hc : LibSpecs rt S0) (hw : PopFailHoleOk rt S) (hS : S0 + 736 ≤ S) :
    PopFailFewSpec rt S := fun σ st e len rd f hpop m hm ↦ by
  obtain ⟨S', rfl⟩ : ∃ S', S = S' + 304 := ⟨S - 304, by omega⟩
  by_cases hb : NameFew m.dmem (reg m .rsi)
  · exact (PopFail.popFail_E hp (narrow_ok hc) (format_narrow hf hc (by omega)) σ st e len rd f hpop m
      ⟨⟨hm, fun _ _ ↦ trivial, fun _ _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ .inl fun _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ _ _ _ h ↦ h⟩, .inr hb⟩).mono fun _ h ↦ h.imp_right .inl
  · exact (hw σ st e len rd f hpop m hm).mono fun _ h ↦ h.imp_right (.of_alloc hb)

/-- **`Mem::spread`**, from its contract that keeps the table of `g`'s powers. -/
theorem memSpread_short (h : Spread.MemSpreadKeepSpecOf NoLongName rt S) : MemSpreadShortSpec rt S := fun σ hm x tb v m hpre ↦ by
  refine (h σ hm x tb v m hpre).mono fun st hst ↦ hst.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩
  cases he : x.spread (u32Arg m .rdx) v with
  | ok x' => simp only [he] at h3 ⊢; exact h3
  | error e =>
    simp only [he] at h3 ⊢
    obtain ⟨x', eb, -, h3⟩ := h3
    exact ⟨x', eb, h3⟩

/-- **The six callees**, from the placed code and the C library's contracts at `S0`, with `3344` bytes of stack more. -/
theorem textCalls_of_lib (hp : WalkMemPlaced) (hc : LibSpecs rt S0) (hS : S0 + 3344 ≤ S) : TextCalls rt S := by
  obtain ⟨_, he⟩ := hp.execErrorNew
  obtain ⟨_, hkf⟩ := hp.keccakFault
  obtain ⟨_, hsn⟩ := hp.shuntNext
  obtain ⟨_, hpo⟩ := hp.pop
  exact
    { errNew := ErrNew.execErrorNew_short he hp.format hc (by omega)
      conflict := memConflict_of_lib_short hp.mem hc (by omega)
      spread := memSpread_short (memSpread_of_lib_short hp.mem hc (by omega))
      keccakFault := keccakFault_short hkf he hp.format hc (by omega)
      shuntNext := shuntNext_short hsn he hp.format hc (by omega)
      popFail := popFail_few hpo hp.format hc (by
        have h := PopFail.popFailHole_spec hpo hc.seqOk (ProverAsm.Runtime.X64.Fmt.formatInner_spec (rt := rt.withBudget S0) (S := S - 304) hp.format hc.malloc hc.realloc hc.memcpy (show S0 + 400 ≤ S - 304 by omega) (by omega))
        rwa [Nat.sub_add_cancel (by omega)] at h) (by omega) }

/-- **`TextCalls`** from the contracts that `walk::<Mem>` takes. -/
theorem textCalls_of_calls {So : Nat} (hp : WalkMemPlaced) (hc : HeapCalls rt S0 So) (hSo : So + 384 ≤ S) : TextCalls rt S :=
  textCalls_of_lib hp ⟨hc.malloc, hc.calloc, hc.realloc, hc.free, hc.memcpy, hc.memmove, hc.memset⟩ (by have := hc.room; omega)

end

end

end ProverX64V3Clmul.Execute.WalkMem

#guard_axioms ProverX64V3Clmul.Execute.WalkMem.textCalls_of_lib
#guard_axioms ProverX64V3Clmul.Execute.WalkMem.textCalls_of_calls
