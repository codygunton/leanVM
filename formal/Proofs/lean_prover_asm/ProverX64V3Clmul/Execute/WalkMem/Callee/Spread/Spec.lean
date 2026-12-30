module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesBare
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.WalkMem.Callee.PagesBound
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Inner
public import Bridge.ProverX64V3Clmul.Code.Execute.MemSpread

/-!
# `Mem::spread` (x86-64): the contract from its pieces

`MemSpreadKeepSpec` is `MemSpreadSpec` that also says of a failed call that the `Mem`'s table of `g`'s powers is the
call's; it gives `MemSpreadSpec` (`MemSpreadKeepSpec.spread`).

`spread_of_pieces`: `Mem::spread` meets `MemSpreadKeepSpec` with `S + 352` bytes of stack, given for
each call (`SCtx`, its precondition `SCtx.Pre`) the run's pieces: the entry to the pop (`Entry`),
the head to the pop (`TopStep`), the pop (`Pop`), the stores (`StoreOk`, `StoreErr`), the free
(`Free`) and the end of an empty stack (`Done`), each reaching the contract's end (`Post`) or a
stop. The loop is `top_loop` on the model's loop without a bound (`spread_spreadsTo`, every link to
a cell below `used`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open ProverX64V3Clmul.Runtime (FailStop SpecOrFail)
open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (u32Arg NewErrAt errBytes)
open ProverAsm.Model.Execute (Mem Fault)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host]

/-- **`Mem::spread`** (`MemSpreadSpec`), the table of `g`'s powers kept by a failed call too. Such a call may stop at a capacity overflow only for a program with names. -/
def MemSpreadKeepSpec (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : LeanVM.Parameters.E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ (∃ e, x.spread (u32Arg m .rdx) v = .error e) ∧ ¬ Bare m.dmem (reg m .rsi))
    (fun m m' ↦ match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) []
          (fun _ m' ↦ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, x'.g = x.g ∧
          MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) eb
            (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
              WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
              ∀ b ∈ eb, b ∉ hm'.blocks x') m m')

/-- **`Mem::spread`** (`MemSpreadSpec`), the table of `g`'s powers kept by a failed call too. Such a call may stop at a capacity overflow only for a program without `B`. -/
def MemSpreadKeepSpecOf (B : DataMem → BitVec 64 → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : LeanVM.Parameters.E), SpecOrFail (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m ↦ (∃ e, x.spread (u32Arg m .rdx) v = .error e) ∧ ¬ ProgramIs B m.dmem (reg m .rsi))
    (fun m m' ↦ match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) []
          (fun _ m' ↦ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, x'.g = x.g ∧
          MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) eb
            (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
              WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
              ∀ b ∈ eb, b ∉ hm'.blocks x') m m')

/-- **The contract's end** for the model's result `r`: back at the return address, RSP `8` up, the
`Mem` the result's (`Ok`, the niche `-1` at `out`) or some `Mem` with the conflict's error at `out`;
or a stop. -/
def Post (B : DataMem → BitVec 64 → Prop) (c : SCtx) (r : Except Fault (Mem GPow)) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    match r with
    | .ok x' => MemCallPost c.rt c.T c.σ0 c.ma c.hm0 c.x0 c.tb0 x' (InRange c.out errBytes) []
        (fun _ m' ↦ WordAt m'.dmem c.out 8 (2 ^ 64 - 1)) c.m0 st.data
    | .error _ => ∃ x' eb, x'.g = c.x0.g ∧ MemCallPost c.rt c.T c.σ0 c.ma c.hm0 c.x0 c.tb0 x'
        (InRange c.out errBytes) eb (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem c.out f pc eb ∧
          WordAt c.m0.dmem (c.ma + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          ∀ b ∈ eb, b ∉ hm'.blocks x') c.m0 st.data) ∨ FailStop ((∃ e, r = .error e) ∧ ¬ ProgramIs B c.m0.dmem c.ma) st

/-- **The entry**: from `Mem::spread`'s first directive, the pop with the stack `[c]`, or a stop. -/
def Entry (c : SCtx) (k : Nat) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦ AtTop c k c.x0 [u32Arg c.m0 .rdx] st ∨ AllocAbort st) ⟨c.m0, Host.addrOf (k + 0)⟩

/-- **The pieces of a call**. -/
structure Pieces (B : DataMem → BitVec 64 → Prop) (c : SCtx) (k : Nat) : Prop where
  entry : Entry c k
  top : TopStep c k
  pop : Pop c k
  storeOk : StoreOk c k
  storeErr : StoreErr c k (Post B c)
  free : Free c k
  done : Done c k (Post B c)

end

open ProverX64V3Clmul.Execute.MemSpread in
theorem entry_zero : entryOffset = 0 := by decide +kernel

public section

variable [Host] {k : Nat}

/-- **From a weaker fact.** -/
theorem MemSpreadKeepSpecOf.of_imp {B B' : DataMem → BitVec 64 → Prop} {rt : Runtime} {S : Nat} (h : MemSpreadKeepSpecOf B rt S) (hB : ∀ d p, B' d p → B d p) : MemSpreadKeepSpecOf B' rt S :=
  fun σ hm x tb v m hp ↦ (h σ hm x tb v m hp).mono fun _ h ↦ h.imp_right (·.imp (And.imp_right fun h hb ↦ h fun p hp ↦ hB _ _ (hb p hp)))

/-- **`MemSpreadSpec`** from the stronger contract. -/
theorem MemSpreadKeepSpec.spread {rt : Runtime} {S : Nat} (h : MemSpreadKeepSpec rt S) : MemSpreadSpec rt S := by
  intro σ hm x tb v m hpre
  refine (h σ hm x tb v m hpre).mono fun st hst ↦ hst.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩) (·.imp And.left)
  cases he : x.spread (u32Arg m .rdx) v with
  | ok x' => simp only [he] at h3 ⊢; exact h3
  | error e =>
    simp only [he] at h3 ⊢
    obtain ⟨x', eb, -, h3⟩ := h3
    exact ⟨x', eb, h3⟩

open ProverX64V3Clmul.Execute.MemSpread in
/-- **`Mem::spread` meets `MemSpreadKeepSpecOf B`** from the pieces of each call. -/
theorem spread_of_pieces {B : DataMem → BitVec 64 → Prop} (hp : Placed code k) {rt : Runtime} {S : Nat}
    (hpieces : ∀ c : SCtx, c.rt = rt → c.S = S → c.Pre → Pieces B c k) :
    MemSpreadKeepSpecOf B rt (S + 352) := by
  intro σ hm x tb v m hpre
  let c : SCtx := ⟨rt, S, σ, m, hm, x, tb, v⟩
  have P : Pieces B c k := hpieces c rfl rfl hpre
  have hs := spread_spreadsTo (x := x) hpre.1.held.full.linksLt (u32Arg m .rdx) v
  change Eventually _ _ ({ data := m, pc := Kraken.label! entryLabel } : MachineState)
  rw [hp.label entry_at, entry_zero]
  have hstop : ∀ r st, AllocAbort st → Post B c r st := fun _ _ h ↦ .inr (.inl h)
  refine P.entry.bind fun st h ↦ h.elim (fun h ↦ ?_) fun h ↦ .done _ (.inr (.inl h))
  refine (top_loop P.top (pass_ok P.pop P.storeOk P.free)
    (pass_err P.pop P.storeOk P.storeErr hstop) P.done hstop hs hpre.1.held.full.linksLt (by
      have h1 := used_le hpre.1.held.disj hpre.1.held.full.mem.usedLe
      have h2 := ProverAsm.Model.Execute.linkedCount_le_self x.cells x.used
      show 1 + _ < _
      omega) st h).mono fun st' h' ↦ ?_
  rcases h' with ⟨h1, h2, h3⟩ | h'
  · exact .inl ⟨h1, h2, h3⟩
  · exact .inr h'

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
