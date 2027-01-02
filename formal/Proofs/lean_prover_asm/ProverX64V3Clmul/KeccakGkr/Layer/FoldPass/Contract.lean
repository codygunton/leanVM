module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Dispatch
public import ProverAsm.Runtime.X64.StageStop
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverSumsClosure12

/-!
# `Round::fold`'s pass closure: its contract (x86-64)

`ProverSumsClosure12` is `Round::pass`' claim closure (`Pass.Contract`) as `Round::fold` calls it
(`keccak_gkr/src/prover.rs:622`), its write inlined: row `j` of the task at row `r` of `segment`
is row `v = to.m · segment + r + j` of the layout `to`, `fold_row` (`PowerField::fold_row`, the
AVX2 path, inlined) of the `eq.len()` rows it folds from, rows `u = eq.len() · v + b` of the
layout `from` (`Rows::row`: row `u % from.m` of segment `u / from.m`, from the source table if it
is below `from.live`, else the segment's padding row), weighted by `eq[b]`, `b ≥ 1`, in the power
basis. The write's model (`foldWr`) is the model's `foldRowPortable` on those rows.

The scratch is `()`: the slot's buffer's header is at `0`.

The write's environment (`FoldEnv`): `write` (`fold`'s closure) `[&to.m, &eq, &from, src (pointer,
length), pads (pointer, length), &PowerField]`; `eq` a `Vec<Element>` (`[_, pointer, length]`),
three words an entry; `from` `[m, live]`. The field is the `Round`'s, which `Pass.RoundAt`
already states (`FieldAt`).

- `FoldIn`: the job at the dispatch's start. `FoldRuns`: what is to be proved of the closure's code. `fold_dispatch`: the dispatch from it.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addFrame)

@[expose] public section

/-- The write's inputs: the source table's words `src`, the layouts' `to.m`, `from.m`,
`from.live`, the `eq` table's `nE` entries in the power basis (`eqw b k`, word `k` of entry `b`). -/
structure FoldModel where
  src : ℕ → ℕ
  nSrc : Nat
  toM : Nat
  fromM : Nat
  fromLive : Nat
  nE : Nat
  eqw : ℕ → ℕ → ℕ

/-- `Rows::row` of the layout `from` at row `u`: row `u % from.m` of segment `u / from.m`, from the
source table if it is below `from.live`, else the segment's padding row (`pads`). -/
def FoldModel.rowAt (W : FoldModel) (pads : ℕ → ℕ) (u : ℕ) : ℕ → ℕ := fun w ↦
  if u % W.fromM < W.fromLive then W.src ((W.fromLive * (u / W.fromM) + u % W.fromM) * rowWords + w)
  else pads (u / W.fromM * rowWords + w)

/-- **The write's model**: row `j` of the task at row `r` of `segment`, `fold_row` of the rows of
`from` that row `v = to.m · segment + r + j` folds from. -/
def foldWr (F : PowerField) (W : FoldModel) (pads : ℕ → ℕ) (segment r j : ℕ) : ℕ → ℕ :=
  let v := W.toM * segment + r + j
  F.foldRowPortable (fun _ ↦ 0) (W.rowAt pads (W.nE * v)) (W.nE - 1)
    (fun b ↦ (W.rowAt pads (W.nE * v + b + 1), W.eqw (b + 1))) RoundAdd.width

/-- The write's pointer chain (see the module's docstring). -/
structure FoldEnv where
  toP : BitVec 64
  eqV : BitVec 64
  eqs : BitVec 64
  fromP : BitVec 64
  src : BitVec 64

/-- The pass's model with this write. -/
def FoldModel.pass (W : FoldModel) (P : PassModel) : PassModel := { P with wr := foldWr P.F W P.pads }

/-- The slots' layout: the buffer's header first. -/
def foldLay (slots dst : BitVec 64) : PassLay := ⟨slots, 0, dst⟩

/-- **The write's bytes**: its pointer chain's words, the `eq` table, the source table. -/
def FoldRd (E : PassEnv) (T : FoldEnv) (W : FoldModel) (p : BitVec 64) : Prop :=
  InRange E.write 64 p ∨ InRange T.toP 8 p ∨ InRange T.eqV 24 p ∨ InRange T.fromP 16 p ∨
    InRange T.eqs (24 * W.nE) p ∨ InRange T.src (8 * W.nSrc) p

/-- **The write's invariant**: its pointer chain, the field the `Round`'s (`R.fp`), the padding
rows the pass's; `eq` two or four entries, the layouts' sizes positive; the `eq` table and the
source table; none wrapping around. -/
def FoldInv (E : PassEnv) (T : FoldEnv) (W : FoldModel) (R : RoundPtrs) (d : DataMem) : Prop :=
  (∀ j < 8, WordAt d (E.write + BitVec.ofNat 64 (8 * j)) 8
    ([T.toP.toNat, T.eqV.toNat, T.fromP.toNat, T.src.toNat, W.nSrc, E.pads.toNat, E.nPads,
      R.fp.toNat].getD j 0)) ∧
    WordAt d T.toP 8 W.toM ∧ WordAt d T.fromP 8 W.fromM ∧ WordAt d (T.fromP + 8#64) 8 W.fromLive ∧
    WordAt d (T.eqV + 8#64) 8 T.eqs.toNat ∧ WordAt d (T.eqV + 16#64) 8 W.nE ∧
    (W.nE = 2 ∨ W.nE = 4) ∧ 0 < W.fromM ∧
    (∀ b < W.nE, ∀ k < 3, WordAt d (T.eqs + BitVec.ofNat 64 (24 * b + 8 * k)) 8 (W.eqw b k)) ∧
    (∀ j < W.nSrc, WordAt d (T.src + BitVec.ofNat 64 (8 * j)) 8 (W.src j)) ∧
    NoWrap E.write 64 ∧ NoWrap T.toP 8 ∧ NoWrap T.eqV 24 ∧ NoWrap T.fromP 16 ∧
    NoWrap T.eqs (24 * W.nE) ∧ NoWrap T.src (8 * W.nSrc) ∧ ∀ p, FoldRd E T W p → (d.get? p).isSome

/-- The closure's frame below its entry's RSP, to its callees' RSP: six pushes (`48`), `1464`
bytes of locals, a call's return address. -/
abbrev foldFrame : Nat := 48 + 1464 + 8

/-- **The one call whose failure is the claim's only stop**: the `calloc` of a new slot's buffer. -/
def foldCalls [Host] (k : Nat) : List LibSite := [.c "calloc" (Host.addrOf (k + 1041)) VecExit]

/-- **The job at the dispatch's start**: its memory (`PassIn` with the write's `FoldInv`), and what refutes the closure's panics: each row that a task folds from is in
the source table, or its segment's padding row is there. -/
structure FoldIn [Host] (rt : Runtime) (S S' : Nat) (E : PassEnv) (T : FoldEnv) (slots dst : BitVec 64) (W : FoldModel) (P : PassModel) (R : RoundPtrs)
    (e : DataMem) : Prop where
  mem : PassIn E (foldLay slots dst) (W.pass P) R (FoldInv E T W R) (FoldRd E T W) e
  room : foldFrame + addFrame + S' ≤ S
  budget : rt.budget ≤ S'
  rows : ∀ t < P.nTasks, ∀ j < P.n t, ∀ b < W.nE, let u := W.nE * (W.toM * P.seg t + P.r0 t + j) + b
    u < 2 ^ 64 ∧ if u % W.fromM < W.fromLive then (W.fromLive * (u / W.fromM) + u % W.fromM + 1) * rowWords ≤ W.nSrc else (u / W.fromM + 1) * rowWords ≤ E.nPads

/-- **What is to be proved of the closure**: placed at `k`, with `Round::add` at `kA`, its claims walk as `PassRun` says and stop only as `foldCalls` says. A claim's
run ends a segment at `__tls_get_addr`, and at the `calloc` of a new slot. -/
def FoldRuns : Prop := ∀ [Host] {k kA S S' : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {cell vt : BitVec 64} {stop : MachineState → Prop} {e : DataMem},
  Placed code k → Placed RoundAdd.code kA → (∀ s, ClaimNull (foldCalls k) s → stop s) →
    ∀ {E : PassEnv} {T : FoldEnv} {slots dst : BitVec 64} {W : FoldModel} {P : PassModel} {R : RoundPtrs}, FoldIn rt S S' E T slots dst W P R e →
      PassRun rt S tbs cell E (foldLay slots dst) (W.pass P) R vt (Host.addrOf (k + 0)) (FoldRd E T W) (fun _ ↦ 2) stop e

end

public section
variable [Host] {k kA S S' off : Nat} {rt : Runtime} {tbs : Nat → BitVec 64} {vt cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- The job does not name the cause of a refused request. -/
theorem FoldIn.because {E : PassEnv} {T : FoldEnv} {slots dst : BitVec 64} {W : FoldModel} {P : PassModel} {R : RoundPtrs} {e : DataMem}
    (h : FoldIn rt S S' E T slots dst W P R e) (short : Prop) : @FoldIn (Host.because short) rt S S' E T slots dst W P R e := by
  have h1 := h.mem.because short
  because_of h at short

theorem foldCalls_exits : AllocExits (foldCalls k) := fun s hs st h _ ↦ by
  obtain rfl := List.mem_singleton.1 hs
  exact FailStop.alloc h

/-- The claims' walk for each cause of a refused request. -/
theorem fold_each (hruns : FoldRuns) (hp : Placed code k) (hpA : Placed RoundAdd.code kA) (hst : ∀ s, ClaimNull (foldCalls k) s → stop s)
    {E : PassEnv} {T : FoldEnv} {slots dst : BitVec 64} {W : FoldModel} {P : PassModel} {R : RoundPtrs} {e : DataMem} (h : FoldIn rt S S' E T slots dst W P R e) :
    EachCause (fun h s ↦ @PassRun h rt S tbs cell E (foldLay slots dst) (W.pass P) R vt (Host.addrOf (k + 0)) (FoldRd E T W) (fun _ ↦ 2) s e) stop :=
  ⟨_, (CauseStops.null (calls := fun h ↦ @foldCalls h k) (fun h ↦ @foldCalls_exits h k) fun short hs ↦ .cons (LibSite.vecTo short hs) .nil).mono hst, fun short ↦ by
    have t := @hruns (Host.because short)
    exact t hp hpA (fun _ h ↦ h) (h.because short)⟩

/-- **`Round::fold`'s dispatch**, from its claims' walk (`pass_dispatch`): every row of the table is `fold_row`'s (`foldWr`). -/
theorem fold_dispatch (hruns : FoldRuns) (hp : Placed code k) (hpA : Placed RoundAdd.code kA) (hst : ∀ s, ClaimNull (foldCalls k) s → stop s)
    {E : PassEnv} {T : FoldEnv} {slots dst : BitVec 64} {W : FoldModel} {P : PassModel} {R : RoundPtrs}
    (h : FoldIn rt S S' E T slots dst W P R m.dmem)
    (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S (W.pass P).T tbs off (passJob E (W.pass P) vt (Host.addrOf (k + 0))) cell σ lines wp o m slot priv out J₀ I stop)
    (hJ : ∀ stk mem, PassPlace E (foldLay slots dst) (W.pass P) R (FoldRd E T W)
      (dispOf rt S (W.pass P).T tbs off (passJob E (W.pass P) vt (Host.addrOf (k + 0))) cell σ lines 0 m slot priv stop stk mem))
    (hhu : HoleUnmapped m.dmem) (hnw : ∀ w < (W.pass P).T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      PassLeft (foldLay slots dst) (W.pass P) (dispOf rt S (W.pass P).T tbs off (passJob E (W.pass P) vt (Host.addrOf (k + 0))) cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) st.data.dmem) o :=
  pass_dispatch hd hA h.mem (.inl rfl) (fold_each hruns hp hpA hst h) hJ hhu hnw

#guard_axioms fold_dispatch

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
