module

public import ProverAsm.Commit.X64.Finish.FinRv
public import ProverAsm.Commit.X64.Finish.Flag
public import ProverAsm.Heavy

/-!
# `MerkleBuilder::finish`'s contract

`finish_specF`: the ingested code placed on the host meets `FinishSpec` and returns with the direction flag
clear (`finish_spec` drops the flag), given `realloc`'s contract with `Sr` bytes of stack and `Sr + 64` bytes for
`finish`, and `drop_in_place::<Progress>`'s contract (`DropSpec`, proved by `drop_spec` from `free`'s)
on `finish`'s stack. The cuts as a table
(`fnode`, `ffact`), each step strictly decreasing `fμ`: three per flag left and the cut's phase.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Commit.Room
open ProverX64V3Clmul.Commit.MerkleBuilderFinish

set_option Elab.async false

@[expose] public section

/-- The cuts. -/
def fnode : Nat → Cut2
  | 0 => fH | 1 => fL | _ => fRv

/-- The cuts' facts: the runtime `rt` up to `realloc`, `rt'` after it. -/
def ffact [Kraken.Labels] (rt rt' : Runtime) (Full : Prop) (σ0 : RtState) (st : Builder) (np : BitVec 64)
    (fp : Option (BitVec 64 × Nat)) (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PFh rt σ0 st np fp m0 | 1 => PFl rt σ0 st np fp m0 | _ => PFrv rt' Full σ0 st np fp m0

/-- The measure: three per flag left, and the cut's phase. -/
def fμ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 3 * ((g 20).toNat - (g 21).toNat) + 2
  | 1, g, _ => 3 * ((g 20).toNat - (g 21).toNat) + 1
  | _, _, _ => 0

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat}

/-- **`MerkleBuilder::finish` meets its contract from the runtime `rt` to `rt'`**, with its exact stops, and returns
with
the direction flag clear. It calls `realloc` once, for the nodes from the cut up (`hreal`, with `Sr` bytes of stack),
and
`drop_in_place::<Progress>` on its own stack. The batch width `lanes` is between `1` and `512` (the flags give a tree,
`flagsAt_finish`). -/
theorem finish_specAt {rt' : Runtime} {Full : Prop} (hw : Weaker rt rt') (hp : Placed code k)
    (hSr : Sr + 64 ≤ S) (hdrop : DropSpec rt' S) {lanes : Nat} (hl0 : 0 < lanes) (hl512 : lanes ≤ 512)
    {n : Nat} (hreal : ReallocTo rt rt' Full Sr n) : FinishSpecAt rt rt' Full S lanes n (· = false) := by
  rintro σ0 st np up ups fp m0 rfl hpre
  suffices Eventually (step1 Host.exe)
    (FDone rt' Full S σ0 st np up ups fp m0) ⟨m0, Kraken.label! finishLabel⟩ from this
  have hS : 64 ≤ S := by omega
  have hl : Kraken.label! finishLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (fentry_step hp hpre hS) fun s hs => ?_
  rcases hs with hs | ⟨g, hA⟩
  · exact .done _ (.inr ⟨hs.1, .inr hs.2⟩)
  refine Eventually.mono (Cfg.spec2 fnode (fun _ _ _ => False) (ffact rt rt' Full σ0 st np fp m0) fμ
    (Q := FDone rt' Full S σ0 st np up ups fp m0) (fun j g s hA => ?_) (j := 0) hA) fun _ h => h
  match j, hA with
  | 0, hA =>
    obtain ⟨-, -, -, -, hle, -⟩ := hA.p
    exact Eventually.mono (fh_step hw hp hpre hl0 hl512 hreal hSr hdrop hA) fun s' h => by
      rcases h with h | ⟨g', h⟩ | ⟨g', h, e20, e21⟩
      · exact .inl h
      · exact .inr ⟨2, g', h, by simp only [fμ]; omega⟩
      · exact .inr ⟨1, g', h, by simp only [fμ, e20, e21]; omega⟩
  | 1, hA =>
    obtain ⟨-, hlt, -⟩ := hA.p
    exact Eventually.mono (fl_step hp hpre hS hA) fun s' h => by
      rcases h with h | ⟨g', h, e20, e21⟩
      · exact .inl (.inr ⟨h.1, .inr h.2⟩)
      · exact .inr ⟨0, g', h, by simp only [fμ]; rw [e20, e21]; omega⟩
  | j + 2, hA =>
    exact Eventually.mono (frv_step hp (hpre.weak hw) hS hdrop hA) fun s' h => .inl h

/-- **`MerkleBuilder::finish` meets its contract and returns with the direction flag clear**, with `realloc`'s
contract for `Sr` bytes of stack,
`Sr + 64` bytes for `finish`, and `drop_in_place::<Progress>`'s on `finish`'s stack, for a batch width
`lanes` between `1` and `512` (the flags give a tree, `flagsAt_finish`). At the tier's concrete width
(`Merkle.Theorems`; x86v3's `Lane::WIDTH` is `4`) `decide` discharges `0 < lanes` and `lanes ≤ 512`. -/
theorem finish_specF (hp : Placed code k) (hreal : ReallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hdrop : DropSpec rt S) {lanes : Nat} (hl0 : 0 < lanes) (hl512 : lanes ≤ 512) :
    FinishSpecF rt S lanes (· = false) :=
  FinishSpecAt.specF fun _ hn => finish_specAt Weaker.rfl hp hSr hdrop hl0 hl512 (reallocTo_of hreal hn)

/-- **`MerkleBuilder::finish` meets its contract**: `finish_specF` without the flag. -/
theorem finish_spec (hp : Placed code k) (hreal : ReallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hdrop : DropSpec rt S) {lanes : Nat} (hl0 : 0 < lanes) (hl512 : lanes ≤ 512) : FinishSpec rt S lanes :=
  (finish_specF hp hreal hSr hdrop hl0 hl512).spec

end

end

#guard_axioms finish_specAt
#guard_axioms finish_specF
#guard_axioms finish_spec

end ProverAsm.Commit.X64.Finish
