module

public import ProverAsm.Layout.TableFill.Keccak.Disp
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Model.Layout.LayoutOf

/-!
# `KeccakTable::fill` takes the pool's path

`KECCAK` is the last of `layout::build`'s six tables, and its fill always has sixteen tasks or more, so with two
threads `POOL` is set up when `build` ends.

- `keccak_tau_ge`: `layout_of` gives `KECCAK` a height of at least `2^9` rows (`KECCAK_MIN_STEPS_LOG`);
- `keccak_tasks_ge`: a fill of at least `2^9` rows has at least `16` tasks of `runRows` (`32`) rows;
- `keccak_fill_pool`: from the dispatch's head, `IN_TASK` clear (`HeadInv`: a set one panics), with two threads,
  the fill reaches `POOL`'s test and never its inline path.
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Tables (runRows)
open ProverX64V3Clmul.Witness.TableFill4 (code)

public section

/-- **`KECCAK`'s height is at least `2^9`** in every layout `layout_of` makes. -/
theorem keccak_tau_ge (logBc logMem : Nat) (rows : Vector Nat 6) :
    9 ≤ (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus.toList.getD opKeccak 0 := by
  have e : (ProverAsm.Model.Layout.layoutOf logBc logMem rows).taus =
      Vector.ofFn fun t ↦ (ProverAsm.Model.Layout.tableLogHeightsRs rows.toList).getD t 0 := rfl
  rw [e, List.getD_eq_getElem?_getD, Vector.toList_ofFn, List.getElem?_ofFn]
  obtain ⟨⟨l⟩, hl⟩ := rows
  match l, hl with
  | [r0, r1, r2, r3, r4, r5], _ =>
    simp [opKeccak, ProverAsm.Model.Layout.tableLogHeightsRs, tableLogFloors]
    exact .inr (by decide)

/-- **`KECCAK`'s fill has at least `16` tasks.** -/
theorem keccak_tasks_ge {height tau : Nat} (hh : height = 2 ^ tau) (ht : 9 ≤ tau) :
    16 ≤ (height + runRows - 1) / runRows := by
  have : 2 ^ 9 ≤ height := hh ▸ Nat.pow_le_pow_right (by decide) ht
  unfold runRows
  omega

/-- **`KECCAK`'s fill takes the pool's path** with two threads. `T < 2^64` is the caller's: `PoolAt` gives it for a
pool set up; for one not set up its producer is open (`TopologyAt` does not bound the sum of its two words). -/
theorem keccak_fill_pool [Host] {k : Nat} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {st : MachineState} {height tau : Nat} (hp : Placed code k) (hh : height = 2 ^ tau) (ht : 9 ≤ tau)
    (h : AtHeadK keccakK k c σc lines ((height + runRows - 1) / runRows) st) (hT : 2 ≤ c.X.T)
    (hTlt : c.X.T < 2 ^ 64) :
    Eventually (step1 Host.exe) (AtPool keccakH k c ((height + runRows - 1) / runRows) st.data) st :=
  head_pool keccakH hp h (Nat.le_trans (by decide) (keccak_tasks_ge hh ht)) hT hTlt

end

end ProverAsm.Layout.TableFill.Keccak
