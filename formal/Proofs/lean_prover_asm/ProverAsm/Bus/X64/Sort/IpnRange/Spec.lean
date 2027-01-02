module

public import ProverAsm.Bus.X64.Sort.IpnRange.Rev
public import ProverAsm.Bus.X64.Sort.IpnKey.Table
public import ProverAsm.Heavy

/-!
# `ipnsort<Range<usize>>`'s contract

`ipnsort_nostop`: given its `quicksort`'s contract for limits up to `127` with the same stack, the ingested code placed on
the host returns, the slice sorted. The cuts are `IpnKey`'s table, the reverse's after `fin`: `rv` by its index `2j`
(ghost 24), then `tl`.
-/

namespace ProverAsm.Bus.X64.Sort.IpnRange

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.Ipn16
open ProverX64V3Clmul.Bus.Closure10Closure2Closure0

set_option Elab.async false

@[expose] public section

/-- The reverse's cuts. -/
def tail : Nat → Cut2
  | 0 => rv | _ => tl

/-- The reverse's measure: `rv` by `2j`, then `tl`. -/
def tμ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 2 ^ 64 - (g 24).toNat + 1
  | _, _, _ => 0

/-- The reverse's facts. -/
def tfact (rt : Runtime) (σ : RtState) (xs : List (Nat × Nat)) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PRv Lt rt σ xs m0 | _ => PTl Lt rt σ xs m0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List (Nat × Nat)} {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step {L : Nat} (hq : QuicksortS NoStop quicksortRangeLabel rt S PairAt 16 elem.Le L) (hL : ∀ E : Env, E.vars 4 = BitVec.ofNat 64 xs.length → (limS.eval E).toNat % 2 ^ 32 ≤ L) (hp : Placed code k)
    (hpre : Pre elem rt S σ xs m0) (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtP elem k S xs m0 (node elem tail n) (fact elem rt σ xs m0 (tfact rt σ xs m0) n) g st) :
    Eventually (step1 Host.exe) (NextS NoStop elem k S rt σ xs m0 tail (tfact rt σ xs m0) tμ (μ tμ n g st.data)) st := by
  have h24 : ∀ g' : Nat → BitVec 64, (g' 24).toNat < 2 ^ 64 := fun g' => (g' 24).isLt
  match n, hA with
  | 0, hA | 1, hA | 2, hA => exact scan_cut_step (C := elem) (Cd := scanCode) hq hL hp hpre (Nat.zero_le S) (by decide) hA
  | 3, hA =>
    exact Eventually.mono (fin_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨4, g', h, by show 2 ^ 64 - _ + 1 < 2 ^ 65; omega⟩
  | 4, hA =>
    exact Eventually.mono (rv_step revCode hp hpre (Nat.zero_le S) (Lt := Lt) (R := frame) lt_le elem.le_trans hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨4, g', h, by show 2 ^ 64 - _ + 1 < 2 ^ 64 - _ + 1; have := h24 g'; omega⟩
      · exact .inr ⟨5, g', h, by show 0 < 2 ^ 64 - _ + 1; omega⟩
  | n + 5, hA => exact Eventually.mono (tl_step revCode hp hpre (Nat.zero_le S) (Lt := Lt) (R := frame) lt_le elem.le_trans hA) fun _ h => .inl h

/-- **`ipnsort<Range<usize>>` of `xs` returns, the slice sorted**, given its `quicksort`'s for limits up to `L`. -/
theorem ipnsort_at {L : Nat} (hp : Placed code k) (hq : QuicksortS NoStop quicksortRangeLabel rt S PairAt 16 elem.Le L)
    (hL : ∀ E : Env, E.vars 4 = BitVec.ofNat 64 xs.length → (limS.eval E).toNat % 2 ^ 32 ≤ L) :
    SpecS NoStop (Kraken.label! ipnsortRangeLabel) (SortPre rt S σ PairAt 16 21 xs)
      (SortPost rt S σ PairAt 16 (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs) := by
  intro m0 hpre
  have hl : Kraken.label! ipnsortRangeLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact table_spec (Cd := scanCode) hp hpre (Nat.zero_le S) (cut_step hq hL hp hpre)

/-- **`ipnsort<Range<usize>>` returns, the slice sorted**, given its `quicksort`'s for limits up to `127`. -/
theorem ipnsort_nostop (hp : Placed code k) (hq : QuicksortS NoStop quicksortRangeLabel rt S PairAt 16 elem.Le 127) :
    SortS NoStop ipnsortRangeLabel rt S PairAt 16 21 (List.Pairwise fun x y ↦ x.1 ≤ y.1) :=
  fun _ _ => ipnsort_at hp hq fun E _ => lim_le E

end

end

#guard_axioms ipnsort_nostop

end ProverAsm.Bus.X64.Sort.IpnRange
