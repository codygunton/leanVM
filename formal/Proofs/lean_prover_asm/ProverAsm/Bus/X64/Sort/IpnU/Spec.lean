module

public import ProverAsm.Bus.X64.Sort.IpnU.RvStep
public import ProverAsm.Bus.X64.Sort.IpnU.TlStep
public import ProverAsm.Bus.X64.Sort.IpnKey.Table
public import ProverAsm.Heavy

/-!
# `ipnsort<usize>`'s contract

`ipnsort_nostop`: given its `quicksort`'s contract for limits up to `127` with the same stack, the ingested code placed on
the host returns, the slice sorted. The cuts are `IpnKey`'s table, the reverse's after `fin`: `rv` then `tl`, each by
the address in R8 or RCX (ghost 29), which grows.
-/

namespace ProverAsm.Bus.X64.Sort.IpnU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Std.UsizeLt

set_option Elab.async false

@[expose] public section

/-- The reverse's cuts. -/
def tail : Nat → Cut2
  | 0 => rv | _ => tl

/-- The reverse's measure: `rv`, then `tl`, each by ghost 29. -/
def tμ : Nat → (Nat → BitVec 64) → MachineData → Nat
  | 0, g, _ => 2 ^ 64 + (2 ^ 64 - 1 - (g 29).toNat)
  | _, g, _ => 2 ^ 64 - 1 - (g 29).toNat

/-- The reverse's facts. -/
def tfact (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PRv rt σ xs m0 | _ => PTl rt σ xs m0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hq : QuicksortS NoStop quicksortUsizeLabel rt S UsizeAt 8 (· ≤ ·) 127) (hp : Placed code k)
    (hpre : Pre elem rt S σ xs m0) (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtP elem k S xs m0 (node elem tail n) (fact elem rt σ xs m0 (tfact rt σ xs m0) n) g st) :
    Eventually (step1 Host.exe) (NextS NoStop elem k S rt σ xs m0 tail (tfact rt σ xs m0) tμ (μ tμ n g st.data)) st := by
  have h29 : ∀ g' : Nat → BitVec 64, (g' 29).toNat < 2 ^ 64 := fun g' => (g' 29).isLt
  match n, hA with
  | 0, hA | 1, hA | 2, hA =>
    exact scan_cut_step (C := elem) (Cd := scanCode) hq (fun E _ => ProverAsm.Bus.X64.Sort.IpnKey.lim_le E) hp hpre (Nat.zero_le S) (by decide) hA
  | 3, hA =>
    exact Eventually.mono (fin_step hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨4, g', h, by show 2 ^ 64 + (2 ^ 64 - 1 - _) < 2 ^ 65; omega⟩
  | 4, hA =>
    exact Eventually.mono (rv_step hp hpre hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩ | ⟨g', h⟩
      · exact .inl h
      · exact .inr ⟨4, g', h, by
          show 2 ^ 64 + (2 ^ 64 - 1 - _) < 2 ^ 64 + (2 ^ 64 - 1 - _); have := h29 g'; omega⟩
      · exact .inr ⟨5, g', h, by show 2 ^ 64 - 1 - _ < 2 ^ 64 + (2 ^ 64 - 1 - _); omega⟩
  | n + 5, hA =>
    exact Eventually.mono (tl_step hp hpre hA) fun st' h => by
      rcases h with h | ⟨g', h, hl⟩
      · exact .inl h
      · exact .inr ⟨5, g', h, by show 2 ^ 64 - 1 - _ < 2 ^ 64 - 1 - _; have := h29 g'; omega⟩

/-- **`ipnsort<usize>` returns, the slice sorted**, given its `quicksort`'s for limits up to `127`. -/
theorem ipnsort_nostop (hp : Placed code k) (hq : QuicksortS NoStop quicksortUsizeLabel rt S UsizeAt 8 (· ≤ ·) 127) :
    SortS NoStop ipnsortUsizeLabel rt S UsizeAt 8 21 (List.Pairwise (· ≤ ·)) := by
  intro σ xs m0 hpre
  have hl : Kraken.label! ipnsortUsizeLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact table_spec (Cd := scanCode) hp hpre (Nat.zero_le S) (cut_step hq hp hpre)

end

end

#guard_axioms ipnsort_nostop

end ProverAsm.Bus.X64.Sort.IpnU
