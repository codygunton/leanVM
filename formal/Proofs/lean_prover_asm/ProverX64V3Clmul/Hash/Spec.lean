module

public import ProverX64V3Clmul.Hash.StepScan
public import ProverX64V3Clmul.Hash.StepMove
public import ProverX64V3Clmul.Hash.StepEntry

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the contract

`rehash_spec`: a copy (`Copy.Ok`) whose walks are `Walks` meets `RehashSpecFor`'s pre and post with the hole
left alone (`RehashFor`), given `free`'s and `memmove`'s contracts and `fallible_with_capacity`'s
(`FallibleFor`), for every runtime, its stack 112 bytes above the callees'.
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The contract of the copy at `sym`**, `add` folded to 1, the hole left alone, its stops at `Stp`,
for a table of at most `B` entries. -/
def RehashFor [Host] (Stp : MachineState → Prop) (B : Nat) (C : Copy) (sym : Label) (rt : Runtime) (S : Nat) :
    Prop :=
  ∀ σ ctrl (t : Tab C) mp, t.items ≤ B → SpecOr Stp (Kraken.label! sym)
    (TablePre C.esz (bytesE C.enc) C.hash C.pools (fun _ ↦ True) rt S σ ctrl t mp)
    (fun m m' ↦ TablePost C.esz (bytesE C.enc) C.hash 1 rt S σ ctrl t mp m m' ∧ HoleKept m m')

end

public section

variable [Host] {k : Nat} {C : Copy} {code : List Directive} {jt : List (Nat × Nat)} {rt : Runtime} {S : Nat}

/-- **A `reserve_rehash` copy meets its contract.** -/
theorem rehash_spec {Stp : MachineState → Prop} {B : Nat} (ok : C.Ok) (W : Walks C code jt) (hp : Placed code k) {sym : Label}
    (hsym : Kraken.label! sym = Host.addrOf k) (hfc : FallibleFor Stp (2 * B + 2) rt S)
    (hfree : FreeSpec rt S) (hmv : MemmoveSpec S) : RehashFor Stp B C sym rt (S + 112) := by
  intro σ ctrl t mp hB m h
  let c : Ctx C := ⟨rt, S, σ, ctrl, t, mp, m, Stp⟩
  have he : Entry c := Entry.of (c := c) ok h
  rw [hsym]
  have step : ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), μ c j g st.data < n → AtC k c j g st →
      Eventually (step1 Host.exe) (Q c) st := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h _ => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro j g st hlt hA
      have hG : Goal k c j g st := by
        match j, hA with
        | 0, hA => exact step0 hp W he hfc (by show 2 * t.items + 2 ≤ _; omega) hA
        | 1, hA => exact step33 hp W he hA
        | 2, hA => exact step42 hp W he hA
        | 3, hA => exact step54 hp W he hA
        | 4, hA => exact step61 hp W he hA
        | 5, hA => exact step73 hp W he hA
        | 6, hA => exact step103 hp W he hA
        | 7, hA => exact step77 hp W he hA
        | 8, hA => exact step83 hp W he hA
        | 9, hA => exact step90 hp W he hA
        | 10, hA => exact step131 hp W he hfree hA
        | 11, hA => exact step150 hp W he hA
        | 12, hA => exact step161 hp W he hA
        | 13, hA => exact step173 hp W he hA
        | 14, hA => exact step178 hp W he hmv hA
        | 15, hA => exact step188 hp W he hA
        | 16, hA => exact step264 hp W he hA
        | 17, hA => exact step193 hp W he hA
        | 18, hA => exact step199 hp W he hA
        | 19, hA => exact step239 hp W he hA
        | 20, hA => exact step204 hp W he hA
        | 21, hA => exact step210 hp W he hA
        | 22, hA => exact step254 hp W he hA
        | 23, hA => exact step259 hp W he hA
        | 24, hA => exact step228 hp W he hA
        | 25, hA => exact step280 hp W he hA
        | j + 26, hA => exact step284 hp W he hA
      refine Eventually.bind hG fun st' h' => ?_
      rcases h' with h' | ⟨j', g', hA', hμ⟩
      · exact .done _ h'
      · exact ih j' g' st' (by omega) hA'
  exact step _ 0 _ _ (Nat.lt_succ_self _) (entry_at he)

/-- **Any stop**: no bound on the entries is needed, a table's mask being a word in memory. -/
theorem fallibleFor_any (h : FallibleKept rt S) (lim : Nat) : FallibleFor AtStop lim rt S :=
  fun σ m hm ↦ h σ m hm.1

/-- The entries of a table fit a word. -/
theorem items_word {K V : Type} [DecidableEq K] {size : Nat} {E : DataMem → BitVec 64 → K → V → Prop}
    {hash : K → Nat} {ps : List (Label × List UInt8)} {extra : MachineData → Prop} {n : Nat} {σ : RtState}
    {ctrl : BitVec 64} {t : RawTable K V} {mp : K → Option V} {m : MachineData}
    (h : TablePre size E hash ps extra rt n σ ctrl t mp m) : t.items ≤ 2 ^ 64 :=
  Nat.le_of_lt (lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.2.2.1.items) (by decide))

end

end ProverX64V3Clmul.Hash
