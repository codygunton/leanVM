module

public import ProverAsm.Bus.X64.Sort.IpnUE.Walks
public import ProverAsm.Bus.X64.Sort.IpnKey.Table
public import ProverAsm.Heavy

/-!
# `ipnsort<(usize, F192)>`'s contract

`ipnsort_nostop`: given its `quicksort`'s contract for limits up to `127` with the same stack, the ingested code placed on
the host returns, the slice sorted. `ipnsort_at`: for one list and the limits that it asks. The cuts are `IpnKey`'s table, the reverse's after `fin`: `rv` by its offset
`32 k` (ghost 24).
-/

namespace ProverAsm.Bus.X64.Sort.IpnUE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- An element: `(usize, F192)`. -/
abbrev T := Nat × LeanVM.Parameters.E

/-! ## The reverse's offsets -/

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x 4#64 = x <<< 4 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x 5#64 = x <<< 5 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

section
variable [Kraken.Labels] {E : Env}


/-- The reverse's end offset. -/
theorem ev_endS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 32 * n < 2 ^ 64) :
    endS.eval E = BitVec.ofNat 64 (32 * (n / 2)) := by
  show BinOp.apply .and .W64 (BinOp.apply .shl .W64 (E.vars 4) (BitVec.ofNat 64 4))
    (BitVec.ofNat 64 18446744073709551584) = _
  rw [shl4, h4]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, show 18446744073709551584 % 2 ^ 64 = 2 ^ 64 - 2 ^ 5 by decide,
    KeyRev.and_neg_pow _ 5 (by decide) (Nat.mod_lt _ (by decide))]
  simp only [Width.bits] at *
  omega

/-- The last element's offset. -/
theorem ev_lastS {n : Nat} (h4 : E.vars 4 = BitVec.ofNat 64 n) (hn : 32 * n < 2 ^ 64) (h1 : 1 ≤ n) :
    lastS.eval E = BitVec.ofNat 64 (32 * (n - 1)) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
    (BinOp.apply .shl .W64 (E.vars 4) (BitVec.ofNat 64 5)) = _
  rw [shl5, h4]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  simp only [Width.bits] at *
  omega

end

/-- **The reverse's code**, its walks checked by the kernel. -/
def revCode : KeyRev.RevCode key scanCode where
  h8 := by decide
  rvI := 43
  rvR := [(.rax, .var 23), (.rcx, .var 24), (.rsi, .var 25)]
  endS := endS
  lastS := lastS
  ev_endS _ _ h4 hn := ev_endS h4 hn
  ev_lastS _ _ h4 hn h1 := ev_lastS h4 hn h1
  wFin := ⟨_, _, wFin, okFinRet, wwFin0, okFinRv, wwFin1⟩
  wRv := ⟨_, _, wRv, okRvRv, wwRv0, swapW0, okRvRet, wwRv1, swapW1⟩

/-! ## The contract -/

/-- The reverse's cut. -/
def tail : Nat → Cut2 := fun _ => revCode.rv

/-- The reverse's measure, by its offset `32 k`. -/
def tμ : Nat → (Nat → BitVec 64) → MachineData → Nat := fun _ g _ => 2 ^ 64 - (g 24).toNat

/-- The reverse's facts. -/
def tfact (rt : Runtime) (σ : RtState) (xs : List T) (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop :=
  fun _ => KeyRev.PRv key rt σ xs m0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step {L : Nat} (hq : QuicksortS NoStop quicksortUsizeELabel rt S UsizeEAt 32 (fun x y ↦ x.1 ≤ y.1) L)
    (hL : ∀ E : Env, E.vars 4 = BitVec.ofNat 64 xs.length → (limS.eval E).toNat % 2 ^ 32 ≤ L)
    (hp : Placed code k) (hpre : Pre elem rt S σ xs m0) (n : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : AtP elem k S xs m0 (node elem tail n) (fact elem rt σ xs m0 (tfact rt σ xs m0) n) g st) :
    Eventually (step1 Host.exe) (NextS NoStop elem k S rt σ xs m0 tail (tfact rt σ xs m0) tμ (μ tμ n g st.data)) st := by
  have h24 : ∀ g' : Nat → BitVec 64, (g' 24).toNat < 2 ^ 64 := fun g' => (g' 24).isLt
  match n, hA with
  | 0, hA | 1, hA | 2, hA => exact scan_cut_step (C := elem) (Cd := scanCode) hq hL hp hpre (Nat.zero_le S) (by decide) hA
  | 3, hA =>
    exact Eventually.mono (KeyRev.fin_step revCode hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h⟩ => ⟨4, g', h, by show 2 ^ 64 - _ < 2 ^ 65; omega⟩
  | n + 4, hA =>
    exact Eventually.mono (KeyRev.rv_step revCode hp hpre hA) fun st' h =>
      h.imp id fun ⟨g', h, hl⟩ => ⟨4, g', h, by show 2 ^ 64 - _ < 2 ^ 64 - _; have := h24 g'; omega⟩

/-- **`ipnsort<(usize, F192)>` of `xs` returns, the slice sorted**, given its `quicksort`'s for limits up to `L`. -/
theorem ipnsort_at {L : Nat} (hp : Placed code k) (hq : QuicksortS NoStop quicksortUsizeELabel rt S UsizeEAt 32 (fun x y ↦ x.1 ≤ y.1) L)
    (hL : ∀ E : Env, E.vars 4 = BitVec.ofNat 64 xs.length → (limS.eval E).toNat % 2 ^ 32 ≤ L) :
    SpecS NoStop (Kraken.label! ipnsortUsizeELabel) (SortPre rt S σ UsizeEAt 32 21 xs)
      (SortPost rt S σ UsizeEAt 32 (List.Pairwise fun x y ↦ x.1 ≤ y.1) xs) := by
  intro m0 hpre
  have hl : Kraken.label! ipnsortUsizeELabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact table_spec (Cd := scanCode) hp hpre (Nat.zero_le S) (cut_step hq hL hp hpre)

/-- **`ipnsort<(usize, F192)>` returns, the slice sorted**, given its `quicksort`'s for limits up to `127`. -/
theorem ipnsort_nostop (hp : Placed code k) (hq : QuicksortS NoStop quicksortUsizeELabel rt S UsizeEAt 32 (fun x y ↦ x.1 ≤ y.1) 127) :
    SortS NoStop ipnsortUsizeELabel rt S UsizeEAt 32 21 (List.Pairwise fun x y ↦ x.1 ≤ y.1) :=
  fun _ _ => ipnsort_at hp hq fun E _ => lim_le E

end

end

#guard_axioms ipnsort_nostop

end ProverAsm.Bus.X64.Sort.IpnUE
