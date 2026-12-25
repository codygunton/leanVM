module

public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy

/-!
# The call sites of `__rust_alloc_zeroed` (x86-64)

`RustAllocZeroedSpec` takes an alignment of at most `16` where the alignment is at most the size.
The pinned prover calls `__rust_alloc_zeroed` at three sites, `callq` at a literal alignment:
`Witness::prove`'s with `8` (`ZeroedSiteWitness.lean`), and two of
`recursive_prover_with_prepared_basis` with `1` (`ZeroedSiteWhir.lean`). Each site's lemma walks the
pinned code from a directive before the call, and gives the call's register facts (`ZeroedCall`)
and its positive size from the code alone.

- `Frame m n`: the 8 bytes below RSP (the call's return slot) and the `n` bytes from RSP are data
  memory that does not wrap around, all that a walk to a site needs of the machine;
- `ZeroedCall k i m st`: from `m`, the machine `st` is at the callee's entry, to return to
  directive `i` of the code at `k`, with the register facts `RustAllocZeroedSpec` asks for;
- `ZeroedCall.step`: under `RustAllocZeroedSpec` the call returns with its postcondition. Besides
  the site's facts it takes the runtime's state (`RtPre`) and the clear direction flag alone.
-/

namespace ProverX64V3Clmul.Runtime.ZeroedSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The 8 bytes below RSP and the `n` bytes from RSP are data memory that does not wrap around. -/
def Frame (m : MachineData) (n : Nat) : Prop :=
  8 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + n ≤ 2 ^ 64 ∧
    Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) (n + 8)

/-- A walk's start: region 0 is `Frame`'s bytes, RSP 8 bytes into it, every other register its
atom. -/
def siteS (n : Nat) : SState := init [n + 8] [(.rsp, .ptr 0 8)]

/-- The environment of `siteS`, for a call that returns to directive `i` of the code at `k`. -/
abbrev siteEnv [Host] (k i n : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(rspOf m - BitVec.ofNat 64 8, n + 8)] (fun _ ↦ 0)
    (Host.addrOf (k + i)).toBitVec

/-- **At a call of `__rust_alloc_zeroed`**, reached from `m`: the callee's entry, the return address
of directive `i`, RSP 8 below, the direction flag kept, the alignment (RSI) a power of two, and at
most `16` where it is at most the size (RDI). -/
structure ZeroedCall [Host] (k i : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! rustAllocZeroedLabel
  ret : retOf st.data = Host.addrOf (k + i)
  rsp : rspOf st.data = rspOf m - BitVec.ofNat 64 8
  df : st.data.df = m.df
  pow : PowTwo (reg st.data .rsi).toNat
  align : (reg st.data .rsi).toNat ≤ (reg st.data .rdi).toNat → (reg st.data .rsi).toNat ≤ 16

end

public section

variable [Host] {k i n : Nat} {m : MachineData} {st : MachineState}

theorem siteEnv_wf (h : Frame m n) : (siteEnv k i n m).WFRo := by
  obtain ⟨h8, hnw, hmap⟩ := h
  have key : ∀ (r : Nat) (b : BitVec 64) (s : Nat),
      (siteEnv k i n m).regions[r]? = some (b, s) →
        r = 0 ∧ b = rspOf m - BitVec.ofNat 64 8 ∧ s = n + 8 := by
    intro r b s hr
    cases r with
    | zero => cases hr; exact ⟨rfl, rfl, rfl⟩
    | succ r => simp at hr
  have hlo : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr h8)
  refine Env.WF.toWFRo ⟨fun r b s hr ↦ ?_, fun r b s hr j hj ↦ ?_, fun r r' b b' s s' hne hr hr' ↦ ?_⟩
  · obtain ⟨-, rfl, rfl⟩ := key r b s hr
    rw [hlo]
    omega
  · obtain ⟨-, rfl, rfl⟩ := key r b s hr
    exact hmap j hj
  · exact absurd ((key r b s hr).1.trans (key r' b' s' hr').1.symm) hne

theorem siteS_match : Match (siteEnv k i n m) (siteS n) m := by
  refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
  show rspOf m = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 8
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 by decide, BitVec.sub_add_cancel]

/-- **A walk's call leaf** with the literal alignment `1` or `8` is a `ZeroedCall`. -/
theorem ZeroedCall.of_leaf {S : SState} (hm : Match (siteEnv k i n m) S st.data)
    (hpc : Stop.Ok (siteEnv k i n m) k st (.call rustAllocZeroedLabel i))
    (hsp : S.reg .rsp = some (.ptr 0 0)) {a : Nat} (ha : a = 1 ∨ a = 8)
    (hsi : S.reg .rsi = some (.lit a)) : ZeroedCall k i m st := by
  have hs : (reg st.data .rsi).toNat = a := by
    rw [show reg st.data .rsi = BitVec.ofNat 64 a from hm.regs .rsi _ hsi]
    rcases ha with rfl | rfl <;> rfl
  have hr : rspOf st.data = rspOf m - BitVec.ofNat 64 8 + BitVec.ofInt 64 0 :=
    hm.regs .rsp _ hsp
  refine ⟨hpc.1, hpc.2, by rw [hr]; exact BitVec.add_zero _, hm.df, ?_, fun _ ↦ by omega⟩
  rw [hs]
  rcases ha with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩

/-- **The call at a site**, under `RustAllocZeroedSpec`: from the runtime's state at the call, the
machine returns to directive `i`, RSP restored, with the contract's postcondition. -/
theorem ZeroedCall.step (h : ZeroedCall k i m st) (hpos : 0 < (reg st.data .rdi).toNat)
    (hdf : m.df = false) {rt : Runtime} {S : Nat} (hspec : RustAllocZeroedSpec rt S) {σ : RtState}
    (hrt : RtPre rt S σ st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + i) ∧
      rspOf st'.data = rspOf m ∧
      (∃ σ', Allocated rt S σ σ' st.data st'.data (reg st'.data .rax) (reg st.data .rdi).toNat
          (fun p ↦ p.toNat % (reg st.data .rsi).toNat = 0) ∧
        (reg st'.data .rax ≠ 0 → BytesAt st'.data.dmem (reg st'.data .rax)
          (List.replicate (reg st.data .rdi).toNat 0))) ∧ st'.data.df = false) st :=
  (Spec.apply (hspec σ) h.pc ⟨hrt, hpos, h.pow, h.align, h.df.trans hdf⟩).mono
    fun _ ⟨hpc, hsp, hq⟩ ↦ ⟨hpc.trans h.ret,
      by rw [hsp, h.rsp]; exact BitVec.sub_add_cancel _ _, hq⟩

end

#guard_axioms ZeroedCall.of_leaf
#guard_axioms ZeroedCall.step

end ProverX64V3Clmul.Runtime.ZeroedSite
