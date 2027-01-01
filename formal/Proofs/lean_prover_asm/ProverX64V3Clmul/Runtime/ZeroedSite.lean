module

public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule

/-!
# The call sites of `__rust_alloc_zeroed` (x86-64)

`RustAllocZeroedSpec` takes an alignment of at most `16` where the alignment is at most the size.
The pinned prover calls `__rust_alloc_zeroed` at three sites, `callq` at a literal alignment:
`Witness::prove`'s with `8` (`ZeroedSiteWitness.lean`), and two of
`recursive_prover_with_prepared_basis` with `1` (`ZeroedSiteWhir.lean`). Each site's lemma walks the
pinned code from a directive before the call, and gives the call's register facts (`ZeroedCall`)
and the request's bounds (`ZeroedRequest`) from the code alone.

- `Frame m n`: the 8 bytes below RSP (the call's return slot) and the `n` bytes from RSP are data
  memory that does not wrap around, all that a walk to a site needs of the machine;
- `ZeroedCall k i m st`: from `m`, the machine `st` is at the callee's entry, to return to
  directive `i` of the code at `k`, with the register facts `RustAllocZeroedSpec` asks for;
- `ZeroedRequest st bytes align`: the wrapper's entry `st` asks for `bytes` bytes at alignment
  `align`, a positive size, a power of two, `align ∣ bytes`, `bytes + align ≤ 2 ^ 63` (a layout's
  bound), and at most `16` where it is at most the size;
- `zeroedWrapperRequestAt site bytes align`: the contract's text, for every entry that `site`
  reaches. It is false of a `site` from which a later call of the wrapper asks for another size, so
  the sites prove `zeroedWrapperRequestFirstAt`, the same for the first entry only
  (`zeroedWrapperRequestAt_of_first`: the first entry's bound is the contract's where no entry
  follows, `NoLaterEntry`);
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

/-- **The request at a wrapper's entry** `st`: `bytes` (RDI) at alignment `align` (RSI), a positive
size, a power of two, the size a multiple of it, `bytes + align ≤ 2 ^ 63` (a `Layout`'s bound),
and an alignment of at most the size is at most `16` (the route of `calloc`). -/
def ZeroedRequest (st : MachineState) (bytes align : Nat) : Prop :=
  (reg st.data .rdi).toNat = bytes ∧ (reg st.data .rsi).toNat = align ∧ 0 < bytes ∧
    PowTwo align ∧ bytes % align = 0 ∧ bytes + align ≤ 2 ^ 63 ∧ (align ≤ bytes → align ≤ 16)

/-- **C12.04's text**: every entry of `__rust_alloc_zeroed` that `site` reaches has the request
`ZeroedRequest`. It cannot be proved of a state whose run later calls the wrapper again with
another request (the entry of a later call is reached as well): see `zeroedWrapperRequestFirstAt`. -/
def zeroedWrapperRequestAt [Host] (site : MachineState) (bytes align : Nat) : Prop :=
  ∀ callee : MachineState,
    Eventually (step1 Host.exe) (· = callee) site →
    callee.pc = Kraken.label! rustAllocZeroedLabel → ZeroedRequest callee bytes align

/-- **The first entry** of `__rust_alloc_zeroed` that `site` reaches has the request
`ZeroedRequest`: `callee` is reached by a run that enters the wrapper only at `callee` (a state at
the wrapper's entry takes no step). -/
def zeroedWrapperRequestFirstAt [Host] (site : MachineState) (bytes align : Nat) : Prop :=
  ∀ callee : MachineState,
    Eventually (fun (s : MachineState) (P : MachineState → Prop) ↦
      s.pc ≠ Kraken.label! rustAllocZeroedLabel ∧ _root_.step1 Host.exe s P) (· = callee) site →
    callee.pc = Kraken.label! rustAllocZeroedLabel → ZeroedRequest callee bytes align

/-- No state at the wrapper's entry that `site` reaches differs from `site`: the run does not
enter the wrapper again. -/
def NoLaterEntry [Host] (site : MachineState) : Prop :=
  ∀ callee : MachineState, Eventually (step1 Host.exe) (· = callee) site →
    callee.pc = Kraken.label! rustAllocZeroedLabel → callee = site

end

public section

variable [Host] {k i n : Nat} {m : MachineData} {st : MachineState}

/-- A wrapper's entry with the request is the first entry that it reaches. -/
theorem zeroedFirst_of_entry {bytes align : Nat}
    (hpc : st.pc = Kraken.label! rustAllocZeroedLabel) (h : ZeroedRequest st bytes align) :
    zeroedWrapperRequestFirstAt st bytes align := by
  intro callee he _
  cases he with
  | done _ hs =>
    obtain rfl : st = callee := hs
    exact h
  | step _ mid_p ht _ => exact absurd hpc ht.1

/-- The request of the first entry is the entry's. -/
theorem ZeroedRequest.of_first {bytes align : Nat}
    (hpc : st.pc = Kraken.label! rustAllocZeroedLabel)
    (h : zeroedWrapperRequestFirstAt st bytes align) : ZeroedRequest st bytes align :=
  h st (.done _ rfl) hpc

/-- Where the run does not enter the wrapper again, the first entry's request is the contract's. -/
theorem zeroedWrapperRequestAt_of_first {bytes align : Nat}
    (hpc : st.pc = Kraken.label! rustAllocZeroedLabel) (hn : NoLaterEntry st)
    (h : zeroedWrapperRequestFirstAt st bytes align) : zeroedWrapperRequestAt st bytes align := by
  intro callee he hc
  obtain rfl := hn callee he hc
  exact ZeroedRequest.of_first hpc h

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

/-- **A walk's call leaf**, RDI the value `v` and RSI the literal alignment `1` or `8`, with the
size's bounds, has the request: the first entry's, as the leaf is the wrapper's entry. -/
theorem zeroedFirst_of_leaf {S : SState} {env : Env} (hm : Match env S st.data)
    (hpc : st.pc = Kraken.label! rustAllocZeroedLabel) {a : Nat} (ha : a = 1 ∨ a = 8)
    (hsi : S.reg .rsi = some (.lit a)) {v : Sym} (hdi : S.reg .rdi = some v)
    (hpos : 0 < (v.eval env).toNat) (hmod : (v.eval env).toNat % a = 0)
    (hle : (v.eval env).toNat + a ≤ 2 ^ 63) :
    zeroedWrapperRequestFirstAt st (reg st.data .rdi).toNat a := by
  have hd : reg st.data .rdi = v.eval env := hm.regs .rdi v hdi
  have hs : (reg st.data .rsi).toNat = a := by
    rw [show reg st.data .rsi = BitVec.ofNat 64 a from hm.regs .rsi _ hsi]
    rcases ha with rfl | rfl <;> rfl
  refine zeroedFirst_of_entry hpc ⟨rfl, hs, by rw [hd]; exact hpos, ?_, by rw [hd]; exact hmod,
    by rw [hd]; exact hle, fun _ ↦ by rcases ha with rfl | rfl <;> decide⟩
  rcases ha with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨3, rfl⟩

/-- **The call at a site**, under `RustAllocZeroedSpec`: from the runtime's state at the call, the
machine returns to directive `i`, RSP restored, with the contract's postcondition. -/
theorem ZeroedCall.step (h : ZeroedCall k i m st) (hpos : 0 < (reg st.data .rdi).toNat)
    (hal : (rspOf m).toNat % 16 = 0) (hdf : m.df = false) {rt : Runtime} {S : Nat} (hspec : RustAllocZeroedSpec rt S) {σ : RtState}
    (hrt : RtPre rt S σ st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + i) ∧
      rspOf st'.data = rspOf m ∧
      (∃ σ', Allocated rt S σ σ' st.data st'.data (reg st'.data .rax) (reg st.data .rdi).toNat
          (fun p ↦ p.toNat % (reg st.data .rsi).toNat = 0) Host.refuses ∧
        (reg st'.data .rax ≠ 0 → BytesAt st'.data.dmem (reg st'.data .rax)
          (List.replicate (reg st.data .rdi).toNat 0))) ∧ st'.data.df = false) st :=
  (Spec.apply (hspec σ) h.pc ⟨hrt, hpos, h.pow, h.align, .of (by
      have := (rspOf m).isLt
      rw [h.rsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega) (h.df.trans hdf)⟩).mono
    fun _ ⟨hpc, hsp, hq⟩ ↦ ⟨hpc.trans h.ret,
      by rw [hsp, h.rsp]; exact BitVec.sub_add_cancel _ _, hq⟩

end

#guard_axioms zeroedFirst_of_entry
#guard_axioms ZeroedRequest.of_first
#guard_axioms zeroedWrapperRequestAt_of_first
#guard_axioms ZeroedCall.of_leaf
#guard_axioms zeroedFirst_of_leaf
#guard_axioms ZeroedCall.step

end ProverX64V3Clmul.Runtime.ZeroedSite
