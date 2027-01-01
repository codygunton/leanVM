module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverX64V3Clmul.Runtime.ZeroedSiteJoin
public meta import ProverX64V3Clmul.Runtime.ZeroedSiteJoin
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# R13 across `AdditiveNttF64::standard`, at the first site of the WHIR prover (x86-64)

`StandardPost` has no register clause of its own, but its `RtPost` has `SavedOff`: the callee-saved
registers are kept (`standard_return`). R13 is set to `1` at directive `4636`, `standard` is called at
`4654`, and `whir_site_shift_from_standard` needs R13 `1` at `4655`.

- `whir_to_standard`: from `4636`, the machine leaves for `.L…_741` or calls `standard` with R13 `1`;
- `whir_site_shift_via_standard`: with `standard`'s contract, and `StandardPre` at the call (with the frame not
  the runtime's), the first site's call of `__rust_alloc_zeroed` has its request, or the machine takes
  one of the exits, or stops in `standard`.

In both, `standard`'s contract has for a condition `q` the stop `AllocStopIf q`: where `q` holds, a failed allocation.
-/

namespace ProverX64V3Clmul.Runtime.ZeroedSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis
open ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- `siteS n`, with the fact that the address `rsp + 2864` is 16-aligned (`alignFactAt`): the stack slot of
the aligned `vmovdqa` at `4638`. -/
def siteSA (n : Nat) : SState :=
  ((siteS n).withBound (alignFactAt 0 2872 16).1 (alignFactAt 0 2872 16).2).setVReg .mm9
    (mkLanes 8 (.vreg .mm9))

sym_walk wToStandard := run code [] [] 4636 (siteSA 2880)

end

public section

variable [Host] {k : Nat} {m : MachineData} {st : MachineState}

/-- `siteSA`'s match, where `rsp + 2864` is 16-aligned. -/
theorem siteSA_match {i n : Nat} (hal : (rspOf m + BitVec.ofNat 64 2864) &&& BitVec.ofNat 64 15 = 0) :
    Match (siteEnv k i n m) (siteSA n) m := by
  refine Match.withVReg (siteS_match.withBound ?_) .mm9 (vecOk_vreg _)
  show (BinOp.apply .and .W64 ((rspOf m - BitVec.ofNat 64 8) + BitVec.ofInt 64 2872)
    (BitVec.ofNat 64 15)).toNat < 1
  have h : (rspOf m - BitVec.ofNat 64 8) + BitVec.ofInt 64 2872 = rspOf m + BitVec.ofNat 64 2864 := by
    rw [show BitVec.ofInt 64 2872 = BitVec.ofNat 64 2872 by decide, BitVec.sub_eq_add_neg,
      BitVec.add_assoc]
    congr 1
  simp only [BinOp.apply, low_W64, ext_W64, h, hal]
  decide

/-- A walk's state keeps the frame mapped from the return slot. -/
theorem mapped_of_match {S : SState} {j n : Nat} (hf : Frame m n)
    (hm : Match (siteEnv k j n m) S st.data) :
    Mapped st.data.dmem (rspOf m - BitVec.ofNat 64 8) (n + 8) := by
  have hb : (siteEnv k j n m).regions[0]? = some (rspOf m - BitVec.ofNat 64 8, n + 8) := rfl
  intro x hx
  rw [hm.mem 0 _ _ hb x hx, memByte_eq_ro (siteEnv_wf hf) hb hx]
  rfl

/-- **`standard` returns** with the callee-saved registers and the bytes that the runtime did not own,
or the machine stops as `standard`'s contract says. -/
theorem standard_return {q : Prop} {rt : Runtime} {S : Nat} (hspec : ∀ σ dim, SpecOrAllocIf q (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim)) {s : MachineState}
    {σ : RtState} {dim : Nat} (hpc : s.pc = Kraken.label! standardLabel)
    (hpre : StandardPre rt S σ dim s.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧
      SavedOff (fun p ↦ σ.own p ∨ False) s.data st.data) ∨ AllocStopIf q st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  refine (hspec σ dim m hpre).mono fun st h ↦ h.imp (fun ⟨a, b, c⟩ ↦ ⟨a, b, ?_⟩) id
  obtain ⟨σ', ev, tb, hr, -⟩ := c
  exact hr.1

/-- **From directive `4636`**, which sets R13, with the stack slot at `rsp + 2864` 16-aligned: the exits
`.L…_1521` and `.L…_741`, or the call of `standard` with R13 `1`, RSP 8 below the frame's top and the
frame mapped. -/
theorem whir_to_standard (hp : Placed code k) (hf : Frame st.data 2880)
    (hal : (rspOf st.data + BitVec.ofNat 64 2864) &&& BitVec.ofNat 64 15 = 0)
    (hpc : st.pc = Host.addrOf (k + 4636)) :
    Eventually (step1 Host.exe) (fun st1 ↦
      st1.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1521" ∨
      st1.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_741" ∨
      (st1.pc = Kraken.label! standardLabel ∧ retOf st1.data = Host.addrOf (k + 4655) ∧
        rspOf st1.data = rspOf st.data - 8#64 ∧ reg st1.data .r13 = BitVec.ofNat 64 1 ∧
        Mapped st1.data.dmem (rspOf st.data - BitVec.ofNat 64 8) (2880 + 8))) st :=
  walk_then hp wToStandard (siteEnv_wf (k := k) (i := 4655) hf) ⟨trivial, trivial, trivial, rfl, trivial⟩
    hpc (siteSA_match hal)
    ⟨fun _ ⟨_, _, h⟩ ↦ .done _ (.inl h), fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun _ ⟨_, _, h⟩ ↦ .done _ (.inr (.inl h)),
      fun st1 ⟨hm, _, h⟩ ↦ .done _ (.inr (.inr ⟨h.1, h.2, by
        rw [show rspOf st1.data = _ from hm.regs .rsp _ rfl]; exact BitVec.add_zero _,
        hm.regs .r13 (.lit 1) rfl, mapped_of_match hf hm⟩)), trivial⟩

/-- **The first site from directive `4636`**: the exits, a stop in `standard`, the panic of a shift by `63`, or the
call of `__rust_alloc_zeroed` with alignment `1`, the wrapper's entry with its request. It takes
`standard`'s contract, and of the call of `standard` its `StandardPre` and that the runtime does not own the
frame. R13 across the call is `standard`'s (`standard_return`), not a premise. -/
theorem whir_site_shift_via_standard {q : Prop} {rt : Runtime} {S : Nat} (hspec : ∀ σ dim, SpecOrAllocIf q (Kraken.label! standardLabel) (StandardPre rt S σ dim) (StandardPost rt S σ dim))
    (hp : Placed code k) (hf : Frame st.data 2880)
    (hal : (rspOf st.data + BitVec.ofNat 64 2864) &&& BitVec.ofNat 64 15 = 0)
    (hpc : st.pc = Host.addrOf (k + 4636))
    (hpre : ∀ st1 : MachineState, st1.pc = Kraken.label! standardLabel →
      retOf st1.data = Host.addrOf (k + 4655) → rspOf st1.data = rspOf st.data - 8#64 →
      Mapped st1.data.dmem (rspOf st.data - BitVec.ofNat 64 8) (2880 + 8) →
      ∃ (σ : RtState) (dim : Nat), StandardPre rt S σ dim st1.data ∧
        ∀ x < 2880 + 8, ¬ σ.own (rspOf st.data - BitVec.ofNat 64 8 + BitVec.ofNat 64 x)) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1521" ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_741" ∨ AllocStopIf q st' ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1312" ∨
      st'.pc = Kraken.label! rustAllocLabel ∨
      st'.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_1340" ∨
      ∃ m' : MachineData, ZeroedCall k 4888 m' st' ∧
        zeroedWrapperRequestFirstAt st' (reg st'.data .rdi).toNat 1) st := by
  refine eventually_trans _ _ _ st (whir_to_standard hp hf hal hpc) ?_
  rintro st1 (h | h | ⟨hpc1, hret, hrsp, h13, hmap⟩)
  · exact .done _ (.inl h)
  · exact .done _ (.inr (.inl h))
  obtain ⟨σ, dim, hpre1, hown⟩ := hpre st1 hpc1 hret hrsp hmap
  refine eventually_trans _ _ _ st1 (standard_return hspec hpc1 hpre1) ?_
  rintro st2 (⟨hpc2, hrsp2, hsaved⟩ | hstop)
  · have hr2 : rspOf st2.data = rspOf st.data := by rw [hrsp2, hrsp, BitVec.sub_add_cancel]
    have h13' : reg st2.data .r13 = BitVec.ofNat 64 1 := (hsaved.1 .r13 rfl).trans h13
    have hf2 : Frame st2.data 2464 := by
      refine ⟨by rw [hr2]; exact hf.1,
        by rw [hr2]; exact Nat.le_trans (Nat.add_le_add_left (by decide) _) hf.2.1, fun x hx ↦ ?_⟩
      rw [hr2]
      exact hsaved.2 _ (fun hh ↦ hh.elim (hown x (by omega)) False.elim) (hmap x (by omega))
    exact (whir_site_shift_from_standard hp hf2 (hpc2.trans hret) h13').mono
      fun _ h ↦ .inr (.inr (.inr h))
  · exact .done _ (.inr (.inr (.inl hstop)))

end

#guard_axioms siteSA_match
#guard_axioms mapped_of_match
#guard_axioms standard_return
#guard_axioms whir_to_standard
#guard_axioms whir_site_shift_via_standard

end ProverX64V3Clmul.Runtime.ZeroedSite
