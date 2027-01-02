module

public import ProverAsm.Whir.Rec.Commit.SumEnd
import all ProverAsm.Whir.Rec.Commit.Walks5
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# A level's next commitment: the block of the threads' slots

- `topo_readOk`: `TOPOLOGY` as a region that a walk reads, with the two thread counts.
- `slots_call` (2842 to `posix_memalign`): the size `128 · T` does not overflow, as the threads are few.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ghosts of the slots' allocation: the thread counts, the scalars of the polynomial, `TOPOLOGY`, the GOT slot of `posix_memalign`. -/
def gO [Kraken.Labels] (m0 : MachineData) (perf eff size : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | 28 => BitVec.ofNat 64 size
  | 30 => addrOf topologyLabel
  | 31 => gotAddr "posix_memalign"
  | _ => 0

/-- The ranges that the walk writes. -/
def limO0 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 408, 424), (0, 1512, 1528), (0, 3144, 3152)]

end

public section

/-- The code's `T · 128`. -/
theorem shl_seven {n : Nat} (h : n < 2 ^ 57) : BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * n) := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, h7]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 n <<< 7).toNat = _
  rw [BitVec.toNat_shiftLeft, nat64 (n := n) (by omega), nat64 (n := 128 * n) (by omega), Nat.shiftLeft_eq, show (2 : Nat) ^ 7 = 128 from rfl, Nat.mul_comm]
  exact Nat.mod_eq_of_lt (by omega)

/-- The code's test of a number above a bound. -/
theorem above {n b : Nat} (hb : b < 2 ^ 64) (h : n ≤ b) : ((!CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 b)) && (!CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 b))) = false := by
  rw [ProverAsm.Commit.X64.Keep.ult_nat (by omega) hb, ProverAsm.Commit.X64.Keep.eq_nat (by omega) hb]
  rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k size : Nat} {st s0 : MachineState}

/-- **`TOPOLOGY` at a cut**: the two thread counts, and a region that a walk may read. -/
theorem topo_readOk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) {f : Nat} (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own st.data) :
    (∃ perf eff, WordAt st.data.dmem (addrOf topologyLabel) 8 perf ∧ WordAt st.data.dmem (addrOf topologyLabel + 8#64) 8 eff ∧ WordAt st.data.dmem (addrOf topologyLabel + 16#64) 4 0 ∧ T = perf + eff ∧ 1 ≤ T) ∧
      ReadOk S 8 m0 st.data.dmem (addrOf topologyLabel, 20) ∧ Apart (addrOf topologyLabel) 20 (gotAddr "posix_memalign") 8 := by
  obtain ⟨perf, eff, t1, t2, t3, t4, t5⟩ : TopologyAt T st.data.dmem := hk.ready.1.1
  have htm : ∀ {q}, InRange (addrOf topologyLabel) topoBytes q → PoolByte σ T pool wp cell sc m0 q := fun hq ↦ .inl (.inr (.inl hq))
  have hg : GotSlots σ' st.data.dmem := by
    obtain ⟨freed, -, hD, -⟩ := hk.run
    exact hD.1.2.2
  refine ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, ⟨Nat.zero_lt_succ _, H.wraps.1, fun i hi ↦ ?_, fun q hq ↦ ⟨(H.poolByte (htm hq)).1, fun hq' ↦ ?_⟩⟩, ?_⟩
  · have hi : i < 20 := hi
    by_cases h8 : i < 8
    · exact t1.1 i h8
    · by_cases h16 : i < 16
      · have := t2.1 (i - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
      · have := t3.1 (i - 16) (by omega)
        rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq'
    exact (hAr.still i hi).2.1 (htm hq)
  · refine Fragment.apart_of_disjoint (by decide) (by decide) H.wraps.1 (hg.1 "posix_memalign" (by decide)).2.1 fun q hq hq' ↦ ?_
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq'
    exact H.got _ (.inl (.inr (.inl hq))) _ (by decide) i hi (inRange_self (by decide))

/-- **From 2842 to the call of `posix_memalign`** for `T` slots of 128 bytes. -/
theorem slots_call (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data) (w512 : FrWord m0 512 size st.data)
    (hpc : st.pc = Host.addrOf (k + 2842)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own (recFrame + 8) σ' lines' own (frOf limO0) st'.data → st'.pc = Kraken.label! "posix_memalign" →
      retOf st'.data = Host.addrOf (k + 2880) → Reaches s0 st' → reg st'.data .rdi = fr m0 3136 → reg st'.data .rsi = 128#64 → reg st'.data .rdx = BitVec.ofNat 64 (128 * T) → reg st'.data .rbx = 128#64 →
      reg st'.data .r12 = BitVec.ofNat 64 size → reg st'.data .r14 = BitVec.ofNat 64 (128 * T) → reg st'.data .r15 = BitVec.ofNat 64 T → (∃ perf eff, T = perf + eff ∧ reg st'.data .r13 = BitVec.ofNat 64 perf ∧
        reg st'.data .rbp = BitVec.ofNat 64 eff) → FrWord m0 400 (fr m0 496).toNat st'.data → FrWord m0 408 (fr m0 2104).toNat st'.data → FrWord m0 1504 (fr m0 400).toNat st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hT : T < 2 ^ 56 := hE.few.2.2
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, hap⟩ := topo_readOk H hAr hk
  obtain ⟨hro2, hgw⟩ := got_readOk hE H hk (l := "posix_memalign") (by decide)
  have hA : Reads atO0 recFrame 8 S m0 st.data.dmem (gO m0 perf eff size) [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] := by
    refine ⟨rfl, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hro1
    · obtain rfl := List.mem_singleton.mp hr
      exact hro2
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 T := by rw [ProverAsm.Commit.X64.Keep.add_nat, t4, Nat.add_comm]
  have e2 : BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * T) := by rw [e1, shl_seven (by omega)]
  have z : ∀ b, CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 (128 * T)) (BitVec.ofNat 64 (128 * T))) (BitVec.ofNat 64 0) = b → b = false := fun b h ↦ by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    rw [ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide)] at h
    rw [← h]
    exact decide_eq_false (by omega)
  refine ro_walk H hAr hA hk hS hp wO0 hpc ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ hr ?_
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA.eval_ptr (k := k) 0]
    exact hk.rsp.trans (by unfold slot; simp)
  · intro w hw hw0
    simp only [atO0, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · exact ⟨rfl, by decide, word_nat w512⟩
    all_goals exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atO0, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl) | rfl | rfl | rfl
    · exact absurd rfl hw0
    · intro i hi
      have := known_word (d := st.data) hgw hi
      show st.data.dmem.get? (gotAddr "posix_memalign" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := st.data) (word_nat t1) hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := st.data) (word_nat t2) hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      show st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · intro q hq
    simp only [atO0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · exact fun p hp' ↦ absurd hp' List.not_mem_nil
  · exact ⟨trivial, trivial, rfl, trivial⟩
  refine ⟨fun _ hl _ ↦ ?_, fun _ hl _ ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · exfalso
    have h := hl.2.1.1
    simp only [Sym.eval, SBool.eval] at h
    have f : ∀ j, (atO0.envAt k (gO m0 perf eff size) st.data).vars j = gO m0 perf eff size j := fun _ ↦ rfl
    simp only [f, gO] at h
    rw [e2, e1, above (by decide) (by omega), above (by decide) (by omega)] at h
    revert h
    decide
  · exact absurd (z true (by have h := hl.2.1.1; rw [← e2]; exact h)) (by decide)
  have hpc' : st'.pc = Kraken.label! "posix_memalign" ∧ retOf st'.data = Host.addrOf (k + 2880) := hl.2.2
  obtain ⟨hM, rg, rp⟩ := leafR H hAr hS hk hA hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := limO0) (by decide +kernel) (by decide)
  have fw' : ∀ {o o' : Nat}, hasWord atO0 wO0.S2 0 (o + 8) (.ptr 0 ((o' + 8 : Nat) : Int)) = true → FrWord m0 o (fr m0 o').toNat st'.data := fun {o o'} h ↦ by
    have := ro_fr hA hl h
    rwa [hA.eval_ptr (k := k) o'] at this
  exact cont st' hM hpc'.1 hpc'.2 hr' (rp .rdi (o := 3136) rfl) (rg .rsi rfl) ((rg .rdx rfl).trans e2) (rg .rbx rfl) (rg .r12 rfl) ((rg .r14 rfl).trans e2) ((rg .r15 rfl).trans e1)
    ⟨perf, eff, t4, rg .r13 rfl, rg .rbp rfl⟩ (fw' (o := 400) (o' := 496) (by decide +kernel)) (fw' (o := 408) (o' := 2104) (by decide +kernel)) (fw' (o := 1504) (o' := 400) (by decide +kernel))

end

#guard_axioms slots_call

end

end ProverAsm.Whir.Rec.Commit
