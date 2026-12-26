module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `perf_cores`: the count of the CPUs in the affinity mask (x86-64)

Directives `557` to `612` count the set bits of the `128` bytes that `sched_getaffinity` filled, `320` bytes above RSP.
The contract asks of the count only that it is positive and below `2 ^ 32`, and it is moved out of the low half of a
vector register, so its value does not matter: `vec_block` runs a block of instructions between vector registers
whatever they compute (the executor has no form for `vpsadbw`, `vpackusdw` and `vpaddb`), and `affinity_run` is the
whole count, to `612` with it in R14, or to `546` when it is `0`.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- An operation that reads and writes vector registers only. -/
def vecReg : {w : AvxWidth} → AvxOperation w → Bool
  | _, .vpand (.avx _) (.avx _) (.avx _) => true
  | _, .vpxor (.avx _) (.avx _) (.avx _) => true
  | _, .vpshufb (.avx _) (.avx _) (.avx _) => true
  | _, .vpadd _ (.avx _) (.avx _) (.avx _) => true
  | _, .vpsadbw (.avx _) (.avx _) (.avx _) => true
  | _, .vpackus _ (.avx _) (.avx _) (.avx _) => true
  | _, .vpsrl _ (.avx _) (.avx _) (.imm8 _) => true
  | _, .vpshufd (.avx _) (.avx _) _ => true
  | _, .vextracti128 (.avx _) (.avx _) _ => true
  | _, _ => false

/-- The `n` directives of `code` from `i` are such operations. -/
def vecBlock (code : List Directive) (i n : Nat) : Bool :=
  (List.range n).all fun j ↦ match code[i + j]? with
    | some (.instr (.avx .W64 _ op)) => vecReg op
    | _ => false

/- The mask and the constants, to the block between vector registers. -/
sym_walk wMask := run code jumpTargets [565] 557
  (roS [128, 1, 32] [(".LCPI584_18", 1), (".LCPI584_9", 2)] [((.bin .and .W64 (.ptr 2 0) (.lit 31)), 1)]
    [((.reg .rsp), 0, -320)] [])

/- The count, out of `xmm0`. -/
sym_walk wCount := run code jumpTargets [546, 612] 608 (roS [] [] [] [] [.mm0])

end

public section

theorem vecReg_all [Kraken.Labels] [AddressSize] {w : AvxWidth} {op : AvxOperation w} (h : vecReg op = true)
    (s : MachineData)
    (p : Std.Rco Int64) (next : MachineData → Effects) {post : MachineState → Prop}
    (hn : ∀ z, (next { s with zmms := z }).All post) : (op.interp p s next).All post := by
  unfold vecReg at h
  split at h
  all_goals first
    | exact hn _
    | cases h

section
variable [Host] {k : Nat}

/-- **A block between vector registers** runs to its end and changes them only. -/
theorem vec_block {code : List Directive} (hp : Placed code k) {i : Nat} :
    ∀ {n : Nat} (_ : vecBlock code i n = true) {st : MachineState} (_ : st.pc = Host.addrOf (k + i)),
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (i + n)) ∧
        ∃ z, st'.data = { st.data with zmms := z }) st := by
  intro n
  induction n with
  | zero => exact fun _ {st} hpc ↦ .done _ ⟨hpc, st.data.zmms, rfl⟩
  | succ n ih =>
    intro hb st hpc
    unfold vecBlock at hb ih
    rw [List.range_succ, List.all_append, Bool.and_eq_true] at hb
    obtain ⟨hb, hl⟩ := hb
    rw [List.all_cons, List.all_nil, Bool.and_true] at hl
    refine Eventually.bind (ih hb hpc) fun st1 ⟨h1, z1, h2⟩ ↦ ?_
    split at hl
    · rename_i w op hi
      have hdp : [Kraken.Directive.instr (.avx .W64 w op)].IsInfixAt Host.prog (k + (i + n)) :=
        List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
          obtain rfl : j = 0 := by simpa using hj
          exact hp.1.getElem?_of hi rfl
      obtain ⟨d, pc⟩ := st1
      simp only at h1 h2
      subst h1 h2
      refine Host.eventually_of_interp hdp (vecReg_all hl _ _ _ fun z ↦ ?_)
      exact ⟨rfl, z, rfl⟩
    · cases hl

/-- **The count of the CPUs**: from directive `557`, the mask `320` bytes above RSP; to `546` when it is `0`, else to
`612` with a count from `1` to `2 ^ 32 - 1` in R14. -/
theorem affinity_run (hp : Placed code k) {st : MachineState}
    (hm : Rd st.data.dmem (reg st.data .rsp + BitVec.ofNat 64 320) 128)
    (h18 : Rd st.data.dmem (Kraken.label! ".LCPI584_18").toBitVec 1)
    (h9 : Rd st.data.dmem (Kraken.label! ".LCPI584_9").toBitVec 32)
    (hal : (Kraken.label! ".LCPI584_9").toBitVec.toNat % 32 = 0) (hpc : st.pc = Host.addrOf (k + 557)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp [.rax, .r14] st.data st'.data ∧
      (st'.pc = Host.addrOf (k + 546) ∨ (st'.pc = Host.addrOf (k + 612) ∧ 1 ≤ (reg st'.data .r14).toNat ∧
        (reg st'.data .r14).toNat < 2 ^ 32))) st := by
  refine ro_walk hp wMask (by decide +kernel) [.rax, .r14] (by decide +kernel) hpc
    [(reg st.data .rsp + BitVec.ofNat 64 320, 128), ((Kraken.label! ".LCPI584_18").toBitVec, 1),
      ((Kraken.label! ".LCPI584_9").toBitVec, 32)] ⟨rfl, rfl, rfl, trivial⟩ rfl ⟨hm, h18, h9, trivial⟩
    ⟨rfl, rfl, trivial⟩ ⟨aligned_bound (k := 5) (by decide) hal, trivial⟩ ⟨alias320 rfl rfl, trivial⟩
    ⟨fun s1 _ _ hs hk1 ↦ ?_, trivial⟩
  refine Eventually.bind (vec_block hp (i := 565) (n := 43) (by decide +kernel) hs) fun s2 ⟨h2, z, hz⟩ ↦ ?_
  have hk2 : Kp [.rax, .r14] st.data s2.data := hk1.trans (by rw [hz]; exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩)
  refine ro_walk hp wCount (by decide +kernel) [.rax, .r14] (by decide +kernel) h2 [] trivial rfl trivial trivial
    trivial
    trivial ⟨fun st' _ _ hs hk ↦ .done _ ⟨hk2.trans hk, .inl hs⟩, fun st' hr hc hs hk ↦ ?_, trivial⟩
  have e := hr .r14 _ rfl
  refine .done _ ⟨hk2.trans hk, .inr ⟨hs, ?_, ?_⟩⟩
  · refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have h1 : reg st'.data .r14 = 0#64 := BitVec.eq_of_toNat_eq h0
    have c := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, beq_eq_false_iff_ne, ne_eq] at c e
    rw [← e, h1] at c
    exact c (by decide)
  · rw [e]
    simp only [Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
    omega

end

end

end ProverAsm.Runtime.Topo.PerfCores
