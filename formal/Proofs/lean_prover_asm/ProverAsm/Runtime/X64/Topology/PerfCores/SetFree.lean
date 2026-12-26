module

public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.HashSet.Masks
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashState
public import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.LoopKit
public import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.WalkState
public import ProverAsm.Runtime.X64.Topology.PerfCores.SetState
public import ProverAsm.Runtime.X64.Topology.PerfCores.State
import all Kraken.X64.Semantics

/-!
# `perf_cores`: the set's strings and table freed

`e2612_run`: from directive `2612`, the set `t` in the frame, to `2667`: each full bucket's string goes back to `free`,
then the table; the number of strings is in R15. The buckets are found as in the rehash (`HashSet/Masks.lean`):
`rest t n` are the full ones from `n` on, and the loop's state `Fl` holds their blocks. The cuts: `2633` the loop's
head, `2636` the next group, `2643` the next full bucket, `2653` its string freed, `2627` the count, `2654` the end.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (TabMem tabBlk oldAt Pow block_pow ctrl_eq msk Fulls GrpAt nlo_fulls full_le
  add_sub_ofNat bucket_base)
open ProverX64V3Clmul.Shim.Drop.Hints (nlo not32_lo mergeXor_lo xorZero andZero clr_lo)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **A table on the heap**, its block one of `L`. -/
structure Tb (ctrl : BitVec 64) (t : SetTab) (L : List Blk) : Prop where
  ok : SetOk t
  big : 3 ≤ t.mask
  al : ctrl.toNat % 16 = 0
  blk : tabBlk (oldAt ctrl t) (t.mask + 1) ∈ L

/-- **A state of the loop** at the group `G`: the strings of the buckets `l` are left, `cn` in the counter RBP, and the
blocks `Lx` besides. -/
structure Fl [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ctrl : BitVec 64) (t : SetTab) (Lx : List Blk) (ex : List (Nat × BitVec 64)) (σ : RtState) (G : Nat) (l : List Nat)
    (cn : Nat) (m : MachineData) : Prop where
  cr : Cr rt S σ0 tb R m0 8 σ (strB t l ++ Lx) ex m
  mem : TabMem m.dmem (oldAt ctrl t) (t.mask + 1) t
  hG : 16 * G ≤ t.mask
  r12 : reg m .r12 = ctrl + BitVec.ofNat 64 (16 * (G + 1))
  r15 : reg m .r15 = ctrl - BitVec.ofNat 64 (384 * G)
  r13 : reg m .r13 = (Kraken.label! "free").toBitVec
  rbp : reg m .rbp = BitVec.ofNat 64 cn
  rbx : reg m .rbx = BitVec.ofNat 64 t.mask

/-- The bytes of the table's block before the control bytes, by the mask in RBX. -/
abbrev tabS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.reg .rbx) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.reg .rbx) (.lit 8)) (.lit 2))) (.lit 18446744073709551600)

/-- The next full bucket's string, by the lowest bit of R14. -/
def slotE : Sym :=
  .bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 (.un .ctz .W32 (.reg .r14)))
    (.bin .mul .W64 (.un .neg .W64 (.un .ctz .W32 (.reg .r14))) (.lit 2))) (.lit 8))

end

sym_walk w2612z := run code jumpTargets [2619, 2654, 2667] 2612 frameS
sym_walk w2612 := run code jumpTargets [2633, 2654, 2667] 2612
  (wst [840, 16, 8] [1, 2] [(.rsp, .ptr 0 8)] [(gotLabel "free", 2)] [⟨2, 0, 8, .label "free"⟩] [(.load 0 328 8, 1, 0)]
    [(.bin .and .W64 (.ptr 1 0) (.lit 15), 1)])
sym_walk w2633 := run code jumpTargets [2643, 2636] 2633 (roS [] [] [] [] [])
sym_walk w2636 := run code jumpTargets [2643, 2636] 2636
  (roS [16] [] [(.bin .and .W64 (.ptr 0 0) (.lit 15), 1)] [(.reg .r12, 0, 0)] [])
sym_walk w2643 := run code jumpTargets [2627] 2643 (wst [840, 24] [1] [(.rsp, .ptr 0 8)] [] [] [(slotE, 1, 24)])
sym_walk w2653 := run code jumpTargets [2627] 2653 (roS [] [] [] [] [])
sym_walk w2627 := run code jumpTargets [2654, 2633] 2627 (roS [] [] [] [] [])
sym_walk w2654 := run code jumpTargets [2667] 2654 (slotS "free")

public section

/-! ## Addresses and sizes -/

/-- `2^64 - 384` added: one group on. -/
theorem back_group (x : BitVec 64) (G : Nat) : BitVec.ofNat 64 18446744073709551232 + (x - BitVec.ofNat 64 (384 * G)) =
    x - BitVec.ofNat 64 (384 * (G + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `r15 - 24 s`, as the code computes it. -/
theorem slot_sym [Kraken.Labels] {env : Env} (s : Sym) :
    (Sym.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.bin .add .W64 (.un .neg .W64 s)
      (.bin .mul .W64 (.un .neg .W64 s) (.lit 2))) (.lit 8))).eval env =
      env.regs .r15 - BitVec.ofNat 64 (24 * (s.eval env).toNat) := by
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64]
  generalize s.eval env = z
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_neg, BitVec.toNat_ofNat,
    Width.bits]
  omega

/-- Bucket `16 G + c`'s end, from the group's. -/
theorem slot_at {ctrl : BitVec 64} {t : SetTab} {G c : Nat} (h : 16 * G + c ≤ t.mask) :
    ctrl - BitVec.ofNat 64 (384 * G) - BitVec.ofNat 64 (24 * c) =
      oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))) + BitVec.ofNat 64 24 := by
  have h1 : oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1)) - BitVec.ofNat 64 (384 * G) - BitVec.ofNat 64 (24 * c) =
      oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))) + BitVec.ofNat 64 24 := by
    rw [add_sub_ofNat (by omega), add_sub_ofNat (by omega), addr_add]
    congr 2
    omega
  rwa [← ctrl_eq] at h1

/-- The table's buckets: a multiple of 4. -/
theorem Tb.four {ctrl : BitVec 64} {t : SetTab} {L : List Blk} (h : Tb ctrl t L) :
    ∃ q, t.mask + 1 = 4 * q ∧ 0 < q ∧ Pow (t.mask + 1) := by
  obtain ⟨n, hn⟩ := h.ok.shape.pow2
  have h3 := h.big
  have hp : Pow (t.mask + 1) := by
    refine ⟨n, hn, ?_⟩
    by_contra hc
    have : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨q, h1, h2⟩ := hp.four
  exact ⟨q, h1, h2, hp⟩

/-- A table's block, by `setBlk`. -/
theorem Tb.setBlk_eq {ctrl : BitVec 64} {t : SetTab} {L : List Blk} (h : Tb ctrl t L) :
    setBlk ctrl t = [tabBlk (oldAt ctrl t) (t.mask + 1)] := by
  obtain ⟨_, _, _, hp⟩ := h.four
  exact block_pow hp

/-- The block's start, as the code computes it from the mask: RAX and RDI. -/
theorem tab_start {ctrl : BitVec 64} {M q : Nat} (hq : M + 1 = 4 * q) (hM : 25 * (M + 1) + 16 < 2 ^ 64) :
    ((BitVec.ofNat 64 M * 8#64 + BitVec.ofNat 64 M * 8#64 * 2#64) &&& BitVec.ofNat 64 18446744073709551600).toNat =
      96 * q - 32 ∧
    BitVec.ofNat 64 18446744073709551584 +
      (ctrl - ((BitVec.ofNat 64 M * 8#64 + BitVec.ofNat 64 M * 8#64 * 2#64) &&&
        BitVec.ofNat 64 18446744073709551600)) = ctrl - BitVec.ofNat 64 (24 * (M + 1)) := by
  have h1 : (BitVec.ofNat 64 M * 8#64 + BitVec.ofNat 64 M * 8#64 * 2#64).toNat = 24 * M := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have h2 := and_high (BitVec.ofNat 64 M * 8#64 + BitVec.ofNat 64 M * 8#64 * 2#64) (N := 18446744073709551600) (j := 4)
    (by decide) (by decide)
  rw [h1] at h2
  have h3 : 24 * M - 24 * M % 2 ^ 4 = 96 * q - 32 := by omega
  rw [h3] at h2
  refine ⟨h2, ?_⟩
  generalize (BitVec.ofNat 64 M * 8#64 + BitVec.ofNat 64 M * 8#64 * 2#64) &&& BitVec.ofNat 64 18446744073709551600 = x
    at h2 ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, h2]
  omega

section
variable [Kraken.Labels] {env : Env} {M q : Nat}

theorem tabS_eval (hb : env.regs .rbx = BitVec.ofNat 64 M) : tabS.eval env =
    (BitVec.ofNat 64 M * 8#64 + BitVec.ofNat 64 M * 8#64 * 2#64) &&& BitVec.ofNat 64 18446744073709551600 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb]

omit [Kraken.Labels] in
/-- A size of `N - 49` is too large for a block. -/
theorem size_arith {N : Nat} (hq : M + 1 = 4 * q) (hM : 25 * (M + 1) + 16 < N)
    (h : (96 * q - 32 + M) % N = N - 49) : False := by
  have h1 : 96 * q - 32 + M + 49 < N := by omega
  rw [Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- The block's size does not wrap to zero, as the code checks it. -/
theorem size_ne (hb : env.regs .rbx = BitVec.ofNat 64 M) (hq : M + 1 = 4 * q) (hM : 25 * (M + 1) + 16 < 2 ^ 64) :
    (Sym.bin .add .W64 tabS (.reg .rbx)).eval env ≠ (Sym.lit 18446744073709551567).eval env := fun h ↦ by
  have h1 := congrArg BitVec.toNat h
  have e1 : (Sym.reg .rbx).eval env = BitVec.ofNat 64 M := hb
  have e2 : (Sym.lit 18446744073709551567).eval env = BitVec.ofNat 64 18446744073709551567 := rfl
  rw [add64, BitVec.toNat_add, tabS_eval hb, (tab_start (ctrl := 0) hq hM).1, e1, e2, nlit (by omega),
    nlit (by omega)] at h1
  exact size_arith (N := 2 ^ 64) hq hM (h1.trans (by decide))

/-- The block's start, as the code computes it from the control bytes' address. -/
theorem start_eval {a : Sym} (hb : env.regs .rbx = BitVec.ofNat 64 M) (hq : M + 1 = 4 * q)
    (hM : 25 * (M + 1) + 16 < 2 ^ 64) :
    (Sym.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 a tabS)).eval env =
      a.eval env - BitVec.ofNat 64 (24 * (M + 1)) := by
  rw [add64, sub64, tabS_eval hb]
  exact (tab_start hq hM).2

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {tb ctrl : BitVec 64} {t : SetTab} {R Lx : List Blk}
  {m0 m m1 : MachineData} {ex : List (Nat × BitVec 64)} {G cn : Nat} {l : List Nat}

/-- What a stretch that only reads keeps of the loop's state. -/
theorem Fl.kp {cl : List Reg64} (h : Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l cn m) (hk : Kp cl m m1)
    (hc : ([.rsp, .r12, .r15, .r13, .rbp, .rbx].all fun r ↦ !cl.contains r) = true) :
    Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l cn m1 := by
  have hr : ∀ r ∈ [Reg64.rsp, .r12, .r15, .r13, .rbp, .rbx], cl.contains r = false := fun r hr ↦
    (Bool.not_eq_true' _).mp (List.all_eq_true.mp hc r hr)
  exact ⟨h.cr.kp hk (hr _ (by simp)), by rw [hk.mem]; exact h.mem, h.hG,
    (hk.regs _ (hr _ (by simp))).trans h.r12, (hk.regs _ (hr _ (by simp))).trans h.r15,
    (hk.regs _ (hr _ (by simp))).trans h.r13, (hk.regs _ (hr _ (by simp))).trans h.rbp,
    (hk.regs _ (hr _ (by simp))).trans h.rbx⟩

/-- The table's block, among the blocks. -/
theorem Fl.blk (h : Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l cn m) (hT : Tb ctrl t Lx) :
    Rd m.dmem (oldAt ctrl t) (25 * (t.mask + 1) + 16) := h.cr.blkRd (List.mem_append_right _ hT.blk)

/-- The table's size fits. -/
theorem Fl.lt (h : Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l cn m) (hT : Tb ctrl t Lx) : 25 * (t.mask + 1) + 16 < 2 ^ 64 :=
  h.cr.blk_lt (List.mem_append_right _ hT.blk)

end

section
variable [Host] {rt : Runtime} {S S' k : Nat} {σ0 σ : RtState} {tb ctrl : BitVec 64} {t : SetTab} {R Lx : List Blk}
  {m0 : MachineData} {ex : List (Nat × BitVec 64)} {G n : Nat} {l : List Nat} {st : MachineState}

/-! ## The next full bucket -/

/-- The next full bucket is found: at `2643`. -/
def Found (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ctrl : BitVec 64) (t : SetTab) (Lx : List Blk) (ex : List (Nat × BitVec 64)) (σ : RtState) (l : List Nat)
    (st : MachineState) : Prop :=
  ∃ G n c, Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l l.length st.data ∧ l = rest t n ∧ 16 * G + c = n ∧
    Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14) ∧ (reg st.data .r14).toNat % 2 ^ 16 ≠ 0 ∧
    st.pc = Host.addrOf (k + 2643)

/-- **The next groups**, until one has a full bucket. -/
theorem group_run (hp : NativeRustcX64.Placed code k) (hT : Tb ctrl t Lx) (hl : l ≠ []) : ∀ (f : Nat) {G : Nat} {st : MachineState},
    Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l l.length st.data → l = rest t (16 * (G + 1)) → t.mask < 16 * G + 16 * f →
    st.pc = Host.addrOf (k + 2636) →
    Eventually (step1 Host.exe) (Found rt S k σ0 tb R m0 ctrl t Lx ex σ l) st
  | 0, G, st, h, _, hf, _ => absurd h.hG (by omega)
  | f + 1, G, st, h, he, hf, hpc => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hl
    rw [he] at hx
    obtain ⟨hx1, hx2, hx3⟩ := mem_rest.mp hx
    have hG1 : 16 * (G + 1) ≤ t.mask := by omega
    have hlt := h.lt hT
    have ea : ctrl + BitVec.ofNat 64 (16 * (G + 1)) =
        oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1) + 16 * (G + 1)) := by
      rw [← addr_add, ← ctrl_eq]
    have hal : (ctrl + BitVec.ofNat 64 (16 * (G + 1))).toNat % 2 ^ 4 = 0 := by
      have := hT.al
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hgrp : GrpAt (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)]) 0
        (fun j ↦ t.ctrl (16 * (G + 1) + j)) := fun j hj ↦ by
      show st.data.dmem.get? (ctrl + BitVec.ofNat 64 (16 * (G + 1)) + BitVec.ofNat 64 j) = _
      rw [ea, addr_add, Nat.add_assoc]
      exact h.mem.ctrlB _ (by omega)
    have x14 : ∀ {st1 : MachineState}, reg st1.data .r14 = (Sym.bin .merge .W16 (msk 0)
        (.bin .xor .W16 (msk 0) (.lit 18446744073709551615))).eval
          (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)]) →
        (reg st1.data .r14).toNat % 2 ^ 16 =
          nlo ((msk 0).eval (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)])) := fun e ↦ by
      rw [e]
      exact mergeXor_lo _ _
    have next : ∀ {st1 : MachineState}, Kp [.r12, .r14, .r15] st.data st1.data →
        reg st1.data .r12 = (Sym.bin .add .W64 (.lit 16) (.reg .r12)).eval
          (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)]) →
        reg st1.data .r15 = (Sym.bin .add .W64 (.lit 18446744073709551232) (.reg .r15)).eval
          (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)]) →
        Fl rt S σ0 tb R m0 ctrl t Lx ex σ (G + 1) l l.length st1.data := fun hk e12 e15 ↦
      ⟨h.cr.kp hk rfl, by rw [hk.mem]; exact h.mem, hG1, by
        rw [e12, add64]
        show BitVec.ofNat 64 16 + reg st.data .r12 = _
        rw [h.r12, BitVec.add_comm, addr_add, show 16 * (G + 1) + 16 = 16 * (G + 1 + 1) by omega], by
        rw [e15, add64]
        show BitVec.ofNat 64 18446744073709551232 + reg st.data .r15 = _
        rw [h.r15, back_group],
        (hk.regs .r13 rfl).trans h.r13, (hk.regs .rbp rfl).trans h.rbp, (hk.regs .rbx rfl).trans h.rbx⟩
    refine ro_walk hp w2636 (by decide +kernel) [.r12, .r14, .r15] (by decide +kernel) hpc
      [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)] ⟨rfl, trivial⟩ rfl
      ⟨by rw [ea]; exact (h.blk hT).sub (by omega) (by omega), trivial⟩ trivial
      ⟨aligned_bound (k := 4) (by decide) hal, trivial⟩ ⟨h.r12.trans (BitVec.add_zero _).symm, trivial⟩
      ⟨fun st1 hr hc hs hk ↦ ?_, fun st1 hr hc hs hk ↦ ?_, trivial⟩
    · -- An empty group.
      have h1 := next hk (hr .r12 _ (by decide +kernel)) (hr .r15 _ (by decide +kernel))
      have h14 := x14 (hr .r14 _ (by decide +kernel))
      have hz : nlo ((msk 0).eval (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)])) = 0 :=
        of_decide_eq_true ((xorZero _).symm.trans hc.1)
      have hno := (nlo_fulls hgrp h14).none (h14.trans hz)
      refine group_run hp hT hl f h1 (he.trans (rest_step (by omega) fun x h1 h2 ↦ ?_)) (by omega) hs
      have := hno (x - 16 * (G + 1)) (by omega) (Nat.zero_le _)
      rwa [show 16 * (G + 1) + (x - 16 * (G + 1)) = x by omega] at this
    · have h1 := next hk (hr .r12 _ (by decide +kernel)) (hr .r15 _ (by decide +kernel))
      have h14 := x14 (hr .r14 _ (by decide +kernel))
      have hz : nlo ((msk 0).eval (roE st.data [(ctrl + BitVec.ofNat 64 (16 * (G + 1)), 16)])) ≠ 0 :=
        of_decide_eq_false ((xorZero _).symm.trans hc.1)
      exact .done _ ⟨G + 1, _, 0, h1, he, Nat.add_zero _, nlo_fulls hgrp h14, by rw [h14]; exact hz, hs⟩

/-- **The loop's head**, from directive `2633`. -/
theorem head_run (hp : NativeRustcX64.Placed code k) (hT : Tb ctrl t Lx) (hl : l ≠ [])
    (h : Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l l.length st.data) (he : l = rest t n) {c : Nat} (hc : 16 * G + c = n)
    (hc16 : c ≤ 16) (hx : Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14))
    (hpc : st.pc = Host.addrOf (k + 2633)) :
    Eventually (step1 Host.exe) (Found rt S k σ0 tb R m0 ctrl t Lx ex σ l) st := by
  refine ro_walk hp w2633 (by decide +kernel) [] (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun st1 hr hc1 hs hk ↦ ?_, fun st1 hr hc1 hs hk ↦ ?_, trivial⟩
  · have hz : (reg st.data .r14).toNat % 2 ^ 16 ≠ 0 := of_decide_eq_false ((andZero _).symm.trans (not_true hc1.1))
    have e14 : reg st1.data .r14 = reg st.data .r14 := hk.regs .r14 rfl
    exact .done _ ⟨G, n, c, h.kp hk rfl, he, hc, by rw [e14]; exact hx, by rw [e14]; exact hz, hs⟩
  · have hz : (reg st.data .r14).toNat % 2 ^ 16 = 0 := of_decide_eq_true ((andZero _).symm.trans (not_false hc1.1))
    refine group_run hp hT hl (t.mask + 1) (h.kp hk rfl) (he.trans (rest_step (by omega) fun x h2 h3 ↦ ?_)) (by omega)
      hs
    have := hx.none hz (x - 16 * G) (by omega) (by omega)
    rwa [show 16 * G + (x - 16 * G) = x by omega] at this

/-! ## Its string -/

/-- At `2627`: the string of the bucket `i` is freed, the counter and the mask still count it. -/
def Freed (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (ctrl : BitVec 64) (t : SetTab) (Lx : List Blk) (ex : List (Nat × BitVec 64)) (l : List Nat) (st : MachineState) :
    Prop :=
  ∃ σ G c c0, Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l (l.length + 1) st.data ∧ l = rest t (16 * G + c + 1) ∧
    Fulls (fun j ↦ t.ctrl (16 * G + j)) c0 (reg st.data .r14) ∧ (reg st.data .r14).toNat % 2 ^ 16 ≠ 0 ∧
    (UnOp.apply .ctz .W32 (reg st.data .r14)).toNat = c ∧ c < 16 ∧ st.pc = Host.addrOf (k + 2627)

/-- **A string goes back to `free`**, if it has a block. -/
theorem slot_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hT : Tb ctrl t Lx) (hks : keptOk ex = true) (hms : missOk (kept ex) [(0, 0, 8)] = true)
    (h : Found rt S k σ0 tb R m0 ctrl t Lx ex σ l st) :
    ∃ i l', l = i :: l' ∧ Eventually (step1 Host.exe) (Freed rt S k σ0 tb R m0 ctrl t Lx ex l') st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨G, n, c0, h, hl, hc, hx, h0, hpc⟩ := h
  obtain ⟨c, hj, hc16, hf, hc0, hlow⟩ := hx.first h0
  have hi : 16 * G + c ≤ t.mask := full_le hT.ok.shape h.hG hc16 hf
  have hr : rest t n = (16 * G + c) :: rest t (16 * G + c + 1) := rest_cons hi hf (by omega) fun x h1 h2 ↦ by
    have := hlow (x - 16 * G) (by omega) (by omega)
    rwa [show 16 * G + (x - 16 * G) = x by omega] at this
  refine ⟨_, _, hl.trans hr, ?_⟩
  obtain rfl := hl.trans hr
  have hlt := h.lt hT
  obtain ⟨w0, w8, -⟩ := h.mem.elems (16 * G + c) (by omega) hf
  have hcap : (t.key (16 * G + c)).cap < 2 ^ 64 := by
    rw [← w0.2]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  have hb : ∀ {ret : BitVec 64}, (cenv m0 []
      [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))), 24)] st.data ret).base 1 =
      oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))) := fun {_} ↦ Env.base_eq (n := 24) rfl
  have ec : (Sym.load 1 0 8).eval (cenv m0 []
      [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))), 24)] st.data
        (Host.addrOf (k + 2653)).toBitVec) = BitVec.ofNat 64 (t.key (16 * G + c)).cap :=
    load_word (by rw [hb]; exact BitVec.add_zero _) w0
  have ep : (Sym.load 1 8 8).eval (cenv m0 []
      [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))), 24)] st.data
        (Host.addrOf (k + 2653)).toBitVec) = (t.key (16 * G + c)).ptr := by
    refine (load_word (congrArg (· + BitVec.ofNat 64 8) hb) w8).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine Cr.step (j := 2653) (ex' := ex) hp w2643 he hS1 h.cr []
    [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - (16 * G + c))), 24)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact h.cr.blkWin he (List.mem_append_right _ hT.blk) (by decide) (by omega) (by omega)) .nil
    (fun _ h ↦ nomatch h) ⟨h.cr.fr.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨?_, trivial⟩ trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) hms (fun _ h ↦ nomatch h) ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · refine (slot_sym (.un .ctz .W32 (.reg .r14))).trans ?_
    show reg st.data .r15 - BitVec.ofNat 64 (24 * (UnOp.apply .ctz .W32 (reg st.data .r14)).toNat) = _
    rw [hj, h.r15]
    exact (slot_at hi).trans (congrArg (· + BitVec.ofNat 64 24) hb.symm)
  · -- No block.
    have hz : (t.key (16 * G + c)).cap = 0 := by
      have := congrArg BitVec.toNat (ec.symm.trans (of_decide_eq_true (eq64.symm.trans h1.hc.1)))
      rw [nlit hcap] at this
      exact this
    have hC := h1.cr 8 rfl
    have hL : strB t ((16 * G + c) :: rest t (16 * G + c + 1)) = strB t (rest t (16 * G + c + 1)) := by
      show bufBlk _ _ ++ _ = _
      rw [show bufBlk (t.key (16 * G + c)).ptr (t.key (16 * G + c)).cap = [] from ite_eq_left hz]
      rfl
    rw [hL] at hC
    have hm := h1.keeps he h.cr (List.mem_append_right _ hT.blk)
    have hr : ∀ r, r = .r12 ∨ r = .r15 ∨ r = .r13 ∨ r = .rbp ∨ r = .rbx ∨ r = .r14 →
        reg st1.data r = reg st.data r := by
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
        | exact h1.hm.regs .r12 (.reg .r12) rfl
        | exact h1.hm.regs .r15 (.reg .r15) rfl
        | exact h1.hm.regs .r13 (.reg .r13) rfl
        | exact h1.hm.regs .rbp (.reg .rbp) rfl
        | exact h1.hm.regs .rbx (.reg .rbx) rfl
        | exact h1.hm.regs .r14 (.reg .r14) rfl
    exact .done _ ⟨σ, G, c, c0, ⟨hC, h.mem.agree hm, h.hG, (hr _ (by simp)).trans h.r12, (hr _ (by simp)).trans h.r15,
      (hr _ (by simp)).trans h.r13, (hr _ (by simp)).trans h.rbp, (hr _ (by simp)).trans h.rbx⟩, rfl,
      by rw [hr .r14 (by simp)]; exact hx, by rw [hr .r14 (by simp)]; exact h0, by rw [hr .r14 (by simp)]; exact hj,
      hc16, h1.pc⟩
  · have hz : (t.key (16 * G + c)).cap ≠ 0 := fun hz ↦
      of_decide_eq_false (eq64.symm.trans h1.hc.1) (ec.trans (by rw [hz]; rfl))
    have hL : strB t ((16 * G + c) :: rest t (16 * G + c + 1)) ++ Lx =
        [((t.key (16 * G + c)).ptr, (t.key (16 * G + c)).cap)] ++ (strB t (rest t (16 * G + c + 1)) ++ Lx) := by
      show (bufBlk _ _ ++ _) ++ _ = _
      rw [show bufBlk (t.key (16 * G + c)).ptr (t.key (16 * G + c)).cap = _ from ite_eq_right hz, List.append_assoc]
      rfl
    have hm := h1.keeps he h.cr (List.mem_append_right _ hT.blk)
    have hr : ∀ r, r = .r12 ∨ r = .r15 ∨ r = .r13 ∨ r = .rbp ∨ r = .rbx ∨ r = .r14 →
        reg st1.data r = reg st.data r := by
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> first
        | exact h1.hm.regs .r12 (.reg .r12) rfl
        | exact h1.hm.regs .r15 (.reg .r15) rfl
        | exact h1.hm.regs .r13 (.reg .r13) rfl
        | exact h1.hm.regs .rbp (.reg .rbp) rfl
        | exact h1.hm.regs .rbx (.reg .rbx) rfl
        | exact h1.hm.regs .r14 (.reg .r14) rfl
    have hpc1 : st1.pc = Kraken.label! "free" ∧ retOf st1.data = Host.addrOf (k + 2653) := by
      refine ⟨h1.pc.1.trans ?_, h1.pc.2⟩
      show Int64.ofBitVec (reg st.data .r13) = _
      rw [h.r13]
      exact Int64.ofBitVec_toBitVec _
    refine Eventually.bind ((h1.cr 0 rfl).free hfr he hS hpc1 ((h1.hm.regs .rdi _ rfl).trans ep)
      (n := (t.key (16 * G + c)).cap) (.of_eq hL) hks) fun st2 ⟨⟨g1, σ', hC⟩, g2, g3⟩ ↦ ?_
    have hm2 : TabMem st2.data.dmem (oldAt ctrl t) (t.mask + 1) t := (h.mem.agree hm).agree fun o ho ↦
      g3 _ (List.mem_append_right _ hT.blk) _ (inRange_at (h.blk hT).2 ho)
    have hr2 : ∀ r, calleeSaved r = true → r = .r12 ∨ r = .r15 ∨ r = .r13 ∨ r = .rbp ∨ r = .rbx ∨ r = .r14 →
        reg st2.data r = reg st.data r := fun r h1 h2 ↦ (g2 r h1).trans (hr r h2)
    have hF : Fl rt S σ0 tb R m0 ctrl t Lx ex σ' G (rest t (16 * G + c + 1)) ((rest t (16 * G + c + 1)).length + 1)
        st2.data := ⟨hC, hm2, h.hG, (hr2 _ rfl (by simp)).trans h.r12, (hr2 _ rfl (by simp)).trans h.r15,
      (hr2 _ rfl (by simp)).trans h.r13, (hr2 _ rfl (by simp)).trans h.rbp, (hr2 _ rfl (by simp)).trans h.rbx⟩
    have e14 := hr2 .r14 rfl (by simp)
    refine ro_walk hp w2653 (by decide +kernel) [] (by decide +kernel) g1 [] trivial rfl trivial trivial trivial trivial
      ⟨fun st3 _ _ hs hk ↦ ?_, trivial⟩
    have e14' : reg st3.data .r14 = reg st.data .r14 := (hk.regs .r14 rfl).trans e14
    exact .done _ ⟨σ', G, c, c0, hF.kp hk rfl, rfl, by rw [e14']; exact hx, by rw [e14']; exact h0,
      by rw [e14']; exact hj, hc16, hs⟩

/-! ## The loop -/

/-- **The loop's end**, at `2654`: only `Lx` is left. -/
def Emptied (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (t : SetTab) (Lx : List Blk) (ex : List (Nat × BitVec 64)) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2654) ∧ reg st.data .rbx = BitVec.ofNat 64 t.mask ∧
    ∃ σ, Cr rt S σ0 tb R m0 8 σ Lx ex st.data

/-- **All the strings**, from the loop's head. -/
theorem strings_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hT : Tb ctrl t Lx) (hks : keptOk ex = true) (hms : missOk (kept ex) [(0, 0, 8)] = true) : ∀ (N : Nat)
    {σ : RtState} {G n c : Nat} {l : List Nat} {st : MachineState}, l.length = N → l ≠ [] →
    Fl rt S σ0 tb R m0 ctrl t Lx ex σ G l l.length st.data → l = rest t n → 16 * G + c = n → c ≤ 16 →
    Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14) → st.pc = Host.addrOf (k + 2633) →
    Eventually (step1 Host.exe) (Emptied rt S k σ0 tb R m0 t Lx ex) st
  | 0, _, _, _, _, l, _, hN, hl, _, _, _, _, _, _ => absurd (List.length_eq_zero_iff.mp hN) hl
  | N + 1, σ, G, n, c, l, st, hN, hl, h, e, hc, hc16, hx, hpc => by
    refine Eventually.bind (head_run hp hT hl h e hc hc16 hx hpc) fun st1 h1 ↦ ?_
    obtain ⟨i, l', rfl, hrun⟩ := slot_run hp hfr he hS hT hks hms h1
    refine Eventually.bind hrun fun st2 ⟨σ2, G2, c2, c0, h2, e2, hx2, h02, hj, hc2, hpc2⟩ ↦ ?_
    have hN' : l'.length = N := by simpa using hN
    have hlen : l'.length < 2 ^ 64 := by
      have h3 := h2.lt hT
      rw [e2, rest_eq]
      have h4 := List.length_filter_le (fun j ↦ decide (t.Full j) && decide (16 * G2 + c2 + 1 ≤ j))
        (List.range (t.mask + 1))
      rw [List.length_range] at h4
      omega
    refine ro_walk hp w2627 (by decide +kernel) [.rax, .r14, .rbp] (by decide +kernel) hpc2 [] trivial rfl trivial
      trivial trivial trivial ⟨fun st3 hr hc3 hs hk ↦ ?_, fun st3 hr hc3 hs hk ↦ ?_, trivial⟩
    all_goals
      have ebp : (Sym.bin .sub .W64 (.reg .rbp) (.lit 1)).eval (roE st2.data []) = BitVec.ofNat 64 l'.length := by
        rw [sub64]
        show reg st2.data .rbp - BitVec.ofNat 64 1 = _
        rw [h2.rbp, BitVec.ofNat_add, BitVec.add_sub_cancel]
    · have h0 : l' = [] := by
        have := congrArg BitVec.toNat (ebp.symm.trans (of_decide_eq_true (eq64.symm.trans hc3.1)))
        rw [nlit hlen] at this
        exact List.length_eq_zero_iff.mp this
      have hC := h2.cr.kp hk rfl
      rw [h0] at hC
      exact .done _ ⟨hs, (hk.regs .rbx rfl).trans h2.rbx, σ2, hC⟩
    · have h0 : l' ≠ [] := fun h0 ↦
        of_decide_eq_false (eq64.symm.trans hc3.1) (ebp.trans (by rw [h0]; rfl))
      have hF : Fl rt S σ0 tb R m0 ctrl t Lx ex σ2 G2 l' l'.length st3.data :=
        ⟨h2.cr.kp hk rfl, by rw [hk.mem]; exact h2.mem, h2.hG, (hk.regs .r12 rfl).trans h2.r12,
          (hk.regs .r15 rfl).trans h2.r15, (hk.regs .r13 rfl).trans h2.r13, (hr .rbp _ rfl).trans ebp,
          (hk.regs .rbx rfl).trans h2.rbx⟩
      have h14 : (reg st3.data .r14).toNat % 2 ^ 16 =
          ((reg st2.data .r14).toNat % 2 ^ 16) &&& ((reg st2.data .r14).toNat % 2 ^ 16 - 1) := by
        rw [show reg st3.data .r14 = _ from hr .r14 _ rfl]
        exact clr_lo _ h02
      have hx3 := hx2.clear h02 h14
      rw [hj] at hx3
      exact strings_run hp hfr he hS hT hks hms N hN' h0 hF e2 (Nat.add_assoc _ _ _).symm (by omega) hx3 hs

/-! ## The table -/

/-- What `2612` reaches: `2667`, the number of strings in R15 and the set's blocks freed. -/
@[expose] def SetGone (rt : Runtime) (S k : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (n : BitVec 64) (Lx : List Blk) (ex : List (Nat × BitVec 64)) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2667) ∧ reg st.data .r15 = n ∧ ∃ σ, Cr rt S σ0 tb R m0 8 σ Lx ex st.data

/-- **The table's block goes back to `free`**, from directive `2654`. -/
theorem table_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hT : Tb ctrl t (tabBlk (oldAt ctrl t) (t.mask + 1) :: Lx)) (hks : keptOk ex = true)
    (hms : missOk (kept ex) [(0, 0, 8)] = true) {n : BitVec 64} (hn : (16, n) ∈ ex) (hct : (328, ctrl) ∈ ex)
    (h : Emptied rt S k σ0 tb R m0 t (tabBlk (oldAt ctrl t) (t.mask + 1) :: Lx) ex st) :
    Eventually (step1 Host.exe) (SetGone rt S k σ0 tb R m0 n Lx ex) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hpc, hbx, σ, hC⟩ := h
  obtain ⟨q, hq, h0, hpow⟩ := hT.four
  have hlt : 25 * (t.mask + 1) + 16 < 2 ^ 64 := hC.blk_lt List.mem_cons_self
  have en : (Sym.load 0 16 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 2667)).toBitVec) = n :=
    hC.fr.load (List.mem_append_left _ hn)
  have ec : (Sym.load 0 328 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 2667)).toBitVec) =
      ctrl := hC.fr.load (List.mem_append_left _ hct)
  refine Cr.step (j := 2667) (ex' := ex) hp w2654 he hS1 hC [] [(gotAddr "free", 8)] hpc (by decide +kernel) rfl
    ⟨rfl, rfl, trivial⟩ (fun r hr ↦ by
      rw [List.nil_append, List.mem_singleton] at hr; subst hr
      exact slot_win he.pre hC.body.kept hl) .nil
    (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_) trivial trivial [(0, 0, 8)]
    (by decide +kernel) rfl (fun _ h ↦ h) hms (fun _ h ↦ nomatch h) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact slot_known hC.body.at_ hl
  · -- The size does not wrap to zero.
    exact absurd (of_decide_eq_true (eq64.symm.trans h.hc.1)) (size_ne hbx hq hlt)
  · have edi : reg st1.data .rdi = oldAt ctrl t :=
      ((h.hm.regs .rdi _ rfl).trans (start_eval hbx hq hlt)).trans (by rw [ec])
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc edi (n := 25 * (t.mask + 1) + 16) (L' := Lx) (.refl _) hks)
      fun st2 ⟨⟨g1, σ', hC2⟩, g2, _⟩ ↦ .done _ ⟨g1, (g2 .r15 rfl).trans ((h.hm.regs .r15 _ rfl).trans en), σ', hC2⟩

/-- **The set is freed**, from directive `2612`: the set's words are in the frame, and its strings' blocks and its own
are the function's. Of the empty table's bytes nothing is needed. -/
theorem e2612_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    (hct : (328, ctrl) ∈ ex) (hmk : (336, BitVec.ofNat 64 t.mask) ∈ ex)
    (hit : (352, BitVec.ofNat 64 t.items) ∈ ex) (hks : keptOk ex = true)
    (hms : missOk (kept ex) [(0, 0, 8), (0, 16, 24)] = true) (hms8 : missOk (kept ex) [(0, 0, 8)] = true)
    (hok : SetOk t) (hmlt : t.mask < 2 ^ 64) (hal : t.mask ≠ 0 → ctrl.toNat % 16 = 0)
    (htab : t.mask ≠ 0 → TabMem st.data.dmem (oldAt ctrl t) (t.mask + 1) t)
    (hC : Cr rt S σ0 tb R m0 8 σ (strB t t.fullList ++ (setBlk ctrl t ++ Lx)) ex st.data)
    (hpc : st.pc = Host.addrOf (k + 2612)) :
    Eventually (step1 Host.exe) (SetGone rt S k σ0 tb R m0 (BitVec.ofNat 64 t.items) Lx ex) st := by
  have hS1 : fsz ≤ S := by omega
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hitl : t.items = t.fullList.length := hok.items
  rcases hok.small with h0 | h3
  · -- The empty table.
    have hempty : t.fullList = [] := by
      have h1 := hok.growth
      have h2 := capOf_lt t.mask
      rw [h0] at h1 h2
      exact List.length_eq_zero_iff.mp (by omega)
    rw [show setBlk ctrl t = [] from ite_eq_left h0, hempty] at hC
    have em : (Sym.load 0 336 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 t.mask :=
      hC.fr.load (List.mem_append_left _ hmk)
    have ei : (Sym.load 0 352 8).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 t.items := hC.fr.load (List.mem_append_left _ hit)
    have ez : BitVec.ofNat 64 t.mask = 0#64 := by rw [h0]
    exact Cr.step0 (j := 0) (ex' := ex) hp w2612z he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩ trivial
      [(0, 0, 8), (0, 16, 24)] (by decide +kernel) rfl (fun _ h ↦ h) hms
      ⟨fun st1 h ↦ .done _ ⟨h.pc, (h.hm.regs .r15 _ rfl).trans ei, σ, h.cr 8 rfl⟩,
        fun st1 h ↦ absurd (em.trans ez) (ne64 h.hc.2.1), fun st1 h ↦ absurd (em.trans ez) (ne64 h.hc.2.1), trivial⟩
  · have halign := hal (by omega)
    have hT0 : Tb ctrl t [tabBlk (oldAt ctrl t) (t.mask + 1)] := ⟨hok, h3, halign, List.mem_singleton_self _⟩
    have hT : Tb ctrl t (tabBlk (oldAt ctrl t) (t.mask + 1) :: Lx) := ⟨hok, h3, halign, List.mem_cons_self⟩
    rw [hT0.setBlk_eq] at hC
    have hb : tabBlk (oldAt ctrl t) (t.mask + 1) ∈
        strB t t.fullList ++ ([tabBlk (oldAt ctrl t) (t.mask + 1)] ++ Lx) :=
      List.mem_append_right _ List.mem_cons_self
    have hmem := htab (by omega)
    have hlt : 25 * (t.mask + 1) + 16 < 2 ^ 64 := hC.blk_lt hb
    have hwin : Win S m0 st.data (ctrl, 16) := by
      have hw := hC.blkWin he hb (o := 24 * (t.mask + 1)) (k := 16) (by decide) (by omega) (by omega)
      rwa [← ctrl_eq] at hw
    have hb1 : ∀ {ret : BitVec 64}, (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)] st.data ret).base 1 = ctrl :=
      fun {_} ↦ Env.base_eq (n := 16) rfl
    have ec : (Sym.load 0 328 8).eval (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)] st.data
        (Host.addrOf (k + 0)).toBitVec) = ctrl := hC.fr.load (List.mem_append_left _ hct)
    have em : (Sym.load 0 336 8).eval (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)] st.data
        (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 t.mask := hC.fr.load (List.mem_append_left _ hmk)
    have ei : (Sym.load 0 352 8).eval (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)] st.data
        (Host.addrOf (k + 0)).toBitVec) = BitVec.ofNat 64 t.items := hC.fr.load (List.mem_append_left _ hit)
    have hks' : keptOk ((16, BitVec.ofNat 64 t.items) :: ex) = true := by
      show (_ && keptOk ex) = true
      rw [hks]
      rfl
    have hms' : missOk (kept ((16, BitVec.ofNat 64 t.items) :: ex)) [(0, 0, 8)] = true := by
      exact missOk_add hms8 (by decide)
    have hword : ∀ {S1 : SState} {m1 : MachineData} {L : List Blk}, Match (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)]
        st.data (Host.addrOf (k + 0)).toBitVec) S1 m1 →
        (∀ i < 8, findWrite 0 (16 + i) S1.mem = some (.load 0 352 8, i)) → Cr rt S σ0 tb R m0 8 σ L ex m1 →
        Cr rt S σ0 tb R m0 8 σ L ((16, BitVec.ofNat 64 t.items) :: ex) m1 := fun {S1 m1 L} hm h1 h2 ↦
      h2.withFr (h2.fr.add (by
        have h3 := word_written hm (r := 0) (o := 16) (n := 8) (b := HashSet.fr fsz m0) (sz := 840) rfl (by decide)
          (v := .load 0 352 8) h1 (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
        rwa [ei] at h3))
    -- From the emptied loop: the table, and the kept words without the counter's.
    have fin : ∀ {st1 : MachineState}, Emptied rt S k σ0 tb R m0 t (tabBlk (oldAt ctrl t) (t.mask + 1) :: Lx)
        ((16, BitVec.ofNat 64 t.items) :: ex) st1 →
        Eventually (step1 Host.exe) (SetGone rt S k σ0 tb R m0 (BitVec.ofNat 64 t.items) Lx ex) st1 := fun h1 ↦
      (table_run hp hfr he hS hT hks' hms' List.mem_cons_self (List.mem_cons_of_mem _ hct) h1).mono
        fun st2 ⟨g1, g2, σ2, g3⟩ ↦ ⟨g1, g2, σ2, g3.withFr (g3.fr.sub fun _ h ↦ List.mem_cons_of_mem _ h)⟩
    refine Cr.step (j := 0) (ex' := ex) hp w2612 he hS1 hC [] [(ctrl, 16), (gotAddr "free", 8)] hpc (by decide +kernel)
      rfl ⟨rfl, rfl, rfl, trivial⟩ (fun r hr ↦ by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hwin
        · rw [List.mem_singleton] at hr; subst hr
          exact slot_win he.pre hC.body.kept hl) .nil
      (fun _ h ↦ nomatch h) ⟨hC.fr.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw ↦ ?_)
      ⟨ec.trans (by rw [hb1]; exact (BitVec.add_zero _).symm), trivial⟩
      ⟨aligned_bound (k := 4) (by decide) (by rw [hb1]; exact halign), trivial⟩ [(0, 0, 8), (0, 16, 24)]
      (by decide +kernel) rfl (fun _ h ↦ h) hms (fun _ h ↦ nomatch h)
      ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
    · rw [List.mem_singleton] at hw
      subst hw
      exact slot_known hC.body.at_ hl
    · -- The mask is not zero.
      have h1 := congrArg BitVec.toNat (em.symm.trans (zero64 h.hc.1))
      rw [nlit hmlt] at h1
      exact absurd (show t.mask = 0 from h1) (by omega)
    · -- No string.
      have h1 := congrArg BitVec.toNat (ei.symm.trans (zero64 h.hc.1))
      have h2 := RawTable.capOf_lt t.mask
      have h4 := hok.growth
      rw [nlit (by omega)] at h1
      have h5 : t.fullList = [] := List.length_eq_zero_iff.mp (hitl.symm.trans h1)
      have hC1 := h.cr 8 rfl
      rw [h5] at hC1
      exact fin ⟨h.pc, (h.hm.regs .rbx _ rfl).trans em, σ, hword h.hm (by decide +kernel) hC1⟩
    · have h2 := RawTable.capOf_lt t.mask
      have h4 := hok.growth
      have h1 : t.fullList ≠ [] := fun h0 ↦ ne64 h.hc.1 (ei.trans (by rw [hitl, h0]; rfl))
      have hgrp : GrpAt (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)] st.data (Host.addrOf (k + 0)).toBitVec) 1
          (fun j ↦ t.ctrl (16 * 0 + j)) := fun j hj ↦ by
        rw [hb1]
        show _ = some (t.ctrl (16 * 0 + j))
        rw [Nat.mul_zero, Nat.zero_add]
        have h5 := hmem.ctrlB j (by omega)
        rwa [← addr_add, ← ctrl_eq] at h5
      have h14 : (reg st1.data .r14).toNat % 2 ^ 16 = nlo ((msk 1).eval (cenv m0 [] [(ctrl, 16), (gotAddr "free", 8)]
          st.data (Host.addrOf (k + 0)).toBitVec)) := by
        rw [show reg st1.data .r14 = (Sym.un .not .W32 (msk 1)).eval _ from h.hm.regs .r14 _ (by decide +kernel)]
        exact not32_lo _
      have hF : Fl rt S σ0 tb R m0 ctrl t (tabBlk (oldAt ctrl t) (t.mask + 1) :: Lx)
          ((16, BitVec.ofNat 64 t.items) :: ex) σ 0 t.fullList t.fullList.length st1.data :=
        ⟨hword h.hm (by decide +kernel) (h.cr 8 rfl), hmem.agree (h.keeps he hC hb), by omega, by
          refine (h.hm.regs .r12 _ rfl).trans ?_
          rw [add64, ec]
          rfl, ((h.hm.regs .r15 _ rfl).trans ec).trans (BitVec.sub_zero _).symm, h.hm.regs .r13 _ rfl,
          ((h.hm.regs .rbp _ rfl).trans ei).trans (by rw [hitl]), (h.hm.regs .rbx _ rfl).trans em⟩
      refine Eventually.bind (strings_run hp hfr he hS hT hks' hms' _ rfl h1 hF rest_zero.symm rfl (Nat.zero_le _)
        (nlo_fulls hgrp h14) h.pc) fun st2 h2 ↦ fin h2

end

end

end ProverAsm.Runtime.Topo.PerfCores
