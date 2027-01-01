module

public import ProverAsm.Runtime.X64.Topology.Stops
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public meta import Bridge.ProverX64V3Clmul.Code.Pool.TopologyPerfCores
public import Bridge.ProverAsm.Statement.Runtime.Libc
public meta import Bridge.ProverAsm.Statement.Runtime.Libc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Calls
public meta import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Calls
public import ProverAsm.Runtime.X64.Topology.PerfCores.Cgroup.Fold
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `perf_cores`: a cgroup is taken from its line (x86-64)

Directives `392` to `465`. The line names a cgroup of version 2, or one of version 1 with the controller `cpu`. Its
path,
`k` bytes, starts with a `/`, which is left out: a path of no bytes is a stop. The rest is copied to a new block, and
the
old cgroup's block is freed (`flag`: DL says that there is one) or, for a capacity of `0`, there is none.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

namespace Cgroup

@[expose] public section

/-- **The flag in DL**: if it is set, there is a cgroup, with a block. -/
def Flag (c : BitVec 64) (x : BitVec 64) : Prop := byteOf x 0 ≠ 0 → c ≠ noCg ∧ c ≠ 0

/-- The words of the frame from the controllers' test on: the path's address and length, the old cgroup's capacity. -/
abbrev fieldW (a kk c : BitVec 64) : List (Nat × BitVec 64) := [(248, a), (64, kk), (48, c)]

end

set_option Elab.async false

sym_walk w392 := run code jumpTargets [414, 436] 392 (slotS "free")
sym_walk w404 := run code jumpTargets [146, 524] 404 frameS
sym_walk w409 := run code jumpTargets [414, 434] 409 frameS
sym_walk w414 := run code jumpTargets [442, 2733] 414 frameS
sym_walk w424 := run code jumpTargets [2761] 424 (slotS "memcpy")
sym_walk w432 := run code jumpTargets [442] 432 frameS
sym_walk w442 := run code jumpTargets [436] 442 (slotS "free")
sym_walk w447 := run code jumpTargets [144, 476, 1422] 447 frameS
sym_walk w2733 := run code jumpTargets [] 2733 frameS
sym_walk w2761 := run code jumpTargets [] 2761 frameS

public section

/-! ## The flag's byte -/

theorem byte_low {x y : BitVec 64} (h : low .W8 x = low .W8 y) : byteOf x 0 = byteOf y 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [toNat_low, toNat_low] at h1
  apply UInt8.toNat_inj.mp
  rw [byteOf, byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  exact h1

/-- Four bytes of a word start with its first. -/
theorem byte_trunc (x : BitVec 64) : byteOf (UnOp.apply .trunc .W32 x) 0 = byteOf x 0 := by
  refine byte_low (BitVec.eq_of_toNat_eq ?_)
  simp only [UnOp.apply]
  rw [toNat_low, toNat_low, toNat_ext, toNat_low]
  simp only [Width.bits]
  omega

section
variable [Kraken.Labels] {env : Env} {a : Sym} {C : SBool}

/-- A cleared low byte. -/
theorem flag_off (h : C.eval env = false) :
    byteOf ((Sym.bin .merge .W8 a (.ite C (.lit 1) (.lit 0))).eval env) 0 = 0 := by
  have h1 : (Sym.bin .merge .W8 a (.ite C (.lit 1) (.lit 0))).eval env =
      BinOp.apply .merge .W8 (a.eval env) (BitVec.ofNat 64 0) := by
    rw [Sym.eval, HashSet.ite_false h]
    rfl
  rw [h1]
  exact (byte_low (setWidth_replaceLow _ _)).trans (by decide)

/-- The test of a low byte. -/
theorem byte_ne (h : (SBool.cmp .eq .W8 (.bin .and .W8 a a) (.lit 0)).eval env = false) : byteOf (a.eval env) 0 ≠ 0 :=
  fun h0 ↦ by
    have h1 : low .W8 (a.eval env) = low .W8 0#64 := by
      apply BitVec.eq_of_toNat_eq
      have h2 := congrArg UInt8.toNat h0
      rw [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat'] at h2
      rw [toNat_low, toNat_low]
      exact h2
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, h1] at h
    exact absurd h (by decide)

end

section
variable [Host] {rt : Runtime} {S S' k N : Nat} {σ0 σ : RtState} {tb : BitVec 64} {R L : List Blk} {m0 : MachineData}
  {xs ex : List (Nat × BitVec 64)} {cap p c q len : BitVec 64} {st : MachineState}

/-- **After the old block is freed**, from directive `447`: the new cgroup in R12 and R13. -/
theorem e447_run (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 tb m0) (hS : fsz ≤ S) {q2 k2 : BitVec 64}
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk p cap.toNat ++ bufBlk q2 k2.toNat) [(112, cap), (120, p)] st.data)
    (hr : Rest cap p N st.data) (h12 : reg st.data .r12 = q2) (h13 : reg st.data .r13 = k2) (hk : k2 ≠ noCg)
    (hpc : st.pc = Host.addrOf (k + 447)) : Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hL : bufBlk p cap.toNat ++ bufBlk q2 k2.toNat = bufBlk p cap.toNat ++ cgB k2 q2 := by
    rw [cgB, ite_eq_right hk]
  refine Cr.step0 (j := 0) (ex' := [(112, cap), (120, p)]) hp w447 he hS hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 16, 24), (0, 48, 56), (0, 104, 112), (0, 152, 153)] (by decide +kernel) rfl (fun _ h ↦ h)
    (miss_of [112, 120] rfl (by decide +kernel)) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  all_goals
    have hC1 := ((h.cr 8 rfl).addW (o := 16) (x := k2) (h.word (by decide) (v := .reg .r13) (by decide +kernel)
      h13)).addW (o := 104) (x := q2) (h.word (by decide) (v := .reg .r12) (by decide +kernel) h12)
    rw [hL] at hC1
  · have hC2 := hC1.withFr (ex' := base cap p q2 k2) (hC1.fr.sub fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h])
    have hn : Nl st1.data := by
      unfold Nl
      rw [show reg st1.data .rbp = reg st.data .rbp from h.hm.regs .rbp _ rfl]
      exact nl_of h.hc.1
    exact .done _ (next144 ⟨⟨σ, hC2⟩, fun _ ↦ Nat.le_refl _, hr.leaf h.hm (by decide +kernel)⟩ hn
      ((h.hm.regs .r13 _ rfl).trans h13) h.pc)
  all_goals
    have hC2 := hC1.addW (o := 48) (x := k2) (h.word (by decide) (v := .reg .r13) (by decide +kernel) h13)
    refine .done _ (.inl (found (by first | exact .inl h.pc | exact .inr h.pc) hk (Nat.le_refl _) hC2 fun x hx ↦ ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h | h | h | h <;> simp [h]

/-- **The new cgroup**, from directive `442`: its block at R12, its length in R13; the old one's block is freed if DL is
set. -/
theorem e442_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {q2 k2 : BitVec 64}
    (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk q2 k2.toNat ++ (bufBlk p cap.toNat ++ cgB c q)) (xs ++ base cap p q len)
      st.data)
    (hr : Rest cap p N st.data) (h12 : reg st.data .r12 = q2) (h13 : reg st.data .r13 = k2) (hk : k2 ≠ noCg)
    (hf : Flag c (reg st.data .rdx)) (hpc : st.pc = Host.addrOf (k + 442)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  have hq : (Sym.load 0 104 8).eval (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 447)).toBitVec) = q :=
    hC.fr.load (List.mem_append_left _ (List.mem_append_right _ (by simp)))
  refine Cr.stepSlot (j := 447) (ex' := [(112, cap), (120, p)]) hp w442 (by simp [runtimeSyms]) he hS1 hC hpc
    (by decide +kernel) [(0, 0, 8), (0, 16, 24), (0, 104, 112), (0, 152, 153)] (by decide +kernel) rfl two_sub
    (miss_of [112, 120] rfl (by decide +kernel)) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · have hC1 := ((h.cr 8 rfl).addW (o := 16) (x := k2) (h.word (by decide) (v := .reg .r13) (by decide +kernel)
      h13)).addW (o := 104) (x := q2) (h.word (by decide) (v := .reg .r12) (by decide +kernel) h12)
    have hC2 := (hC1.withFr (ex' := base cap p q2 k2) (hC1.fr.sub fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with h | h | h | h <;> simp [h])).leak (tk := cgB c q) (L' := bufBlk p cap.toNat ++ cgB k2 q2) (by
        rw [cgB, cgB, ite_eq_right hk, ← List.append_assoc]
        refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
        exact List.perm_append_comm)
    exact e436_run (xs := []) hp he hS1 ⟨⟨σ, hC2⟩, fun _ ↦ Nat.le_refl _, hr.leaf h.hm (by decide +kernel)⟩
      ((h.hm.regs .r13 _ rfl).trans h13) h.pc
  · obtain ⟨hc, h0⟩ := hf (byte_ne h.hc.1)
    have hcb : cgB c q = [(q, c.toNat)] := by
      rw [cgB, ite_eq_right hc, bufBlk, ite_eq_right fun h : c.toNat = 0 ↦ h0 (BitVec.eq_of_toNat_eq h)]
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc ((h.hm.regs .rdi _ rfl).trans hq) (n := c.toNat)
      (L' := bufBlk p cap.toNat ++ bufBlk q2 k2.toNat) (by
        rw [hcb, ← List.append_assoc]
        refine List.perm_append_comm.trans (List.Perm.append_left _ ?_)
        exact List.perm_append_comm) (keptOk_of [112, 120] rfl (by decide +kernel))) fun st2 ⟨⟨g1, σ', hC2⟩, g2, _⟩ ↦ ?_
    exact e447_run hp he hS1 hC2 ((hr.leaf h.hm (by decide +kernel)).sav g2)
      ((g2 .r12 rfl).trans ((h.hm.regs .r12 _ rfl).trans h12)) ((g2 .r13 rfl).trans ((h.hm.regs .r13 _ rfl).trans h13))
        hk
      g1

/-- **`memcpy`'s return**, `432`: the flag is reloaded. -/
theorem e432_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S)
    {q2 k2 f : BitVec 64} (hC : Cr rt S σ0 tb R m0 8 σ (bufBlk q2 k2.toNat ++ (bufBlk p cap.toNat ++ cgB c q))
      ([(64, f)] ++ base cap p q len) st.data)
    (hr : Rest cap p N st.data) (h12 : reg st.data .r12 = q2) (h13 : reg st.data .r13 = k2) (hk : k2 ≠ noCg)
    (hf : Flag c f) (hpc : st.pc = Host.addrOf (k + 432)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w432 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) (base_miss (by decide +kernel))
    ⟨fun st1 h ↦ ?_, trivial⟩
  refine e442_run (xs := []) hp hfr he hS (h.cr 8 rfl) (hr.leaf h.hm (by decide +kernel))
    ((h.hm.regs .r12 _ rfl).trans h12) ((h.hm.regs .r13 _ rfl).trans h13) hk ?_ h.pc
  have h1 : byteOf ((Sym.load 0 64 4).eval (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec)) 0 = byteOf f 0 := by
    have h2 : (cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec).mem0.get?
        ((cenv m0 [] [] st.data (Host.addrOf (k + 0)).toBitVec).base 0 + BitVec.ofNat 64 (64 + 0)) = some (byteOf f 0)
            :=
      WordAt.bytes (hC.fr.saved (64, f) (List.mem_append_left _ (by simp))) 0 (by decide)
    refine (byteOf_load (by decide) (by decide)).trans ?_
    rw [h2]
    rfl
  unfold Flag
  rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl, h1]
  exact hf

/-- **The path's copy**, from directive `414`: `k` bytes at RCX. -/
theorem e414_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hal : RustAllocSpec rt S') (hcp : MemcpySpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hF : Fs rt S σ0 tb R m0 N xs cap p c q len st.data)
    (hf : Flag c (reg st.data .rdx)) {o kk : Nat} (hcx : reg st.data .rcx = p + BitVec.ofNat 64 o)
    (h13 : (reg st.data .r13).toNat = kk) (hle : o + kk ≤ cap.toNat) (hpc : st.pc = Host.addrOf (k + 414)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨σ, hC⟩, -, hr⟩ := hF
  have hlt := (reg st.data .r13).isLt
  have stop : ∀ {st1 : MachineState}, TopoStop st1 → Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st1 :=
    fun h ↦ .done _ (.inl (.inr (.inr h)))
  refine Cr.step0 (j := 424) (ex' := base cap p q len) hp w414 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 0, 8), (0, 64, 68)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h)
    (base_miss (by decide +kernel)) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · -- No byte: a stop.
    have hC1 := h.cr 8 rfl
    exact Cr.step0 (j := 2740) (ex' := base cap p q len) hp w2733 he hS1 hC1 h.pc (by decide +kernel)
      ⟨hC1.fr.rsp, trivial⟩ trivial [(0, 0, 8), (0, 64, 68)] (by decide +kernel) rfl (fun _ h ↦ h)
      (base_miss (by decide +kernel)) ⟨fun st2 h2 ↦ stop (.of_call .emptyPath hp h2.pc trivial), trivial⟩
  all_goals
    have hne : reg st.data .r13 ≠ 0 := ne64 h.hc.2.1
    have hpos := pos_of_ne hne
    have e13 : reg st1.data .r13 = reg st.data .r13 - BitVec.ofNat 64 1 := (h.hm.regs .r13 _ rfl).trans sub64
    have n13 : (reg st1.data .r13).toNat = kk - 1 := by
      rw [e13, nsub (by rw [nlit (by decide)]; exact hpos), nlit (by decide), h13]
    have hk2 : reg st1.data .r13 ≠ noCg := fun h0 ↦ by
      have h1 := congrArg BitVec.toNat h0
      rw [n13] at h1
      have h2 : noCg.toNat = 2 ^ 64 - 1 := by decide
      omega
    have hr1 := hr.leaf h.hm (by decide +kernel)
  · -- One byte: the empty path.
    have h0 : reg st1.data .r13 = 0 := e13.trans (sub64.symm.trans (eqv h.hc.1))
    refine e442_run (σ := σ) (q := q) (len := len) (q2 := 1#64) (k2 := 0#64) (xs := []) hp hfr he hS ?_ hr1
        (h.hm.regs .r12 _ rfl) h0 (by decide)
      (by rw [show reg st1.data .rdx = reg st.data .rdx from h.hm.regs .rdx _ rfl]; exact hf) h.pc
    exact h.cr 8 rfl
  · have hne1 : reg st1.data .r13 ≠ 0 := fun h0 ↦ nev h.hc.1 (sub64.trans (e13.symm.trans h0))
    have hC1 := h.cr 0 rfl
    obtain ⟨f, hw⟩ := hC1.anyWord he hS1 (o := 64) (by decide)
    -- The flag's byte in the frame.
    have hfb : byteOf f 0 = byteOf (reg st.data .rdx) 0 := by
      have h1 := byte_written h.hm (r := 0) (o := 64) (n := 4) (i := 0) (sz := fsz + 8) rfl (by decide)
        (v := .un .trunc .W32 (.reg .rdx)) (by decide +kernel) (by decide)
      exact (Option.some.inj ((WordAt.bytes hw 0 (by decide)).symm.trans h1)).trans (byte_trunc _)
    have edi : reg st1.data .rdi = reg st1.data .r13 := (h.hm.regs .rdi _ rfl).trans (h.hm.regs .r13 _ rfl).symm
    have esi : (reg st1.data .rsi).toNat = 1 := congrArg BitVec.toNat (h.hm.regs .rsi _ rfl)
    have e14 : reg st1.data .r14 = p + BitVec.ofNat 64 o := (h.hm.regs .r14 _ rfl).trans hcx
    refine Eventually.bind (Spec.apply (hal σ) h.pc.1 ⟨(hC1.callPre he hS).1, by rw [edi]; exact pos_of_ne hne1,
      ⟨0, esi⟩, (by call_rule hC1.fr.df)⟩) fun st2 ⟨g1, g2, ⟨σ', ha⟩, g3⟩ ↦ ?_
    have e := Eff.of_allocated ha g3
    rw [edi, n13] at e
    have hsv := e.post.1.1
    have hC2 := (hC1.addW hw).call he hS e g2 (L' := bufBlk p cap.toNat ++ cgB c q) (.refl _) (fun _ h ↦ h.elim)
      (ex' := [(64, f)] ++ base cap p q len) (fun _ h ↦ h) (keptOk_of [64, 112, 120, 104, 16] rfl (by decide +kernel))
      fun _ _ _ _ h ↦ h
    have hr2 := hr1.sav hsv
    have h132 : reg st2.data .r13 = reg st1.data .r13 := hsv .r13 rfl
    have hkk : kk - 1 ≠ 0 := fun h0 ↦ hne1 (BitVec.eq_of_toNat_eq (n13.trans h0))
    refine Cr.stepSlot (j := 432) (ex' := [(64, f)] ++ base cap p q len) hp w424 (by simp [runtimeSyms]) he hS1 hC2
      (g1.trans h.pc.2) (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ h)
      (miss_of [64, 112, 120, 104, 16] rfl (by decide +kernel)) ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    · have hC3 := h3.cr 8 rfl
      exact Cr.step0 (j := 2765) (ex' := []) hp w2761 he hS1 hC3 h3.pc (by decide +kernel) ⟨hC3.fr.rsp, trivial⟩ trivial
        [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ nomatch h) (by decide +kernel)
        ⟨fun st4 h4 ↦ stop (.of_call .cgroupPath hp h4.pc (one_ne (h4.hm.regs .rdi _ rfl))), trivial⟩
    · have hq2 : reg st2.data .rax ≠ 0 := ne64 h3.hc.1
      have hC3 := h3.cr 0 rfl
      rw [ite_eq_right hq2] at hC3
      have e133 : reg st3.data .r13 = reg st1.data .r13 := (h3.hm.regs .r13 _ rfl).trans h132
      have e12 : reg st3.data .r12 = reg st2.data .rax := h3.hm.regs .r12 _ rfl
      refine Eventually.bind (hC3.cpy he hcp hS h3.pc (p := p) (cap := cap.toNat) (o := o + 1) (Nat.pos_of_ne_zero hkk)
        buf_mem (by omega) (h3.hm.regs .rdi _ rfl) ?_ ?_ (keptOk_of [64, 112, 120, 104, 16] rfl (by decide +kernel)))
        fun st4 ⟨⟨g5, σ4, hC4⟩, g6⟩ ↦ ?_
      · rw [show reg st3.data .rsi = _ from h3.hm.regs .rsi _ rfl, add64, ← addr_add]
        exact congrArg (· + BitVec.ofNat 64 1) ((hsv .r14 rfl).trans e14)
      · rw [show reg st3.data .rdx = _ from h3.hm.regs .rdx _ rfl]
        exact (congrArg BitVec.toNat h132).trans n13
      · refine e432_run (σ := σ4) (q := q) (len := len) (q2 := reg st2.data .rax) (k2 := reg st1.data .r13) hp hfr he hS
          (f := f) ?_
          ((hr2.leaf h3.hm (by decide +kernel)).sav g6) ((g6 .r12 rfl).trans e12) ((g6 .r13 rfl).trans e133) hk2
          (by unfold Flag; rw [hfb]; exact hf) g5
        rw [n13, bufBlk, ite_eq_right hkk]
        exact hC4

/-- **No cgroup yet**, from directive `409`: a line of version 2 gives one. -/
theorem e409_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hal : RustAllocSpec rt S') (hcp : MemcpySpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) (hF : Fs rt S σ0 tb R m0 N xs cap p noCg q len st.data)
    {o kk : Nat} (hcx : reg st.data .rcx = p + BitVec.ofNat 64 o) (h13 : (reg st.data .r13).toNat = kk)
    (hle : o + kk ≤ cap.toNat) (hpc : st.pc = Host.addrOf (k + 409)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF
  refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w409 he hS1 hC hpc (by decide +kernel) ⟨hC.fr.rsp, trivial⟩
    trivial [(0, 56, 57)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h) (base_miss (by decide +kernel))
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · exact e434_run (xs := []) hp he hS1 ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩ h.pc
  · refine e414_run (xs := []) hp hfr hal hcp he hS ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm (by decide +kernel)⟩ ?_
      ((h.hm.regs .rcx _ rfl).trans hcx) ((congrArg BitVec.toNat (h.hm.regs .r13 _ rfl)).trans h13) hle h.pc
    rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl]
    exact fun h0 ↦ absurd (show byteOf (BitVec.ofNat 64 0) 0 = 0 by decide) h0

/-- **The controller `cpu` is named**, from directive `392`: a line of version 1. -/
theorem e392_run (hp : NativeRustcX64.Placed code k) (hfr : FreeSpec rt S') (hal : RustAllocSpec rt S') (hcp : MemcpySpec rt S')
    (he : Ent rt S σ0 tb m0) (hS : fsz + S' ≤ S) {a kk : BitVec 64}
    (hF : Fs rt S σ0 tb R m0 N (fieldW a kk c) cap p c q len st.data) {o : Nat} (ha : a = p + BitVec.ofNat 64 o)
    (hle : o + kk.toNat ≤ cap.toNat) (hpc : st.pc = Host.addrOf (k + 392)) :
    Eventually (step1 Host.exe) (Next rt S k σ0 tb R m0 N) st := by
  have hS1 : fsz ≤ S := by omega
  obtain ⟨⟨σ, hC⟩, hle', hr⟩ := hF
  have ld : ∀ {o x}, (o, x) ∈ fieldW a kk c ++ base cap p q len → (Sym.load 0 o 8).eval
      (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 404)).toBitVec) = x := fun h ↦
    hC.fr.load (List.mem_append_left _ h)
  have l48 : (cenv m0 [] [(gotAddr "free", 8)] st.data (Host.addrOf (k + 404)).toBitVec).load 0 48 8 = c :=
    ld (o := 48) (x := c) (by simp)
  refine Cr.stepSlot (j := 404) (ex' := base cap p q len) hp w392 (by simp [runtimeSyms]) he hS1 hC hpc
    (by decide +kernel) [(0, 0, 8)] (by decide +kernel) rfl (fun _ h ↦ List.mem_append_right _ h)
    (base_miss (by decide +kernel)) ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  · refine e414_run (xs := []) (kk := kk.toNat) hp hfr hal hcp he hS ⟨⟨σ, h.cr 8 rfl⟩, hle', hr.leaf h.hm
      (by decide +kernel)⟩ ?_ (((h.hm.regs .rcx _ rfl).trans (ld (o := 248) (x := a) (by simp))).trans ha)
      (congrArg BitVec.toNat ((h.hm.regs .r13 _ rfl).trans (ld (o := 64) (x := kk) (by simp)))) hle h.pc
    rw [show reg st1.data .rdx = _ from h.hm.regs .rdx _ rfl]
    refine fun hb ↦ ⟨fun h0 ↦ hb (flag_off ?_), fun h0 ↦ hb (flag_off ?_)⟩
    all_goals
      simp only [SBool.eval, Sym.eval, l48, h0]
      decide
  · -- A line of version 2 after one of version 1 is left out, with the old cgroup's empty buffer.
    exact e436_run (xs := []) hp he hS1 (Fs.none (h.cr 8 rfl) (hr.leaf h.hm (by decide +kernel))) (h.hm.regs .r13 _ rfl)
      h.pc
  · have hc := h.hc.1
    have hc1 : c ≠ noCg := fun h0 ↦ by
      simp only [SBool.eval, Sym.eval, l48, h0] at hc
      exact absurd hc (by decide)
    have hc0 : c ≠ 0 := fun h0 ↦ by
      simp only [SBool.eval, Sym.eval, l48, h0] at hc
      exact absurd hc (by decide)
    have hcb : cgB c q = [(q, c.toNat)] := by
      rw [cgB, ite_eq_right hc1, bufBlk, ite_eq_right fun h : c.toNat = 0 ↦ hc0 (BitVec.eq_of_toNat_eq h)]
    refine Eventually.bind ((h.cr 0 rfl).free hfr he hS h.pc
      ((h.hm.regs .rdi _ rfl).trans (ld (o := 104) (x := q) (by simp))) (n := c.toNat) (L' := bufBlk p cap.toNat) (by
        rw [hcb]
        exact List.perm_append_comm) base_ok) fun st2 ⟨⟨g1, σ', hC2⟩, g2, _⟩ ↦ ?_
    have hr2 := (hr.leaf h.hm (by decide +kernel)).sav g2
    refine Cr.step0 (j := 0) (ex' := base cap p q len) hp w404 he hS1 hC2 g1 (by decide +kernel) ⟨hC2.fr.rsp, trivial⟩
      trivial [] (by decide +kernel) rfl (fun _ h ↦ h) (base_miss (by decide +kernel))
      ⟨fun st3 h3 ↦ ?_, fun st3 h3 ↦ ?_, trivial⟩
    all_goals
      have hC3 := h3.cr 8 rfl
      rw [← List.append_nil (bufBlk p cap.toNat)] at hC3
    · have hn : Nl st3.data := by
        unfold Nl
        rw [show reg st3.data .rbp = reg st2.data .rbp from h3.hm.regs .rbp _ rfl]
        exact nl_of h3.hc.1
      exact .done _ (next146 (Fs.none (xs := []) hC3 (hr2.leaf h3.hm (by decide +kernel))) hn (h3.hm.regs .r8 _ rfl)
        h3.pc)
    · exact .done _ (.inl (notFound h3.pc hC3 (two_sub (xs := []))))

end

end

end Cgroup

end ProverAsm.Runtime.Topo.PerfCores
