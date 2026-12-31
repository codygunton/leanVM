module

public import ProverAsm.Runtime.X64.Topology.Inner.ReadLoop
public import ProverAsm.Runtime.X64.Topology.Inner.ReadScan
import all ProverAsm.Runtime.X64.Topology.Inner.ReadWalks
-- `rfl` on a register's value at the entry.
import all Kraken.X64.Semantics

/-!
# `fs::read_to_string` meets its contract

The start: the path is copied to the frame with a zero byte after it (`ReadScan`), or to the heap if it is long, and the
file is opened (`opened`). `try_statx`, or `fstat64` where the kernel does not have the call, gives a size to start with
(`at104`, `at134`), any number; the `Vec` gets a block of that size (`at385`), or none. Then the reads
(`ReadLoop.lean`).
-/

namespace ProverAsm.Runtime.Topo.Inner.ReadFs

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.ReadToStringInner (code jumpTargets)
open ProverAsm.Runtime.Topo.Read (osf la)

@[expose] public section

/-- The frame's words for the open: the address of the options, and the options. -/
abbrev exO (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(400, fr 560 m0 + BitVec.ofNat 64 408), (408, optW), (416, 1#64)]

/-- The size that the code rounds: 1024 more than the hint. -/
abbrev s1024 : Sym := .bin .add .W64 (.reg .rbx) (.lit 1024)

/-- Its rest by 8192. -/
abbrev sRest : Sym := .bin .and .W32 (.un .trunc .W32 s1024) (.lit 8191)

/-- It rounded up, unless that overflows. -/
abbrev sUp : Sym := .bin .add .W64 (.lit 9216) (.bin .sub .W64 (.reg .rbx) sRest)

/-- **The size of the first read.** -/
abbrev sizeS : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 sRest sRest) (.lit 0)) s1024
  (.ite (.not (.cmp .ult .W64 sUp s1024)) sUp (.lit 8192))

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ0 σ : RtState} {tb e : BitVec 64} {R L : List Blk}
  {m0 m : MachineData} {ex : List (Nat × BitVec 64)} {ws : List (Nat × Nat × BitVec 64)}

/-- **The first read's size is not zero.** -/
theorem size_ne {env : Env} (h : (env.regs .rbx).toNat < 2 ^ 63) : sizeS.eval env ≠ 0#64 := by
  have ha : (s1024.eval env).toNat = (env.regs .rbx).toNat + 1024 := by
    rw [add64]
    show (env.regs .rbx + BitVec.ofNat 64 1024).toNat = _
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 1024).toNat = 1024 from rfl, Nat.mod_eq_of_lt (by omega)]
  have h0 : ∀ {x : BitVec 64}, 1024 ≤ x.toNat → x ≠ 0#64 := fun {x} h1 h2 ↦ by
    subst h2
    exact absurd h1 (by decide)
  cases hc : (SBool.cmp .eq .W64 (.bin .and .W64 sRest sRest) (.lit 0)).eval env
  · rw [HashSet.ite_false hc]
    cases hd : (SBool.not (.cmp .ult .W64 sUp s1024)).eval env
    · rw [HashSet.ite_false hd, Sym.eval]
      decide
    · rw [HashSet.ite_true hd]
      have := le64 (not_true hd)
      exact h0 (by omega)
  · rw [HashSet.ite_true hc]
    exact h0 (by omega)

/-- The path at a callee's entry. -/
theorem St.pathC (h : St rt S 560 σ0 [] R (hd m0) m0 0 σ L ex ws m) (c : Ctx rt S 560 σ0 tb [] R (hd m0) m0)
    (hS : 560 + S' ≤ S) {a : BitVec 64} {n : Nat} (hc : CallerBytes σ0 S m0 a n) : CallerBytes σ S' m a n :=
  h.body.callerBytes c.pre h.rsp0 hS hc fun _ _ ↦ not_inBlks_nil

end

section
variable [Host] {rt : Runtime} {S k n : Nat} {s : Stk} {σ0 σ : RtState} {tb e : BitVec 64} {Rt : Retries rt}
  {R : List Blk} {m0 m : MachineData} {P C N M H : BitVec 64} {ex : List (Nat × BitVec 64)} {st : MachineState}
  {ki : Nat}

variable (hp : NativeRustcX64.Placed code k) (c : Ctx rt S 560 σ0 tb [] R (hd m0) m0)
include hp c

/-! ## The `Vec` and the first size -/

/-- **The first probe**, for a `Vec` with little or no memory. -/
theorem at200 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exL P C N M) [] st.data) (hle : N.toNat ≤ C.toNat)
    (hM : M ≠ 0#64) (h13 : reg st.data .r13 = reg m0 .rdi) (hpc : st.pc = Host.addrOf (k + 200)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w200 hpc 204 (exL P C N M) [] [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  refine Eventually.bind (probe c D (hf.state 0 rfl rfl) hle
    ((hf.hm.regs .rsi _ rfl).trans (eval_ptr (sz := 568) rfl 488)) hf.pc) fun st2 h2 ↦ ?_
  rcases h2 with ⟨h2, σ', P', C', N', h3, hle', hs, hr⟩ | h2
  swap
  · exact .done _ (.inr h2)
  have h13' : reg st2.data .r13 = reg m0 .rdi := ((hs .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13
  have sub : ∀ q ∈ exW P' C' N', q ∈ exL P' C' N' M := fun q hq ↦ by
    simp only [exL, exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl <;> simp
  refine h3.go0 (n := 1) c hp w204 h2 0 (exL P' C' N' M) [] [(0, 464, 472)] (hr0 h3) ⟨fun st3 hf3 ↦ ?_,
    fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
  · -- An empty file.
    refine at412 hp c D ((hf3.state 8 rfl rfl).sub sub fun _ h ↦ h) hle' ((hf3.hm.regs .r13 _ rfl).trans h13')
      (fun h0 ↦ absurd ?_ h0) hf3.pc
    rw [show reg st3.data .r12 = 0#64 from hf3.hm.regs .r12 _ rfl]
    rfl
  · exact rounds hp c D hi _ σ' P' C' N' M st3 rfl ⟨hf3.state 8 rfl rfl, hle', hM,
      (hf3.hm.regs .r13 _ rfl).trans h13', (hf3.hm.regs .rbx _ rfl).trans (h3.fl (o := 488) (by simp)),
      (hf3.hm.regs .r14 _ rfl).trans (h3.fl (o := 504) (by simp))⟩
      (.inl ⟨hf3.pc, (congrArg BitVec.toNat (hf3.hm.regs .rcx (.lit 0) rfl)).trans_le (Nat.zero_le _)⟩)
  · refine at412 hp c D ((hf3.state 8 rfl rfl).sub sub fun _ h ↦ h) hle' ((hf3.hm.regs .r13 _ rfl).trans h13')
      (fun _ ↦ ?_) hf3.pc
    rw [show reg st3.data .r14 = reg st2.data .rdx from hf3.hm.regs .r14 _ rfl]
    rcases hr with ⟨h4, -⟩ | ⟨-, h4, -⟩
    · have h5 : reg st2.data .rax = 1#64 := of_decide_eq_true (eq64.symm.trans (not_false hf3.hc.1))
      rw [h4] at h5
      exact absurd h5 (by decide)
    · exact h4

/-- No reason for a probe. -/
theorem at165 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exL P C 0#64 M) [] st.data) (hM : M ≠ 0#64)
    (h13 : reg st.data .r13 = reg m0 .rdi) (h12 : reg st.data .r12 = C) (hpc : st.pc = Host.addrOf (k + 165)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st :=
  h.go0 (n := 1) c hp w165 hpc 0 (exL P C 0#64 M) [] [(0, 464, 472)] (hr0 h) ⟨fun st1 hf ↦
    rounds hp c D hi _ σ P C 0#64 M st1 rfl ⟨hf.state 8 rfl rfl, Nat.zero_le _, hM, (hf.hm.regs .r13 _ rfl).trans h13,
      (hf.hm.regs .rbx _ rfl).trans h12, hf.hm.regs .r14 _ rfl⟩
      (.inl ⟨hf.pc, (congrArg BitVec.toNat (hf.hm.regs .rcx (.lit 0) rfl)).trans_le (Nat.zero_le _)⟩), trivial⟩

/-- **The size of the first read**, from the hint `H`. -/
theorem at147 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exW P C 0#64) [] st.data)
    (hH : (reg st.data .rbx).toNat < 2 ^ 63) (h13 : reg st.data .r13 = reg m0 .rdi) (h12 : reg st.data .r12 = C)
    (hpc : st.pc = Host.addrOf (k + 147)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hM := size_ne (env := wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) hH
  have key : ∀ {lf : Leaf} {st1 : MachineState}, Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat) (exW P C 0#64) []
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) k [(0, 472, 480)] st.data lf st1 →
      lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int)) →
      ((List.range 8).all fun i ↦ decide (findWrite 0 (472 + i) lf.S.mem = some (sizeS, i))) = true →
      St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exL P C 0#64 (sizeS.eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec))) [] st1.data :=
    fun {lf st1} hf h1 h2 h3 ↦ by
      refine ((hf.state 8 h1 h2).fadd (hf.fw 472 sizeS 8 (lt8 _) (by decide) h3)).sub (fun q hq ↦ ?_) fun _ h ↦ h
      simp only [exL, exW, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with rfl | rfl | rfl | rfl <;> simp
  exact h.go0 (n := 1) c hp w147 hpc 0 (exW P C 0#64) [] [(0, 472, 480)] (hr0 h)
    ⟨fun st1 hf ↦ at165 hp c D hi (key hf rfl rfl (by decide +kernel)) hM ((hf.hm.regs .r13 _ rfl).trans h13)
        ((hf.hm.regs .r12 _ rfl).trans h12) hf.pc,
      fun st1 hf ↦ at200 hp c D hi (key hf rfl rfl (by decide +kernel)) (Nat.zero_le _) hM
        ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc,
      fun st1 hf ↦ at165 hp c D hi (key hf rfl rfl (by decide +kernel)) hM ((hf.hm.regs .r13 _ rfl).trans h13)
        ((hf.hm.regs .r12 _ rfl).trans h12) hf.pc, trivial⟩

/-- **A block of the size that the file has**, or an error. -/
theorem at385 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] (exW 1#64 0#64 0#64) [] st.data)
    (hH : reg st.data .rbx ≠ 0#64) (h13 : reg st.data .r13 = reg m0 .rdi) (hpc : st.pc = Host.addrOf (k + 385)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w385 hpc 391 (exW 1#64 0#64 0#64) [] [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.grow.2
  have h1 := hf.state 0 rfl rfl
  have hdi : reg st1.data .rdi = fr 560 m0 + BitVec.ofNat 64 8 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 8)
  have hsi : reg st1.data .rsi = 0#64 := hf.hm.regs .rsi _ rfl
  have hcx : reg st1.data .rcx = reg st.data .rbx := hf.hm.regs .rcx _ rfl
  have hbx1 : reg st1.data .rbx = reg st.data .rbx := hf.hm.regs .rbx _ rfl
  have hno : bufBlk (reg st1.data .rdx) (reg st1.data .rsi).toNat = [] := by
    rw [hsi]
    rfl
  obtain ⟨ho, -⟩ := h1.fOut c hS (o := 8) (n := 24) (by decide) (by decide) (by decide)
  have hpos : 0 < (reg st.data .rbx).toNat := Nat.pos_of_ne_zero fun h0 ↦ hH (BitVec.eq_of_toNat_eq h0)
  refine Eventually.bind (Spec.apply (D.grow.1 σ) hf.pc.1 ⟨?_, ?_, ?_, ?_⟩) fun st2 ⟨g1, g2, σ', g3⟩ ↦ ?_
  · rw [hno]; exact h1.call0 c hS
  · rw [hdi]; exact ho.1
  · rw [hno]; exact fun _ _ ↦ not_inBlks_nil
  · rw [hcx]; exact hpos
  rw [hno, hdi, hcx] at g3
  have hG : ∀ q, InRange (fr 560 m0 + BitVec.ofNat 64 8) 24 q → CallG 560 (hd m0) m0 [(8, 24)] [] q :=
    fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, hq⟩
  have h488 : ∀ {σ : RtState} {L : List Blk} {m : MachineData} {d : Nat} {ex : List (Nat × BitVec 64)}
      {ret : BitVec 64}, St rt S 560 σ0 [] R (hd m0) m0 d σ L ex [] m → (488, 0#64) ∈ ex →
      (Sym.load 0 488 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] m ret) = 0#64 := fun h hx ↦ h.fl (o := 488) hx
  rcases g3 with ⟨ef, w1⟩ | ⟨q, ef, hlt, w1, w2⟩
  · -- No memory.
    have h2 := h1.call c hS ef g2 (L' := []) (.refl _) [(8, 24)] [] hG (exW 1#64 0#64 0#64) [] rfl rfl rfl (by simp)
      (fun _ h ↦ h)
    have hb : (Sym.load 0 8 1).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 1 := load_fr (word_low w1 (by decide) (by decide))
    have h132 : reg st2.data .r13 = reg m0 .rdi := ((ef.post.1.1 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13
    refine h2.go0 (n := 1) c hp w391 (g1.trans hf.pc.2) 0 [] [] [(0, 488, 504), (1, 0, 16)] (hr1 h2 h132)
      ⟨fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
    · have h3 : CmpOp.apply .eq .W8 ((Sym.load 0 8 1).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data
          (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 0) = true := hf3.hc.1
      rw [hb] at h3
      exact absurd h3 (by decide)
    · have h3 := of_decide_eq_false (eq64.symm.trans (not_true hf3.hc.1))
      rw [h488 h2 (by simp)] at h3
      exact absurd rfl h3
    · have v1 := hf3.gw 0 0 (.lit 18446744073709551615) (by decide : 0 < 1) (by decide) (by decide +kernel)
      have v2 := hf3.gw 0 8 (.lit 163208757251) (by decide : 0 < 1) (by decide) (by decide +kernel)
      exact at446 hp c D (((hf3.state 8 rfl rfl).gadd (by decide : 0 < 1) (by decide) v2).gadd (by decide : 0 < 1)
        (by decide) v1) (.inl ⟨rfl, _, oom_ok, rfl⟩) hf3.pc
  · have h2 := h1.call c hS ef g2 (L' := []) (.refl _) [(8, 24)] [] hG (exW 1#64 0#64 0#64) [] rfl rfl rfl (by simp)
      (fun _ h ↦ h)
    rw [List.append_nil, show [(q, (reg st.data .rbx).toNat)] = bufBlk q (reg st.data .rbx).toNat from
      (ite_eq_right (by omega)).symm] at h2
    rw [show fr 560 m0 + BitVec.ofNat 64 8 + 8#64 = fr 560 m0 + BitVec.ofNat 64 16 from addr_add _ 8 8] at w2
    have hb : (Sym.load 0 8 1).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) =
        BitVec.ofNat 64 0 := load_fr (word_low w1 (by decide) (by decide))
    have h132 : reg st2.data .r13 = reg m0 .rdi := ((ef.post.1.1 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13
    have hbx2 : reg st2.data .rbx = reg st.data .rbx := (ef.post.1.1 .rbx rfl).trans hbx1
    have no : ∀ {b : Bool}, (SBool.cmp .eq .W8 (.load 0 8 1) (.lit 0)).eval (wenv 560 m0 (hdr (hd m0) ++ []) []
        st2.data (Host.addrOf (k + 0)).toBitVec) = b → b = true := fun {b} h3 ↦ by
      have h4 : CmpOp.apply .eq .W8 ((Sym.load 0 8 1).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data
          (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 0) = b := h3
      rw [hb] at h4
      rw [← h4]
      decide
    refine h2.go0 (n := 1) c hp w391 (g1.trans hf.pc.2) 0 [(504, 0#64)] [] [(0, 488, 504), (1, 0, 16)] (hr1 h2 h132)
      ⟨fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
    · have v1 := hf3.fw 488 (.reg .rbx) 8 (lt8 _) (by decide) (by decide +kernel)
      have v2 := hf3.fw 496 (.load 0 16 8) 8 (lt8 _) (by decide) (by decide +kernel)
      rw [show (Sym.reg .rbx).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) =
        reg st.data .rbx from hbx2] at v1
      rw [show (Sym.load 0 16 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data (Host.addrOf (k + 0)).toBitVec) = q
        from (load_fr w2).trans (ofNat_self q)] at v2
      exact at147 hp c D hi (((hf3.state 8 rfl rfl).fadd v2).fadd v1)
        (by rw [show reg st3.data .rbx = reg st2.data .rbx from hf3.hm.regs .rbx _ rfl, hbx2]; exact hlt)
        ((hf3.hm.regs .r13 _ rfl).trans ((BitVec.add_zero _))) ((hf3.hm.regs .r12 _ rfl).trans hbx2) hf3.pc
    · exact absurd (no hf3.hc.2.1) (by decide)
    · exact absurd (no hf3.hc.2.1) (by decide)

/-- **The hint is in RBX**: any number. -/
theorem at140 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [] [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 140)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have key : ∀ {lf : Leaf} {st1 : MachineState}, Lf rt S 560 σ0 [] R (hd m0) m0 σ [] [] []
      (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) k [(0, 488, 512)] st.data lf st1 →
      lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int)) →
      ((List.range 8).all fun i ↦ decide (findWrite 0 (488 + i) lf.S.mem = some (.lit 0, i))) = true →
      ((List.range 8).all fun i ↦ decide (findWrite 0 (496 + i) lf.S.mem = some (.lit 1, i))) = true →
      ((List.range 8).all fun i ↦ decide (findWrite 0 (504 + i) lf.S.mem = some (.lit 0, i))) = true →
      St rt S 560 σ0 [] R (hd m0) m0 8 σ [] (exW 1#64 0#64 0#64) [] st1.data := fun hf h1 h2 h3 h4 h5 ↦
    (((hf.state 8 h1 h2).fadd (hf.fw 504 (.lit 0) 8 (lt8 _) (by decide) h5)).fadd
      (hf.fw 496 (.lit 1) 8 (lt8 _) (by decide) h4)).fadd (hf.fw 488 (.lit 0) 8 (lt8 _) (by decide) h3)
  refine h.go0 (n := 1) c hp w140 hpc 0 [] [] [(0, 488, 512)] (hr0 h) ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · refine at385 hp c D hi (key hf rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)) ?_
      ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc
    rw [show reg st1.data .rbx = reg st.data .rbx from hf.hm.regs .rbx _ rfl]
    exact ne64 (not_true hf.hc.1)
  · refine at147 hp c D hi (P := 1#64) (C := 0#64) (key hf rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) ?_ ((hf.hm.regs .r13 _ rfl).trans h13) (hf.hm.regs .r12 _ rfl) hf.pc
    rw [show reg st1.data .rbx = reg st.data .rbx from hf.hm.regs .rbx _ rfl,
      show reg st.data .rbx = 0#64 from zero64 (not_false hf.hc.1)]
    decide

/-- No hint. -/
theorem at192 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [] [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 192)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w192 hpc 0 [] [] [(0, 472, 480), (0, 488, 512)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have v1 := hf.fw 488 (.lit 0) 8 (lt8 _) (by decide) (by decide +kernel)
  have v2 := hf.fw 496 (.lit 1) 8 (lt8 _) (by decide) (by decide +kernel)
  have v3 := hf.fw 504 (.lit 0) 8 (lt8 _) (by decide) (by decide +kernel)
  have v4 := hf.fw 472 (.lit 8192) 8 (lt8 _) (by decide) (by decide +kernel)
  exact at200 hp c D hi (P := 1#64) (C := 0#64) (N := 0#64) (M := BitVec.ofNat 64 8192)
    ((((hf.state 8 rfl rfl).fadd v4).fadd v3).fadd v2 |>.fadd v1) (Nat.le_refl _) (by decide)
    ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc

/-! ## The file's size -/

/-- An error of the C library's is dropped: its drop runs no code. -/
theorem at179 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [] [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 179)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w179 hpc 0 [] [] [] (hr0 h) ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · exact at192 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc
  · exact at192 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc
  · have h1 := PerfCores.boxed hf.hc.2.1 hf.hc.1
    rw [PerfCores.tag_code] at h1
    exact absurd h1 (by decide)

/-- **`fstat64`'s return.** -/
theorem at134 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [] [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 134)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.goS (n := 1) (l := "__errno_location") c hp w134 (by unfold Slot; decide +kernel) rfl hpc 174 [] []
    [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  swap
  · exact at140 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc
  have h1 := hf.state 0 rfl rfl
  refine Eventually.bind (h1.errnoC c D.errno.1 D.errno.2 hf.pc rfl) fun st2 ⟨⟨r1, r2⟩, r3, r4, r5, _, _⟩ ↦ ?_
  have h132 : reg st2.data .r13 = reg m0 .rdi := ((r3 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13
  refine r2.go c hp w174 [] [(osf, 8), (e, 4)] r1 0 [] [] [] (hr0 r2) (fun _ h ↦ nomatch h) .nil (fun r hr ↦ ?_)
    ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) ⟨r4.trans (BitVec.add_zero _).symm, trivial⟩ trivial
    ⟨fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨c.osf_rd r2.body.kept, fun _ h ↦ nomatch h⟩
    · exact ⟨r2.errno_rd c r5, fun _ h ↦ nomatch h⟩
  · have h3 := hf3.state 8 rfl rfl
    refine h3.go c hp w472 [(osf, 8)] [] hf3.pc 0 [] [] [(2, 0, 8)] (hr0 h3) (fun x hx ↦ ?_)
      (List.pairwise_singleton _ _) (fun _ h ↦ nomatch h) ⟨rfl, trivial⟩ (fun _ h ↦ nomatch h) trivial trivial
      ⟨fun st4 hf4 ↦ ?_, trivial⟩
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨c.osf_rd h3.body.kept, fun _ h ↦ .inl (osf_wr h)⟩
    exact at179 hp c D hi (hf4.state 8 rfl rfl) (((hf4.hm.regs .r13 _ rfl).trans (hf3.hm.regs .r13 _ rfl)).trans h132)
      hf4.pc
  · exact at179 hp c D hi (hf3.state 8 rfl rfl) ((hf3.hm.regs .r13 _ rfl).trans h132) hf3.pc

/-- **`fstat64`**, in a buffer of zeros. -/
theorem at123 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [] [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 123)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.goS (n := 1) (l := "fstat64") c hp w123 (by unfold Slot; decide +kernel) rfl hpc 134 [] [] [(0, 0, 152)]
    (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.fstat.2
  have h1 := hf.state 0 rfl rfl
  have hsi : reg st1.data .rsi = fr 560 m0 + BitVec.ofNat 64 8 :=
    (hf.hm.regs .rsi _ rfl).trans (eval_ptr (sz := 568) rfl 8)
  obtain ⟨ho, -⟩ := h1.fOut c hS (o := 8) (n := 144) (by decide) (by decide) (by decide)
  refine Eventually.bind (Spec.apply (D.fstat.1 σ) hf.pc.1 ⟨(h1.call0 c hS).1, by rw [hsi]; exact ho.1.1,
    by rw [hsi]; exact ho.1.2⟩) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  rw [hsi] at g3
  obtain ⟨σ', ef⟩ := g3.toEff
  exact at134 hp c D hi (h1.call c hS ef g2 (L' := []) (.refl _) [(8, 144)] [] (fun q hq ↦
    .inl ⟨_, List.mem_singleton_self _, hq⟩) [] [] rfl rfl rfl (fun _ h ↦ h) fun _ h ↦ h)
    (((ef.post.1.1 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13) (g1.trans hf.pc.2)

/-- **The file is open**: `try_statx`. -/
theorem at97 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] ex [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 97)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w97 hpc 104 [] [] [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.statx.2
  have h1 := hf.state 0 rfl rfl
  have hdi : reg st1.data .rdi = fr 560 m0 + BitVec.ofNat 64 8 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 8)
  have hdx : reg st1.data .rdx = (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.126").toBitVec :=
    hf.hm.regs .rdx _ rfl
  have hr : ((Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.126").toBitVec, 1) ∈ topoImageReads :=
    topoReads_lab (l := ".Lanon.d74135bdccc798679365a46b1d65ca28.126") (n := 1) (by decide +kernel)
  obtain ⟨ho, -⟩ := h1.fOut c hS (o := 8) (n := 176) (by decide) (by decide) (by decide)
  have a8 : fr 560 m0 + BitVec.ofNat 64 8 + 8#64 = fr 560 m0 + BitVec.ofNat 64 16 := addr_add _ 8 8
  refine Eventually.bind (stop_apply (D.statx.1 σ) hf.pc.1 ⟨h1.ioOk c hS (L' := []) (.refl _), by rw [hdi]; exact ho,
    0, by rw [hdx]; exact h1.imgC c hS hr, ?_⟩) fun st2 h2 ↦ ?_
  · rw [hdx]
    exact (c.img_get h1.body hr (i := 0) (show 0 < 1 by decide)).trans (c.keys.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (".Lanon.d74135bdccc798679365a46b1d65ca28.126", [0]) (by decide +kernel) 0 (by decide))
  rcases h2 with ⟨h2, h3, σ', ef, hres⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hdi] at ef hres
  rw [a8] at hres
  have h4 := h1.call c hS ef h3 (L' := []) (.refl _) [(8, 176)] [] (fun q hq ↦ hq.elim
    (fun hq ↦ .inl ⟨_, List.mem_singleton_self _, hq⟩) fun hq ↦ .inr (.inr hq)) [] [] rfl rfl rfl (fun _ h ↦ h)
      fun _ h ↦ h
  have h132 : reg st2.data .r13 = reg m0 .rdi := ((ef.post.1.1 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13
  refine h4.go0 (n := 1) c hp w104 (h2.trans hf.pc.2) 0 [] [] [(0, 484, 488)] (hr0 h4) ⟨fun st3 hf3 ↦ ?_,
    fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, fun st3 hf3 ↦ ?_, trivial⟩
  · exact at123 hp c D hi (hf3.state 8 rfl rfl) ((hf3.hm.regs .r13 _ rfl).trans h132) hf3.pc
  · exact at140 hp c D hi (hf3.state 8 rfl rfl) ((hf3.hm.regs .r13 _ rfl).trans h132) hf3.pc
  · exact at192 hp c D hi (hf3.state 8 rfl rfl) ((hf3.hm.regs .r13 _ rfl).trans h132) hf3.pc
  · exact at192 hp c D hi (hf3.state 8 rfl rfl) ((hf3.hm.regs .r13 _ rfl).trans h132) hf3.pc
  · -- The error is no boxed one.
    have hx := PerfCores.boxed hf3.hc.2.1 hf3.hc.1
    have hn2 := not_false hf3.hc.2.2.1
    have hne := of_decide_eq_false (eq64.symm.trans hf3.hc.2.2.2.1)
    have h2' : CmpOp.apply .eq .W32 ((Sym.load 0 8 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st2.data
        (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 2) = true := hn2
    rcases hres with w1 | w1 | ⟨-, v, hv, w2⟩
    · rw [load_fr w1] at hne
      exact absurd rfl hne
    · rw [load_fr w1] at h2'
      exact absurd h2' (by decide)
    · rw [load_fr w2, ofNat_self] at hx
      exact absurd hx hv

/-! ## The open -/

/-- **It is not open**: the error is the result. -/
theorem at118 {v : BitVec 64} (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [(496, v)] [] st.data) (hv : IoErrOk v)
    (h13 : reg st.data .r13 = reg m0 .rdi) (hpc : st.pc = Host.addrOf (k + 118)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w118 hpc 0 [] [] [(1, 0, 16)] (hr1 h h13) ⟨fun st1 hf ↦ ?_, trivial⟩
  have v1 := hf.gw 0 0 (.lit 18446744073709551615) (by decide : 0 < 1) (by decide) (by decide +kernel)
  have v2 := hf.gw 0 8 (.load 0 496 8) (by decide : 0 < 1) (by decide) (by decide +kernel)
  rw [h.fl (o := 496) (x := v) (List.mem_singleton_self _)] at v2
  exact at449 hp c (((hf.state 8 rfl rfl).gadd (by decide : 0 < 1) (by decide) v2).gadd (by decide : 0 < 1)
    (by decide) v1) (.inl ⟨rfl, v, hv, rfl⟩) hf.pc

/-- A path with a zero byte: a constant error. -/
theorem at112 (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] ex [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpc : st.pc = Host.addrOf (k + 112)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w112 hpc 0 [] [] [(0, 488, 504)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have v1 := hf.fw 496 (.label ".Lanon.d74135bdccc798679365a46b1d65ca28.74") 8 (lt8 _) (by decide) (by decide +kernel)
  refine at118 hp c ((hf.state 8 rfl rfl).fadd v1) ?_ ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc
  unfold IoErrOk
  rw [show ((Sym.label ".Lanon.d74135bdccc798679365a46b1d65ca28.74").eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data
      (Host.addrOf (k + 0)).toBitVec)) = (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.74").toBitVec from rfl,
    c.keys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ".Lanon.d74135bdccc798679365a46b1d65ca28.74" (by decide +kernel)]
  decide

/-- **The open call's result**, at either call's return. -/
theorem opened (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] [] [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hr : FileRes st.data.dmem (fr 560 m0 + BitVec.ofNat 64 488))
    (hpc : st.pc = Host.addrOf (k + 95) ∨ st.pc = Host.addrOf (k + 463)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  rcases hr with hr | ⟨-, v, hv, hr⟩
  · have no : ∀ {b : Bool}, (SBool.cmp .eq .W32 (.load 0 488 4) (.lit 1)).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data (Host.addrOf (k + 0)).toBitVec) = b → b = false := fun {b} hb ↦ by
      rw [← hb]
      show CmpOp.apply .eq .W32 ((Sym.load 0 488 4).eval _) (BitVec.ofNat 64 1) = false
      rw [load_fr hr]
      decide
    rcases hpc with hpc | hpc
    · exact h.go0 (n := 1) c hp w95 hpc 0 [] [] [] (hr0 h) ⟨fun st1 hf ↦ (nomatch no hf.hc.1),
        fun st1 hf ↦ at97 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc, trivial⟩
    · exact h.go0 (n := 1) c hp w463 hpc 0 [] [] [] (hr0 h) ⟨fun st1 hf ↦ (nomatch no hf.hc.1),
        fun st1 hf ↦ at97 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc, trivial⟩
  · rw [show fr 560 m0 + BitVec.ofNat 64 488 + 8#64 = fr 560 m0 + BitVec.ofNat 64 496 from addr_add _ 488 8] at hr
    have h' := h.fadd hr
    rcases hpc with hpc | hpc
    · exact h'.go0 (n := 1) c hp w95 hpc 0 [(496, v)] [] [] (hr0 h) ⟨fun st1 hf ↦ at118 hp c (hf.state 8 rfl rfl) hv
        ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc, fun st1 hf ↦ at97 hp c D hi (hf.state 8 rfl rfl)
          ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc, trivial⟩
    · exact h'.go0 (n := 1) c hp w463 hpc 0 [(496, v)] [] [] (hr0 h) ⟨fun st1 hf ↦ at118 hp c (hf.state 8 rfl rfl) hv
        ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc, fun st1 hf ↦ at97 hp c D hi (hf.state 8 rfl rfl)
          ((hf.hm.regs .r13 _ rfl).trans h13) hf.pc, trivial⟩

omit hp c in
/-- What the open calls write. -/
theorem open_wr {q : BitVec 64} (h : InRange (fr 560 m0 + BitVec.ofNat 64 488) 16 q ∨ OsfG q) :
    CallG 560 (hd m0) m0 [(488, 16)] [] q :=
  h.elim (fun h ↦ .inl ⟨_, List.mem_singleton_self _, h⟩) fun h ↦ .inr (.inr (.inl h))

/-- **`open_c`** of the path in the frame. -/
theorem at91 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] (exO m0) [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hn : n ≤ 383) (hz : st.data.dmem.get? (fr 560 m0 + BitVec.ofNat 64 (8 + n)) = some 0)
    (hpc : st.pc = Host.addrOf (k + 91)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w91 hpc 95 (exO m0) [] [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.opn.2
  have h1 := hf.state 0 rfl rfl
  have hdi : reg st1.data .rdi = fr 560 m0 + BitVec.ofNat 64 488 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 488)
  have hsi : reg st1.data .rsi = fr 560 m0 + BitVec.ofNat 64 8 :=
    (hf.hm.regs .rsi _ rfl).trans (eval_ptr (sz := 568) rfl 8)
  have hdx : reg st1.data .rdx = fr 560 m0 + BitVec.ofNat 64 408 :=
    (hf.hm.regs .rdx _ rfl).trans (eval_ptr (sz := 568) rfl 408)
  obtain ⟨hp1, -⟩ := h1.fOut c hS (o := 8) (n := n + 1) (by decide) (by omega) (by omega)
  have hsame : st1.data.dmem.get? (fr 560 m0 + BitVec.ofNat 64 (8 + n)) =
      st.data.dmem.get? (fr 560 m0 + BitVec.ofNat 64 (8 + n)) := hf.same _ fun h' ↦ by
    rcases inLim (b := 8) rfl h' with h' | ⟨w, hw, h'⟩
    · rw [fr_off c.stk c.hF (by omega), fr_toNat c.stk c.hF] at h'
      omega
    · rw [List.append_nil] at hw
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
      exact win_off (c.hdr_win h.body.kept hg) (frame_scr c.stk c.hF (by omega)) h'
  refine Eventually.bind (stop_apply (D.opn.1 σ) hf.pc.1 ⟨h1.ioOk c hS (L' := []) (.refl _), ?_, ?_, n, ?_, ?_, ?_⟩)
    fun st2 h2 ↦ ?_
  · rw [hdi]; exact (h1.fOut c hS (o := 488) (n := 16) (by decide) (by decide) (by decide)).1
  · rw [hdi, hdx]; exact h1.opts c hS (by decide) (by decide) (by simp) (by simp)
  · rw [hsi]; exact hp1.1.1
  · rw [hsi]; exact hp1.2
  · rw [hsi, addr_add]
    exact hsame.trans hz
  rcases h2 with ⟨h2, h3, σ', ef, hr⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hdi] at ef hr
  exact opened hp c D hi (h1.call c hS ef h3 (L' := []) (.refl _) [(488, 16)] [] (fun q hq ↦ open_wr hq) [] [] rfl rfl
    rfl (by simp) fun _ h ↦ h) (((ef.post.1.1 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13) hr
    (.inl (h2.trans hf.pc.2))

/-- **A long path.** -/
theorem at458 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] (exO m0) [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpa : CallerBytes σ0 S m0 (reg m0 .rsi) (reg m0 .rdx).toNat) (hn : 384 ≤ (reg m0 .rdx).toNat)
    (hsi : reg st.data .rsi = reg m0 .rsi) (h14 : reg st.data .r14 = reg m0 .rdx)
    (hpc : st.pc = Host.addrOf (k + 458)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w458 hpc 463 (exO m0) [] [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.cstr.2
  have h1 := hf.state 0 rfl rfl
  have hdi : reg st1.data .rdi = fr 560 m0 + BitVec.ofNat 64 488 :=
    (hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 488)
  have hsi1 : reg st1.data .rsi = reg m0 .rsi := (hf.hm.regs .rsi _ rfl).trans hsi
  have hdx : reg st1.data .rdx = reg m0 .rdx := (hf.hm.regs .rdx _ rfl).trans h14
  have hcx : reg st1.data .rcx = fr 560 m0 + BitVec.ofNat 64 400 :=
    (hf.hm.regs .rcx _ rfl).trans (eval_ptr (sz := 568) rfl 400)
  obtain ⟨hp1, -⟩ := h1.fOut c hS (o := 400) (n := 8) (by decide) (by decide) (by decide)
  refine Eventually.bind (stop_apply (D.cstr.1 σ (fr 560 m0 + BitVec.ofNat 64 408)) hf.pc.1
    ⟨h1.ioOk c hS (L' := []) (.refl _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) fun st2 h2 ↦ ?_
  · rw [hdi]; exact (h1.fOut c hS (o := 488) (n := 16) (by decide) (by decide) (by decide)).1
  · rw [hdx]; exact hn
  · rw [hsi1, hdx]; exact St.pathC h1 c hS hpa
  · rw [hcx]; exact hp1.1.1
  · rw [hdi, hcx]
    unfold Apart
    rw [fr_off c.stk c.hF (by decide), fr_off c.stk c.hF (by decide)]
    omega
  · rw [hcx]; exact hp1.2
  · rw [hcx]; exact h1.frm.saved (400, _) (List.mem_append_left _ (by simp))
  · rw [hdi]; exact h1.opts c hS (by decide) (by decide) (by simp) (by simp)
  rcases h2 with ⟨h2, h3, σ', ef, hr⟩ | h2
  swap
  · exact .done _ (.inr h2)
  rw [hdi] at ef hr
  exact opened hp c D hi (h1.call c hS ef h3 (L' := []) (.refl _) [(488, 16)] [] (fun q hq ↦ open_wr hq) [] [] rfl rfl
    rfl (by simp) fun _ h ↦ h) (((ef.post.1.1 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13) hr
    (.inr (h2.trans hf.pc.2))

/-- **The zero byte and the search for another.** -/
theorem at22 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] (exO m0) [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hn : n ≤ 383) (h14 : (reg st.data .r14).toNat = n) (hbx : reg st.data .rbx = fr 560 m0 + BitVec.ofNat 64 8)
    (hpc : st.pc = Host.addrOf (k + 22)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hA : ∀ {m : MachineData} {d : Nat}, St rt S 560 σ0 [] R (hd m0) m0 d σ [] (exO m0) [] m →
      reg m .rbp = fr 560 m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 544 := fun h ↦ by
    rw [h.rbp, addr_add]
  have hrd : ∀ {m : MachineData} {d : Nat}, St rt S 560 σ0 [] R (hd m0) m0 d σ [] (exO m0) [] m →
      PerfCores.Rd m.dmem (fr 560 m0 + BitVec.ofNat 64 8) (n + 1) := fun h ↦ by
    have h1 := c.stk.1
    have h2 := c.stk.2.1
    have h3 := c.hF
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [addr_add]
      exact h.body.stack c.pre c.ok.2.2 _ (frame_scr c.stk c.hF (by omega))
    · unfold NoWrap
      rw [fr_off c.stk c.hF (by decide)]
      omega
  refine Eventually.bind (ReadScan.store_run hp (hrd h) hn (hA h) h14 hpc) fun st1 ⟨h1, h2, h3⟩ ↦ ?_
  obtain ⟨h4, -⟩ := h.wrF c h2 rfl (o := 8) (len := 384) (fun q hq ↦ PerfCores.inRange_piece (by omega) hq) (by decide)
  have hr : ((Kraken.label! ".LCPI1125_0").toBitVec, 16) ∈ topoImageReads :=
    topoReads_lab (l := ".LCPI1125_0") (n := 16) (by decide +kernel)
  obtain ⟨h7, h8⟩ := c.img_named (.inl hr)
  refine Eventually.bind (ReadScan.scan_run hp hn (hrd h4) ⟨fun i hi ↦ h4.body.kept _ (c.named_zone (h8 i hi)) (c.keys.named (h8 i hi)).1, h7⟩
    (c.keys.2.2.2.2.2.2.2.2.2.2.2.1 ".LCPI1125_0" (by decide +kernel)) (hA h4) ((h2.regs .rbx rfl).trans hbx)
    (by rw [h2.regs .r14 rfl]; exact h14) h1) fun st2 ⟨h9, h10⟩ ↦ ?_
  have h11 := h4.same h9 rfl
  have h132 : reg st2.data .r13 = reg m0 .rdi := ((h9.regs .r13 rfl).trans (h2.regs .r13 rfl)).trans h13
  rcases h10 with h10 | h10
  · refine at91 hp c D hi h11 h132 hn ?_ h10
    rw [h9.mem, ← addr_add]
    exact h3
  · exact at112 hp c h11 h132 h10

/-- **A short path** is copied to the frame. -/
theorem at18 (D : Deps Rt S tb e s) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ [] (exO m0) [] st.data) (h13 : reg st.data .r13 = reg m0 .rdi)
    (hpa : CallerBytes σ0 S m0 (reg m0 .rsi) (reg m0 .rdx).toNat) (hn : (reg m0 .rdx).toNat ≤ 383)
    (hsi : reg st.data .rsi = reg m0 .rsi) (h14 : reg st.data .r14 = reg m0 .rdx)
    (hpc : st.pc = Host.addrOf (k + 18)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.goS (n := 1) (l := "memcpy") c hp w18 (by unfold Slot; decide +kernel) rfl hpc 22 (exO m0) [] [(0, 0, 8)]
    (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have h1 := hf.state 0 rfl rfl
  refine Eventually.bind (h1.cpyF c D.mem.1 D.mem.2 hf.pc (o := 8) (len := 384) (n := (reg m0 .rdx).toNat)
    (s := reg m0 .rsi) (by decide) (by decide) (by decide) (by omega)
    ((hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 8)) ((hf.hm.regs .rsi _ rfl).trans hsi)
    (congrArg BitVec.toNat ((hf.hm.regs .rdx _ rfl).trans h14)) (fun i hi ↦ h1.body.kept _ (not_zone hpa (fun _ _ ↦ not_inBlks_nil) i hi) (hpa.1 i hi)) hpa.2.1
    (fun i hi ↦ (hpa.2.2 i hi).2) (exO m0) (fun _ h ↦ h) rfl) fun st2 ⟨⟨h2, σ', h3⟩, h4, _⟩ ↦ ?_
  exact at22 hp c D hi h3 (((h4 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13) hn
    (congrArg BitVec.toNat (((h4 .r14 rfl).trans (hf.hm.regs .r14 _ rfl)).trans h14))
    ((h4 .rbx rfl).trans ((hf.hm.regs .rbx _ rfl).trans (eval_ptr (sz := 568) rfl 8))) h2

end

/-- **`fs::read_to_string` meets its contract.** The function takes 560 bytes of stack besides its callees'. -/
theorem read_str_spec [Host] {rt : Runtime} {S k ki : Nat} {tb e : BitVec 64} {s : Stk} {Rt : Retries rt}
    (hp : NativeRustcX64.Placed code k) (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (D : Deps Rt S tb e s)
    (hS : 560 ≤ S) : ReadStrSpec rt S tb := by
  rintro σ0 m0 ⟨hio, ho, hpa⟩
  rw [show Kraken.label! readStrLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have c : Ctx rt S 560 σ0 tb [] σ0.live (hd m0) m0 := ⟨hio.1, .refl _, hio.2.1, hio.2.2, fun g hg ↦ by
      rw [hd, List.mem_singleton] at hg
      subst hg
      exact ⟨ho, fun _ _ ↦ not_inBlks_nil⟩, List.pairwise_singleton _ _, hS, by decide, by decide⟩
  refine c.start hp w0 [] [] [(0, 400, 560)] (fun _ h ↦ nomatch h)
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, trivial⟩ (fun _ h ↦ nomatch h) trivial
    ⟨fun st1 hs hm hcs hpc hk ↦ ?_, trivial⟩
  have h1 := hs rfl rfl (by decide +kernel)
  have w : ∀ {o : Nat} (v : Sym), o + 8 ≤ 568 → (∀ i < 8, findWrite 0 (o + i) w0.S0.mem = some (v, i)) →
      WordAt st1.data.dmem (fr 560 m0 + BitVec.ofNat 64 o) 8 (v.eval (wenv 560 m0 (hdr (hd m0) ++ []) [] m0
        (Host.addrOf (k + 0)).toBitVec)).toNat := fun v h2 h3 ↦
    word_written hm (r := 0) (b := fr 560 m0) (sz := 568) rfl h2 h3 (lt8 _)
  have v1 := w (o := 400) (.ptr 0 408) (by decide) (by decide +kernel)
  have v2 := w (o := 408) (.lit 1881195675648) (by decide) (by decide +kernel)
  have v3 := w (o := 416) (.lit 1) (by decide) (by decide +kernel)
  have e1 : (Sym.ptr 0 408).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] m0 (Host.addrOf (k + 0)).toBitVec) =
      fr 560 m0 + BitVec.ofNat 64 408 := eval_ptr (sz := 568) rfl 408
  rw [e1] at v1
  have h2 : St rt S 560 σ0 [] σ0.live (hd m0) m0 8 σ0 [] (exO m0) [] st1.data := ((h1.fadd v3).fadd v2).fadd v1
  have h13 : reg st1.data .r13 = reg m0 .rdi := (hm.regs .r13 _ rfl).trans (BitVec.add_zero _)
  have hl : ∀ {ret : BitVec 64}, ((Sym.lit 383).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st1.data ret)).toNat = 383 :=
    fun {ret} ↦ (congrArg BitVec.toNat (show (Sym.lit 383).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st1.data ret) =
      383#64 from rfl)).trans (by decide)
  have hdx : reg st1.data .rdx = reg m0 .rdx := hm.regs .rdx _ rfl
  refine h2.go0 (n := 1) c hp w16 hpc 0 (exO m0) [] [] (hr0 h2) ⟨fun st2 hf ↦ ?_, fun st2 hf ↦ ?_, trivial⟩
  · have h3 := gt64 hf.hc.1
    rw [hl] at h3
    have h3' : 383 < (reg st1.data .rdx).toNat := h3
    rw [hdx] at h3'
    exact at458 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hpa h3'
      ((hf.hm.regs .rsi _ rfl).trans (hm.regs .rsi _ rfl)) ((hf.hm.regs .r14 _ rfl).trans (hm.regs .r14 _ rfl)) hf.pc
  · have h3 := le_max hf.hc.1
    rw [hl] at h3
    have h3' : (reg st1.data .rdx).toNat ≤ 383 := h3
    rw [hdx] at h3'
    exact at18 hp c D hi (hf.state 8 rfl rfl) ((hf.hm.regs .r13 _ rfl).trans h13) hpa h3'
      ((hf.hm.regs .rsi _ rfl).trans (hm.regs .rsi _ rfl)) ((hf.hm.regs .r14 _ rfl).trans (hm.regs .r14 _ rfl)) hf.pc

#guard_axioms read_str_spec

end

end ProverAsm.Runtime.Topo.Inner.ReadFs
