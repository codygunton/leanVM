module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Inner.Call
public import ProverAsm.Runtime.X64.Topology.Inner.ReadKit
public import ProverAsm.Runtime.X64.Topology.Inner.ReadWalks
public import ProverAsm.Runtime.X64.Topology.PerfCores.IoErr
public import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.Topology.Inner.ReadWalks

/-!
# `fs::read_to_string`, after the reads

At `412` the bytes read are in the `Vec` of the frame, `N` of `C` at `P` (`exW`), R12's low byte says whether R14 is an
error. `from_utf8` checks the bytes; the `Vec` becomes the result, or its block is freed and the result is an error
(`Fn`). Then `close` (`at446`) and the return (`at449`).
-/

namespace ProverAsm.Runtime.Topo.Inner.ReadFs

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Topo.HashSet
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.Runtime.ReadToStringInner (code jumpTargets)

@[expose] public section

/-- The one header: the result. -/
abbrev hd (m0 : MachineData) : List (BitVec 64) := [reg m0 .rdi]

/-- The `Vec` in the frame. -/
abbrev exW (P C N : BitVec 64) : List (Nat × BitVec 64) := [(488, C), (496, P), (504, N)]

/-- The word that marks an error. -/
abbrev neg1 : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- The callees' stacks. -/
structure Stk where
  (mem opn cstr statx fstat errno read grow fing probe utf8 free close : Nat)

/-- **What the proof takes**: its callees' contracts, and that their stacks are within the function's. -/
structure Deps [Host] {rt : Runtime} (Rt : Retries rt) (S : Nat) (tb e : BitVec 64) (s : Stk) : Prop where
  /-- The C library's. -/
  mem : MemcpySpec s.mem ∧ 560 + s.mem ≤ S
  /-- Proof: `Topology/Stat`. -/
  opn : OpenCSpec rt s.opn tb ∧ 560 + s.opn ≤ S
  /-- Proof: `Topology/Stat`. -/
  cstr : CStrOpenSpec rt s.cstr tb ∧ 560 + s.cstr ≤ S
  /-- Proof: `Topology/Stat`. -/
  statx : TryStatxSpec rt s.statx tb ∧ 560 + s.statx ≤ S
  /-- The C library's. -/
  fstat : Fstat64Spec rt s.fstat ∧ 560 + s.fstat ≤ S
  /-- The C library's. -/
  errno : ErrnoLocationSpec rt s.errno e ∧ 560 + s.errno ≤ S
  /-- The C library's. -/
  read : ReadAnySpec Rt s.read e ∧ 560 + s.read ≤ S
  /-- Proof: `grow_alloc_spec` (`GrowAlloc.lean`). -/
  grow : GrowAllocSpec rt s.grow ∧ 560 + s.grow ≤ S
  /-- Proof: `finishGrow_spec` (`Read/FinishGrow.lean`). -/
  fing : FinishGrowStdSpec rt s.fing ∧ 560 + s.fing ≤ S
  /-- Proof: `Topology/Read`. -/
  probe : ProbeFileSpec rt s.probe tb ∧ 560 + s.probe ≤ S
  /-- Proof: `Shim/Start/Callees/FromUtf8`. -/
  utf8 : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec s.utf8 ∧ 24 ≤ s.utf8 ∧ 560 + s.utf8 ≤ S
  /-- The C library's. -/
  free : FreeSpec rt s.free ∧ 560 + s.free ≤ S
  /-- The C library's. -/
  close : CloseSpec rt s.close ∧ 560 + s.close ≤ S

/-- **The result**, by the words `ws` of its header, with the blocks `L` the function gives: an error, or a string. -/
def Fn (d : DataMem) (L : List Blk) (ws : List (Nat × Nat × BitVec 64)) : Prop :=
  (L = [] ∧ ∃ v, IoErrOk v ∧ ws = [(0, 0, neg1), (0, 8, v)]) ∨
    ∃ P C N : BitVec 64, L = bufBlk P C.toNat ∧ ws = vecW 0 P C N ∧ N.toNat ≤ C.toNat ∧ StrAt d P N.toNat

/-- What the function's run reaches: its return, or a stop. -/
def Goal [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    (Eff rt S σ0 σ' (fun q ↦ InRange (reg m0 .rdi) 24 q ∨ IoG q) [] [] m0 st.data ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 (2 ^ 64 - 1) ∧
      ∃ v, IoErrOk v ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 v.toNat) ∨
    ∃ p cap len, Eff rt S σ0 σ' (fun q ↦ InRange (reg m0 .rdi) 24 q ∨ IoG q) [] (bufBlk p cap) m0 st.data ∧
      VecAt st.data.dmem (reg m0 .rdi) p cap len ∧ cap < 2 ^ 64 - 1 ∧ StrAt st.data.dmem p len) ∨ TopoStop st

end

public section

/-- The kind `OutOfMemory`. -/
theorem oom_ok : IoErrOk (BitVec.ofNat 64 163208757251) := by
  unfold IoErrOk
  decide

theorem lt8 (x : BitVec 64) : x.toNat < 256 ^ 8 := Nat.lt_of_lt_of_eq x.isLt (by decide)

section
variable [Host] {rt : Runtime} {S k d : Nat} {s : Stk} {σ0 σ : RtState} {tb e : BitVec 64} {Rt : Retries rt}
  {R L : List Blk} {m0 m : MachineData} {P C N : BitVec 64} {ex : List (Nat × BitVec 64)}
  {ws : List (Nat × Nat × BitVec 64)} {st : MachineState}

/-- The body's registers, for a walk. -/
theorem hr0 (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ L ex ws m) {Xs Rs : List Blk} {ret : BitVec 64} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (wenv 560 m0 (hdr (hd m0) ++ Xs) Rs m ret)) B0 :=
  ⟨h.frm.rsp, h.rbp, trivial⟩

theorem hr1 (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ L ex ws m) (h13 : reg m .r13 = reg m0 .rdi) {Xs Rs : List Blk}
    {ret : BitVec 64} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (wenv 560 m0 (hdr (hd m0) ++ Xs) Rs m ret)) B1 :=
  ⟨h.frm.rsp, h.rbp, h13.trans (BitVec.add_zero _).symm, trivial⟩

theorem Fn.keep (h : St rt S 560 σ0 [] R (hd m0) m0 d σ L ex ws m) (hF : Fn m.dmem L ws) {d' : DataMem}
    (hk : ∀ q, InBlks L q → d'.get? q = m.dmem.get? q) : Fn d' L ws := by
  rcases hF with hF | ⟨P, C, N, rfl, rfl, hle, hs⟩
  · exact .inl hF
  · exact .inr ⟨P, C, N, rfl, rfl, hle, hs.of_agree fun i hi ↦
      hk _ (h.buf_in (fun _ h ↦ h) (Nat.lt_of_lt_of_le hi hle))⟩

/-- What the contract names. -/
theorem gs_out {q : BitVec 64} (h : Gs (hd m0) q) : InRange (reg m0 .rdi) 24 q ∨ IoG q := by
  rcases h with ⟨g, hg, h⟩ | h
  · rw [hd, List.mem_singleton] at hg
    subst hg
    exact .inl h
  · exact .inr h

variable (hp : NativeRustcX64.Placed code k) (c : Ctx rt S 560 σ0 tb [] R (hd m0) m0)
include hp c

/-- **The epilogue.** -/
theorem at449 (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ L ex ws st.data) (hF : Fn st.data.dmem L ws)
    (hpc : st.pc = Host.addrOf (k + 449)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w449 hpc 0 [] ws [] (hr0 h) (hmg := missG_fr rfl) ⟨fun st1 hf ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.ret c hf rfl (by decide +kernel) rfl (.refl _)
  have h5 := h3.mono fun _ h ↦ gs_out h
  rcases hF with ⟨rfl, v, hv, rfl⟩ | ⟨P, C, N, rfl, rfl, hle, hs⟩
  · have w1 := (h.wds (0, 0, neg1) (by simp)).2.2
    have w2 := (h.wds (0, 8, v) (by simp)).2.2
    rw [show (hd m0).getD (0, 0, neg1).1 0 + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _] at w1
    exact .inl ⟨h1, h2, σ, .inl ⟨h5, w1.of_agree fun _ _ ↦ h4 _, v, hv, w2.of_agree fun _ _ ↦ h4 _⟩⟩
  · have h6 := h.buf_lt (p := P) (cap := C.toNat) fun _ h ↦ h
    exact .inl ⟨h1, h2, σ, .inr ⟨P, C.toNat, N.toNat, h5, (vecW_at (i := 0) h (fun _ h ↦ h) rfl hle).of_eq h4,
      by omega, hs.of_agree fun _ _ ↦ h4 _⟩⟩

/-- **The file closed.** -/
theorem at446 (D : Deps Rt S tb e s) (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ L ex ws st.data)
    (hF : Fn st.data.dmem L ws) (hpc : st.pc = Host.addrOf (k + 446)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.goS (n := 1) (l := "close") c hp w446 (by unfold Slot; decide +kernel) rfl hpc 449 [] ws [(0, 0, 8)] (hr0 h)
    (hmg := missG_fr rfl) ⟨fun st1 hf ↦ ?_, trivial⟩
  have hS := D.close.2
  have h1 := hf.state 0 rfl rfl
  have hF1 := hF.keep h fun q hq ↦ hf.blk c h.body rfl (h.body.zone q hq)
  refine Eventually.bind (Spec.apply (D.close.1 σ) hf.pc.1 (h1.call0 c hS).1) fun st2 ⟨g1, g2, g3⟩ ↦ ?_
  obtain ⟨σ', ef⟩ := g3.toEff
  have hG : ∀ p, (fun _ ↦ False) p → CallG 560 (hd m0) m0 [] [] p := fun _ h ↦ h.elim
  exact at449 hp c (h1.call c hS ef g2 (L' := L) (.refl _) [] [] hG [] ws rfl rfl
    (List.all_eq_true.mpr fun _ _ ↦ rfl) (fun _ h ↦ h) fun _ h ↦ h)
    (hF1.keep h1 fun q hq ↦ h1.call_blk c hS ef hG (ks := kept 560 []) rfl rfl hq not_inBlks_nil) (g1.trans hf.pc.2)

/-- **An error written**, and the bytes' block freed. -/
theorem free_err (D : Deps Rt S tb e s) {v : BitVec 64} (hv : IoErrOk v) (hC : C.toNat ≠ 0)
    (h : St rt S 560 σ0 [] R (hd m0) m0 0 σ (bufBlk P C.toNat) [] [(0, 0, neg1), (0, 8, v)] st.data)
    (hdi : reg st.data .rdi = P) (hpc : st.pc = Kraken.label! "free" ∧ retOf st.data = Host.addrOf (k + 440)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hL : (bufBlk P C.toNat).Perm ([(P, C.toNat)] ++ []) := by
    rw [bufBlk, ite_eq_right hC, List.append_nil]
  refine Eventually.bind (h.free c D.free.1 D.free.2 hpc hdi hL rfl) fun st1 ⟨⟨h1, σ', h2⟩, _⟩ ↦ ?_
  have hF : ∀ {d}, Fn d [] [(0, 0, neg1), (0, 8, v)] := .inl ⟨rfl, v, hv, rfl⟩
  exact h2.go0 (n := 1) c hp w440 h1 0 [] [(0, 0, neg1), (0, 8, v)] [] (hr0 h2)
    ⟨fun st2 hf ↦ at446 hp c D (hf.state 8 rfl rfl) hF hf.pc, trivial⟩

/-- **After the check for UTF-8.** -/
theorem at418 (D : Deps Rt S tb e s) (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exW P C N) [] st.data)
    (hle : N.toNat ≤ C.toNat) (h13 : reg st.data .r13 = reg m0 .rdi) (hbx : reg st.data .rbx = N)
    (herr : (reg st.data .r12).setWidth 8 ≠ 0#8 → IoErrOk (reg st.data .r14)) {w : Nat}
    (hw : WordAt st.data.dmem (fr 560 m0 + BitVec.ofNat 64 8) 8 w) (hs : w = 0 → StrAt st.data.dmem P N.toNat)
    (hpc : st.pc = Host.addrOf (k + 418)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hP : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.load 0 496 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data
      ret) = P := h.fl (o := 496) (by simp)
  have hCv : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.load 0 488 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data
      ret) = C := h.fl (o := 488) (by simp)
  have hW : ∀ {Rs : List Blk} {ret : BitVec 64}, (Sym.load 0 8 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data
      ret) = BitVec.ofNat 64 w := load_fr hw
  have hw64 : w < 2 ^ 64 := by
    have := wordOf_lt_pow st.data.dmem (fr 560 m0 + BitVec.ofNat 64 8) 8
    rw [hw.2] at this
    exact Nat.lt_of_lt_of_eq this (by decide)
  have hmsg : IoErrOk (Kraken.label! ".Lanon.d74135bdccc798679365a46b1d65ca28.54").toBitVec := by
    unfold IoErrOk
    rw [c.keys.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ".Lanon.d74135bdccc798679365a46b1d65ca28.54" (by decide +kernel)]
    decide
  -- An error's value.
  have hval : ∀ {Rs : List Blk} {ret : BitVec 64}, IoErrOk ((Sym.ite (.cmp .eq .W8 (.bin .and .W8 (.reg .r12)
      (.reg .r12)) (.lit 0)) (.label ".Lanon.d74135bdccc798679365a46b1d65ca28.54") (.reg .r14)).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data ret)) := fun {Rs ret} ↦ by
    cases hz : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r12) (.reg .r12)) (.lit 0)).eval
        (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data ret)
    · rw [HashSet.ite_false hz]
      exact herr (of_decide_eq_false (Read.zero8.symm.trans hz))
    · rw [HashSet.ite_true hz]
      exact hmsg
  have bad : ∀ {Rs : List Blk} {ret : BitVec 64} {lf : Leaf} {st1 : MachineState} {d : Nat} (x : Sym),
      Lf rt S 560 σ0 [] R (hd m0) m0 σ (bufBlk P C.toNat) [] [] (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data ret) k
        [(0, 0, 8), (0, 504, 512), (1, 0, 24)] st.data lf st1 → lf.S.reg .rsp = some (.ptr 0 (d : Int)) →
      lf.S.reg .rbp = some (.ptr 0 ((560 - 8 : Nat) : Int)) →
      ((List.range 8).all fun i ↦ decide (findWrite 1 (0 + i) lf.S.mem = some (.lit 18446744073709551615, i))) = true →
      ((List.range 8).all fun i ↦ decide (findWrite 1 (8 + i) lf.S.mem = some (x, i))) = true →
      St rt S 560 σ0 [] R (hd m0) m0 d σ (bufBlk P C.toNat) []
        [(0, 0, neg1), (0, 8, x.eval (wenv 560 m0 (hdr (hd m0) ++ []) Rs st.data ret))] st1.data :=
    fun {Rs ret lf st1 d} x hf h1 h2 h3 h4 ↦
      ((hf.state d h1 h2).gadd (by decide : 0 < 1) (by decide) (hf.gw 0 8 x (by decide : 0 < 1) (by decide) h4)).gadd
        (by decide : 0 < 1) (by decide) (hf.gw 0 0 (.lit 18446744073709551615) (by decide : 0 < 1) (by decide) h3)
  refine h.goS (n := 1) (l := "free") c hp w418 (by unfold Slot; decide +kernel) rfl hpc 440 [] []
    [(0, 0, 8), (0, 504, 512), (1, 0, 24)] (hr1 h h13) ⟨fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, fun st1 hf ↦ ?_,
      fun st1 hf ↦ ?_, fun st1 hf ↦ ?_, trivial⟩
  · -- A string.
    have h0 : w = 0 := by
      have := of_decide_eq_true (eq64.symm.trans hf.hc.2.1)
      rw [hW] at this
      have := congrArg BitVec.toNat this
      rwa [PerfCores.nlit hw64] at this
    have w1 := hf.gw 0 0 (.load 0 488 8) (by decide : 0 < 1) (by decide) (by decide +kernel)
    have w2 := hf.gw 0 8 (.load 0 496 8) (by decide : 0 < 1) (by decide) (by decide +kernel)
    have w3 := hf.gw 0 16 (.reg .rbx) (by decide : 0 < 1) (by decide) (by decide +kernel)
    rw [hCv] at w1
    rw [hP] at w2
    rw [show (Sym.reg .rbx).eval (wenv 560 m0 (hdr (hd m0) ++ []) [(gotAddr "free", 8)] st.data
      (Host.addrOf (k + 440)).toBitVec) = N from hbx] at w3
    exact at446 hp c D ((((hf.state 8 rfl rfl).gadd (by decide : 0 < 1) (by decide) w3).gadd (by decide : 0 < 1)
      (by decide) w2).gadd (by decide : 0 < 1) (by decide) w1) (.inr ⟨P, C, N, rfl, rfl, hle,
        (hs h0).of_agree fun i hi ↦ hf.blk c h.body rfl
          (h.body.zone _ (h.buf_in (fun _ h ↦ h) (Nat.lt_of_lt_of_le hi hle)))⟩) hf.pc
  · -- An error, and no block.
    have hC : C = 0#64 := hCv.symm.trans (of_decide_eq_true (eq64.symm.trans hf.hc.1))
    have h1 := bad (d := 8) (.reg .r14) hf rfl rfl (by decide +kernel) (by decide +kernel)
    refine at446 hp c D h1 (.inl ⟨by rw [hC]; rfl, _, ?_, rfl⟩) hf.pc
    exact herr (of_decide_eq_false (Read.zero8.symm.trans hf.hc.2.1))
  · have hC : C.toNat ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans hf.hc.1)
      (hCv.trans (BitVec.eq_of_toNat_eq h0))
    exact free_err hp c D (herr (of_decide_eq_false (Read.zero8.symm.trans hf.hc.2.1))) hC
      (bad (d := 0) (.reg .r14) hf rfl rfl (by decide +kernel) (by decide +kernel))
      ((hf.hm.regs .rdi _ rfl).trans hP) hf.pc
  · have hC : C.toNat ≠ 0 := fun h0 ↦ of_decide_eq_false (eq64.symm.trans (not_true hf.hc.1))
      (hCv.trans (BitVec.eq_of_toNat_eq h0))
    exact free_err hp c D hval hC (bad (d := 0) _ hf rfl rfl (by decide +kernel) (by decide +kernel))
      ((hf.hm.regs .rdi _ rfl).trans hP) hf.pc
  · have hC : C = 0#64 := hCv.symm.trans (of_decide_eq_true (eq64.symm.trans (not_false hf.hc.1)))
    exact at446 hp c D (bad (d := 8) _ hf rfl rfl (by decide +kernel) (by decide +kernel))
      (.inl ⟨by rw [hC]; rfl, _, hval, rfl⟩) hf.pc

/-- **The bytes are read**, or the reads failed. -/
theorem at412 (D : Deps Rt S tb e s) (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exW P C N) [] st.data)
    (hle : N.toNat ≤ C.toNat) (h13 : reg st.data .r13 = reg m0 .rdi)
    (herr : (reg st.data .r12).setWidth 8 ≠ 0#8 → IoErrOk (reg st.data .r14))
    (hpc : st.pc = Host.addrOf (k + 412)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  refine h.go0 (n := 1) c hp w412 hpc 418 (exW P C N) [] [(0, 0, 8)] (hr0 h) ⟨fun st1 hf ↦ ?_, trivial⟩
  have h1 := hf.state 0 rfl rfl
  have hN : ∀ {ret : BitVec 64}, (Sym.load 0 504 8).eval (wenv 560 m0 (hdr (hd m0) ++ []) [] st.data ret) = N :=
    h.fl (o := 504) (by simp)
  refine Eventually.bind (h1.utf8 c D.utf8.1 D.utf8.2.1 D.utf8.2.2 hf.pc (p := P) (cap := C.toNat) (n := N.toNat)
    (fun h0 ↦ mem_buf (Nat.pos_of_ne_zero h0)) hle (o := 8) (by decide) (by decide)
    ((hf.hm.regs .rdi _ rfl).trans (eval_ptr (sz := 568) rfl 8))
    ((hf.hm.regs .rsi _ rfl).trans (h.fl (o := 496) (by simp)))
    (congrArg BitVec.toNat ((hf.hm.regs .rdx _ rfl).trans hN)) (exW P C N) (fun _ h ↦ h) rfl)
    fun st2 ⟨⟨h2, σ', h3⟩, h4, _, w, h5, h6⟩ ↦ ?_
  refine at418 hp c D h3 hle (((h4 .r13 rfl).trans (hf.hm.regs .r13 _ rfl)).trans h13)
    (((h4 .rbx rfl).trans (hf.hm.regs .rbx _ rfl)).trans hN) ?_ h5 h6 h2
  rw [h4 .r12 rfl, h4 .r14 rfl, show reg st1.data .r12 = reg st.data .r12 from hf.hm.regs .r12 _ rfl,
    show reg st1.data .r14 = reg st.data .r14 from hf.hm.regs .r14 _ rfl]
  exact herr

/-- **No memory for more bytes.** -/
theorem at410 (D : Deps Rt S tb e s) (h : St rt S 560 σ0 [] R (hd m0) m0 8 σ (bufBlk P C.toNat) (exW P C N) [] st.data)
    (hle : N.toNat ≤ C.toNat) (h13 : reg st.data .r13 = reg m0 .rdi) (hpc : st.pc = Host.addrOf (k + 410)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st :=
  h.go0 (n := 1) c hp w410 hpc 0 (exW P C N) [] [] (hr0 h) ⟨fun st1 hf ↦ at412 hp c D (hf.state 8 rfl rfl) hle
    ((hf.hm.regs .r13 _ rfl).trans h13) (fun _ ↦ by
      rw [show reg st1.data .r14 = BitVec.ofNat 64 163208757251 from hf.hm.regs .r14 _ rfl]
      exact oom_ok) hf.pc, trivial⟩

end

end

end ProverAsm.Runtime.Topo.Inner.ReadFs
