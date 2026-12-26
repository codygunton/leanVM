module

public import ProverAsm.Runtime.LibcWitness.Heap
public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.StatusLine

/-!
# `perf_cores`: the end of a line of the process status (x86-64)

Directives `698` to `800`: from a position in the text of `n` bytes at `B`, whose address is also in the frame's slot
`48`, the next newline: `800` with the position after it, or `793` with the text's length.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.StatusNl

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wH := run code jumpTargets [708, 728, 739, 786] 698 (roS [] [] [] [] [])

sym_walk wS := run code jumpTargets [793] 714 (roS [] [] [] [] [])

sym_walk wE := run code jumpTargets [793] 786 (roS [] [] [] [] [])

sym_walk wA := run code jumpTargets [739, 754] 734 (roS [] [] [] [] [])

sym_walk wV := run code jumpTargets [763, 793] 754 (roS [8] [] [] [((.reg .rsp), 0, -48)] [])

sym_walk wT := run code jumpTargets [793] 769 (roS [8] [] [] [((.reg .rsp), 0, -48)] [])

sym_walk wD := run code jumpTargets [774] 770 (roS [8] [] [] [((.reg .rsp), 0, -48)] [])

sym_walk wR := run code jumpTargets [774] 772 (roS [8] [] [] [((.reg .rsp), 0, -48)] [])

sym_walk wF := run code jumpTargets [698, 793, 800] 774
  (roS [1] [] [] [((.bin .add .W64 (.reg .rcx) (.reg .rdi)), 0, 0)] [])

/-- The registers it changes. -/
abbrev cl : List Reg64 := [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r12, .r14, .r15]

/-- The constant of the vector loop. -/
def cst : Label := ".LCPI584_2"

/-- **What the search reads**: the text of `n` bytes at `B`, its length in RBP, the frame's slot and the constant. -/
structure Ctx [Kraken.Labels] (B : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rd : Rd m.dmem B n
  hn : (reg m .rbp).toNat = n
  c2 : Rd m.dmem (Kraken.label! cst).toBitVec 16
  slot : Rd m.dmem (reg m .rsp + BitVec.ofNat 64 48) 8
  word : WordAt m.dmem (reg m .rsp + BitVec.ofNat 64 48) 8 B.toNat

/-- The search's end without a newline. -/
def Fin [Host] (k n : Nat) (B : BitVec 64) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 793) ∧ reg st.data .rsi = B ∧ (reg st.data .r15).toNat = n

/-- One search: a byte found `i` after the position `p`, or the end. -/
def Hit [Host] (k n p : Nat) (B : BitVec 64) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 774) ∧ reg st.data .rsi = B ∧ (reg st.data .rbx).toNat = p ∧
    reg st.data .rcx = B + BitVec.ofNat 64 p ∧ ∃ i, p + i < n ∧ (reg st.data .rdi).toNat = i) ∨ Fin k n B st

/-- The vector path's registers: at `p`, the rest of the text and its length. -/
structure Vec (B : BitVec 64) (n p : Nat) (m : MachineData) : Prop where
  a : reg m .rcx = B + BitVec.ofNat 64 p
  d : (reg m .rdx).toNat = n - p
  p : (reg m .rbx).toNat = p

end

public section

theorem Ctx.kp [Kraken.Labels] {B : BitVec 64} {n : Nat} {m m' : MachineData} (h : Ctx B n m) (hk : Kp cl m m') :
    Ctx B n m' :=
  ⟨by rw [hk.mem]; exact h.rd, by rw [hk.regs .rbp rfl]; exact h.hn, by rw [hk.mem]; exact h.c2,
    by rw [hk.mem, hk.regs .rsp rfl]; exact h.slot, by rw [hk.mem, hk.regs .rsp rfl]; exact h.word⟩

theorem alias48 {x y b : BitVec 64} (h : x = y) (hb : b = y + BitVec.ofNat 64 48) :
    x = b + BitVec.ofInt 64 (-48) := by
  rw [h, hb, BitVec.add_assoc, show BitVec.ofNat 64 48 + BitVec.ofInt 64 (-48) = 0#64 by decide, BitVec.add_zero]

/-- The text's address, as the frame's slot gives it. -/
theorem Ctx.load [Kraken.Labels] {B : BitVec 64} {n : Nat} {m : MachineData} (h : Ctx B n m) :
    (Sym.load 0 0 8).eval (roE m [(reg m .rsp + BitVec.ofNat 64 48, 8)]) = B := by
  have h1 : WordAt m.dmem (reg m .rsp + BitVec.ofNat 64 48 + BitVec.ofNat 64 0) 8 B.toNat := by
    rw [BitVec.add_zero]
    exact h.word
  exact (LibcWitness.load_of_wordAt (env := roE m [(reg m .rsp + BitVec.ofNat 64 48, 8)]) (r := 0) (off := 0) h1).trans
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

section
variable [Host] {k n p : Nat} {B : BitVec 64} {m0 : MachineData} {st : MachineState}

/-- The rest after the vector loop, from directive `754`: `e` bytes are done. -/
theorem tail_run (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (h0 : Kp cl m0 st.data) (hpn : p ≤ n)
    (hv : Vec B n p st.data) {e : Nat} (he : (reg st.data .rsi).toNat = e) (hen : e ≤ n - p)
    (hpc : st.pc = Host.addrOf (k + 754)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl m0 st'.data ∧ Hit k n p B st') st := by
  have hw := h.rd.2
  unfold NoWrap at hw
  have hnl := (reg st.data .rbp).isLt
  have hn := h.hn
  refine ro_walk hp wV (by decide +kernel) cl (by decide +kernel) hpc
    [(reg st.data .rsp + BitVec.ofNat 64 48, 8)] ⟨rfl, trivial⟩ rfl ⟨h.slot, trivial⟩ trivial trivial
    ⟨alias48 rfl rfl, trivial⟩ ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · exact .done _ ⟨h0.trans hk, .inr ⟨hs, (hr .rsi _ rfl).trans h.load,
      (congrArg BitVec.toNat (hr .r15 _ rfl)).trans hn⟩⟩
  have c1 := hc.1
  have e1 := hr .rdx _ rfl
  have e2 := hr .r8 _ rfl
  have e3 : reg s1.data .rcx = B + BitVec.ofNat 64 p := (hr .rcx _ rfl).trans hv.a
  have e5 : reg s1.data .rdi = 0#64 := hr .rdi _ rfl
  have e6 : (reg s1.data .rsi).toNat = e := (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he
  have e7 : (reg s1.data .rbx).toNat = p := (congrArg BitVec.toNat (hr .rbx _ rfl)).trans hv.p
  evals at c1 e1 e2
  rw [hv.d, he] at c1
  have x1 : reg s1.data .rdx = B + BitVec.ofNat 64 (p + e) := by
    rw [e1, hv.a, word_eq he, BitVec.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have x2 : (reg s1.data .r8).toNat = n - p - e := by
    have y : (reg st.data .rbp - reg st.data .rsi).toNat = n - e := by rw [nsub (by omega), hn, he]
    rw [e2, nsub (by rw [y, hv.p]; omega), y, hv.p]
    omega
  have h := h.kp hk
  refine Eventually.bind (stTail_run hp (A := B + BitVec.ofNat 64 (p + e)) (C0 := 0#64) (n := n - p - e) (i0 := 0)
    (by omega) (h.rd.sub (by omega) (by omega)) (by omega) (by rw [x1, e5]) (by rw [e5]; rfl) (word_eq x2) hs)
    fun s2 ⟨hk2, h2⟩ ↦ ?_
  have hkr := hk2.regs
  have hk2 := hk2.widen (cl' := cl) (by decide +kernel)
  have hk02 := (h0.trans hk).trans hk2
  have h := h.kp hk2
  rcases h2 with ⟨hs2, -⟩ | ⟨hs2, j, hj, h8⟩
  · exact ro_walk hp wT (by decide +kernel) cl (by decide +kernel) hs2
      [(reg s2.data .rsp + BitVec.ofNat 64 48, 8)] ⟨rfl, trivial⟩ rfl ⟨h.slot, trivial⟩ trivial trivial
      ⟨alias48 rfl rfl, trivial⟩ ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨hk02.trans hk3, .inr ⟨hs3,
        (hr3 .rsi _ rfl).trans h.load, (congrArg BitVec.toNat (hr3 .r15 _ rfl)).trans h.hn⟩⟩, trivial⟩
  · refine ro_walk hp wD (by decide +kernel) cl (by decide +kernel) hs2
      [(reg s2.data .rsp + BitVec.ofNat 64 48, 8)] ⟨rfl, trivial⟩ rfl ⟨h.slot, trivial⟩ trivial trivial
      ⟨alias48 rfl rfl, trivial⟩ ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨hk02.trans hk3, .inl ⟨hs3,
        (hr3 .rsi _ rfl).trans h.load, ?_, ?_, e + j, by omega, ?_⟩⟩, trivial⟩
    · exact (congrArg BitVec.toNat (hr3 .rbx _ rfl)).trans ((congrArg BitVec.toNat (hkr .rbx rfl)).trans e7)
    · exact (hr3 .rcx _ rfl).trans ((hkr .rcx rfl).trans e3)
    · have e8 := hr3 .rdi _ rfl
      evals at e8
      have y1 : (reg s2.data .rsi).toNat = e := (congrArg BitVec.toNat (hkr .rsi rfl)).trans e6
      have y2 := word_val h8 (by omega)
      rw [e8, nadd (by omega), y1, y2]

/-- The vector loop, from directive `739`. -/
theorem vec_run (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (h0 : Kp cl m0 st.data) (hpn : p + 16 ≤ n)
    (hv : Vec B n p st.data) (he : (reg st.data .rsi).toNat ≤ n - p - 16)
    (hl : (reg st.data .rdi).toNat = n - p - 16) (hpc : st.pc = Host.addrOf (k + 739)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl m0 st'.data ∧ Hit k n p B st') st := by
  have hw := h.rd.2
  unfold NoWrap at hw
  have hnl := (reg st.data .rbp).isLt
  have hn := h.hn
  refine Eventually.bind (stVec_run hp (n := n - p) (by omega) (by omega) (h.rd.sub (by omega) (by omega)) hv.a h.c2 hl
    he hpc)
    fun s1 ⟨hk, hs, h1⟩ ↦ ?_
  have hkr := hk.regs
  have hk := hk.widen (cl' := cl) (by decide +kernel)
  exact tail_run hp (h.kp hk) (h0.trans hk) (by omega) ⟨(hkr .rcx rfl).trans hv.a,
    (congrArg BitVec.toNat (hkr .rdx rfl)).trans hv.d, (congrArg BitVec.toNat (hkr .rbx rfl)).trans hv.p⟩ rfl h1 hs

/-- **One search**, from directive `698`. -/
theorem find_run (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (h0 : Kp cl m0 st.data) (hm : reg st.data .rsi = B)
    (hP : (reg st.data .rbx).toNat = p) (hpn : p ≤ n) (hpc : st.pc = Host.addrOf (k + 698)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl m0 st'.data ∧ Hit k n p B st') st := by
  have hw := h.rd.2
  unfold NoWrap at hw
  have hnl := (reg st.data .rbp).isLt
  have hn := h.hn
  have x0 : (reg st.data .rbp - reg st.data .rbx).toNat = n - p := by rw [nsub (by omega), hn, hP]
  have xa : reg st.data .rsi + reg st.data .rbx = B + BitVec.ofNat 64 p := by
    rw [hm, word_eq hP, BitVec.zero_add]
  have hrdA : Rd st.data.dmem (B + BitVec.ofNat 64 p) (n - p) := h.rd.sub (by omega) (by omega)
  refine ro_walk hp wH (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · have c1 := hc.2.1
    have c2 := hc.1
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e3 := hr .rsi _ rfl
    evals at c1 c2 e1 e2 e3
    rw [x0, nlit (by omega)] at c1
    rw [xa] at c2 e1 e3
    have hA := (B + BitVec.ofNat 64 p).isLt
    have hAn := hrdA.2
    unfold NoWrap at hAn
    have x3 : (reg s1.data .rsi).toNat ≤ 7 := by rw [e3]; exact up8 (by omega) (by decide)
    have x4 : 0 < (reg s1.data .rsi).toNat := by rw [e3]; exact sub_pos c2
    have e5 : reg s1.data .rdi = 0#64 := hr .rdi _ rfl
    have h := h.kp hk
    generalize hE : (reg s1.data .rsi).toNat = e at x3 x4
    refine Eventually.bind (stHead_run hp (A := B + BitVec.ofNat 64 p) (C0 := 0#64) (n := e) (i0 := 0) (by omega)
      ((h.rd.sub (k := n - p) (by omega) (by omega)).take (by omega)) (by omega) (by rw [e1, e5]) (by rw [e5]; rfl)
      (word_eq hE) hs) fun s2 ⟨hk2, h2⟩ ↦ ?_
    have hkr := hk2.regs
    have hk2 := hk2.widen (cl' := cl) (by decide +kernel)
    have y1 : reg s2.data .rcx = B + BitVec.ofNat 64 p := (hkr .rcx rfl).trans e1
    have y2 : (reg s2.data .rdx).toNat = n - p := by rw [hkr .rdx rfl, e2, x0]
    have y3 : (reg s2.data .rsi).toNat = e := by rw [hkr .rsi rfl]; exact hE
    have y4 : (reg s2.data .rbx).toNat = p := by
      rw [hkr .rbx rfl, show reg s1.data .rbx = _ from hr .rbx _ rfl]; exact hP
    have h0 := (h0.trans hk).trans hk2
    have h := h.kp hk2
    rcases h2 with ⟨hs2, -⟩ | ⟨hs2, j, hj, h8⟩
    · refine ro_walk hp wA (by decide +kernel) cl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial
        trivial ⟨fun s3 hr3 hc3 hs3 hk3 ↦ ?_, fun s3 hr3 hc3 hs3 hk3 ↦ ?_, trivial⟩
      all_goals
        have hv : Vec B n p s3.data := ⟨(hr3 .rcx _ rfl).trans y1, (congrArg BitVec.toNat (hr3 .rdx _ rfl)).trans y2,
          (congrArg BitVec.toNat (hr3 .rbx _ rfl)).trans y4⟩
        have z1 : (reg s3.data .rsi).toNat = e := (congrArg BitVec.toNat (hr3 .rsi _ rfl)).trans y3
        have z2 := hr3 .rdi _ rfl
        have c3 := hc3.1
        evals at z2 c3
        rw [nneg16 (by omega), y2, y3] at c3
      · exact tail_run hp (h.kp hk3) (h0.trans hk3) hpn hv z1 (by omega) hs3
      · exact vec_run hp (h.kp hk3) (h0.trans hk3) (by omega) hv (by omega) (by rw [z2, nneg16 (by omega), y2]) hs3
    · exact ro_walk hp wR (by decide +kernel) cl (by decide +kernel) hs2
        [(reg s2.data .rsp + BitVec.ofNat 64 48, 8)] ⟨rfl, trivial⟩ rfl ⟨h.slot, trivial⟩ trivial trivial
        ⟨alias48 rfl rfl, trivial⟩ ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨h0.trans hk3, .inl ⟨hs3,
          (hr3 .rsi _ rfl).trans h.load, (congrArg BitVec.toNat (hr3 .rbx _ rfl)).trans y4, (hr3 .rcx _ rfl).trans y1,
          j, by omega, (congrArg BitVec.toNat (hr3 .rdi _ rfl)).trans (word_val h8 (by omega))⟩⟩, trivial⟩
  · have c1 := hc.2.1
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e3 : reg s1.data .rsi = 0#64 := hr .rsi _ rfl
    have e4 := hr .rdi _ rfl
    evals at c1 e1 e2 e4
    rw [x0, nlit (by omega)] at c1
    refine vec_run hp (h.kp hk) (h0.trans hk) (by omega) ⟨by rw [e1, xa], by rw [e2, x0],
      (congrArg BitVec.toNat (hr .rbx _ rfl)).trans hP⟩ (by rw [e3]; exact Nat.zero_le _) ?_ hs
    rw [e4, nneg16 (by omega), x0]
  · have h := h.kp hk
    exact ro_walk hp wE (by decide +kernel) cl (by decide +kernel) hs [] trivial rfl trivial trivial trivial trivial
      ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨(h0.trans hk).trans hk3, .inr ⟨hs3,
        (hr3 .rsi _ rfl).trans ((hr .rsi _ rfl).trans hm), (congrArg BitVec.toNat (hr3 .r15 _ rfl)).trans h.hn⟩⟩,
          trivial⟩
  · have c2 := hc.1
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e5 : reg s1.data .rdi = 0#64 := hr .rdi _ rfl
    evals at c2 e1 e2
    rw [hn, hP] at c2
    have h := h.kp hk
    refine Eventually.bind (stShort_run hp (A := B + BitVec.ofNat 64 p) (C0 := 0#64) (n := n - p) (i0 := 0) (by omega)
      (h.rd.sub (by omega) (by omega)) (by omega) (by rw [e1, xa, e5]) (by rw [e5]; rfl) (word_eq (by rw [e2, x0])) hs)
      fun s2 ⟨hk2, h2⟩ ↦ ?_
    have hkr := hk2.regs
    have hk2 := hk2.widen (cl' := cl) (by decide +kernel)
    have y5 : reg s2.data .rsi = B := (hkr .rsi rfl).trans ((hr .rsi _ rfl).trans hm)
    have h0 := (h0.trans hk).trans hk2
    have h := h.kp hk2
    rcases h2 with ⟨hs2, -⟩ | ⟨hs2, j, hj, h8⟩
    · exact ro_walk hp wS (by decide +kernel) cl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial trivial
        ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨h0.trans hk3, .inr ⟨hs3, (hr3 .rsi _ rfl).trans y5,
          (congrArg BitVec.toNat (hr3 .r15 _ rfl)).trans h.hn⟩⟩, trivial⟩
    · refine .done _ ⟨h0, .inl ⟨hs2, y5, ?_, (hkr .rcx rfl).trans (e1.trans xa), j, by omega, word_val h8 (by omega)⟩⟩
      rw [hkr .rbx rfl, show reg s1.data .rbx = _ from hr .rbx _ rfl]
      exact hP

/-- **The end of a line**: from directive `698`, at a position `p0` of the text; to `800` with the position `q > p0`
after a newline (the byte `10`) in RBX, R12 and R15 and `0` in R14, or to `793` with the text's length. -/
theorem search (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (hm : reg st.data .rsi = B) {p0 : Nat}
    (hP : (reg st.data .rbx).toNat = p0) (hpn : p0 ≤ n) (hpc : st.pc = Host.addrOf (k + 698)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 800) ∧ reg st'.data .rsi = B ∧ reg st'.data .r14 = 0#64 ∧
        ∃ q, p0 < q ∧ q ≤ n ∧ (reg st'.data .rbx).toNat = q ∧ (reg st'.data .r12).toNat = q ∧
          (reg st'.data .r15).toNat = q ∧ st'.data.dmem.get? (B + BitVec.ofNat 64 (q - 1)) = some 10) ∨
        Fin k n B st')) st := by
  refine loop (fun μ s ↦ Kp cl st.data s.data ∧ ∃ p, p0 ≤ p ∧ p ≤ n ∧ μ = n - p ∧ reg s.data .rsi = B ∧
      (reg s.data .rbx).toNat = p ∧ s.pc = Host.addrOf (k + 698)) ?_
    ⟨Kp.refl _, p0, Nat.le_refl _, hpn, rfl, hm, hP, hpc⟩
  clear hm hP hpn hpc
  rintro μ s ⟨hk0, p, hp0, hpn, rfl, hm, hP, hpc⟩
  refine Eventually.bind (find_run hp (h.kp hk0) hk0 hm hP hpn hpc) fun s1 ⟨hk1, h1⟩ ↦ ?_
  rcases h1.symm with hf | ⟨hs1, hm1, hP1, hA1, i, hi, h8⟩
  · exact .done _ (.inl ⟨hk1, .inr hf⟩)
  have h := h.kp hk1
  have hn := h.hn
  have hnl := (reg s1.data .rbp).isLt
  have hw := h.rd.2
  unfold NoWrap at hw
  have x1 : (reg s1.data .rdi + reg s1.data .rbx).toNat = p + i := by rw [nadd (by omega), hP1, h8]; omega
  have x2 : (reg s1.data .rdi + reg s1.data .rbx + BitVec.ofNat 64 1).toNat = p + i + 1 := by rw [ninc (by omega), x1]
  have ha : reg s1.data .rcx + reg s1.data .rdi = B + BitVec.ofNat 64 (p + i) := by
    rw [hA1, word_eq h8, BitVec.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrd : Rd s1.data.dmem (reg s1.data .rcx + reg s1.data .rdi) 1 := by
    rw [ha]
    exact h.rd.sub (by omega) (by omega)
  refine ro_walk hp wF (by decide +kernel) cl (by decide +kernel) hs1
    [(reg s1.data .rcx + reg s1.data .rdi, 1)] ⟨rfl, trivial⟩ rfl ⟨hrd, trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ ?_, trivial⟩
  all_goals
    have hm2 : reg st'.data .rsi = B := (hr .rsi _ rfl).trans hm1
    have hk2 := hk1.trans hk
    have e1 := hr .rbx _ rfl
    have e2 := hr .r15 _ rfl
    evals at e1 e2
  · have c1 := hc.2.1
    evals at c1
    rw [x1, hn] at c1
    omega
  · exact .done _ (.inr ⟨n - (p + i + 1), by omega, hk2, p + i + 1, by omega, by omega, rfl, hm2, by rw [e1, x2], hs⟩)
  · have c1 := hc.1
    evals at c1
    rw [x2, hn] at c1
    omega
  · exact .done _ (.inr ⟨n - (p + i + 1), by omega, hk2, p + i + 1, by omega, by omega, rfl, hm2, by rw [e1, x2], hs⟩)
  · have e3 := hr .r12 _ rfl
    evals at e3
    have hby := byte_found (r := 0) (hrd.1 0 (by omega)) hc.1
    have hby' : s1.data.dmem.get? (reg s1.data .rcx + reg s1.data .rdi + BitVec.ofNat 64 0) = some 10 := hby
    rw [ha, addr_add, Nat.add_zero] at hby'
    refine .done _ (.inl ⟨hk2, .inl ⟨hs, hm2, hr .r14 _ rfl, p + i + 1, by omega, by omega, by rw [e1, x2],
      by rw [e3, x2], by rw [e2, x2], ?_⟩⟩)
    rw [hk.mem, Nat.add_sub_cancel]
    exact hby'

end

end

end ProverAsm.Runtime.Topo.PerfCores.StatusNl
