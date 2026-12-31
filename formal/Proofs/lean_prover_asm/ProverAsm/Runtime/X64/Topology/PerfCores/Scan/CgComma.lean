module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Loops.CgComma

/-!
# `perf_cores`: the next `,` of a cgroup line's controllers (x86-64)

Directives `263` to `347`: from a position in the slice of `n` bytes at `B`, the next `,`. The vector path moves the
slice's address and the start `o` of the current name to other registers, so the search ends at one of three places:
`347` at a `,`, `364` or `386` at the slice's end.
-/

namespace ProverAsm.Runtime.Topo.PerfCores.CgComma

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime.Topo.PerfCores
open ProverX64V3Clmul.Pool.TopologyPerfCores (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk wH := run code jumpTargets [272, 292, 305, 364] 263 (roS [] [] [] [] [])

sym_walk wS := run code jumpTargets [364] 278 (roS [] [] [] [] [])

sym_walk wA := run code jumpTargets [305, 319] 298 (roS [] [] [] [] [])

sym_walk wV := run code jumpTargets [330, 386] 319 (roS [] [] [] [] [])

sym_walk wT := run code jumpTargets [364] 336 (roS [] [] [] [] [])

sym_walk wD := run code jumpTargets [339] 337 (roS [] [] [] [] [])

sym_walk wF := run code jumpTargets [263, 347, 364] 339
  (roS [1] [] [] [((.bin .add .W64 (.reg .r9) (.bin .add .W64 (.reg .rax) (.reg .r8))), 0, 0)] [])

/-- The registers it changes. -/
abbrev cl : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14]

/-- The constant of the vector loop. -/
def cst : Label := ".LCPI584_2"

/-- **What the search reads**: the slice of `n` bytes at `B`, its length in R13, and the constant. -/
structure Ctx [Kraken.Labels] (B : BitVec 64) (n : Nat) (m : MachineData) : Prop where
  rd : Rd m.dmem B n
  hn : (reg m .r13).toNat = n
  c2 : Rd m.dmem (Kraken.label! cst).toBitVec 16

/-- The slice's address and the current name's start, where they are outside the vector path. -/
def Home (B o : BitVec 64) (m : MachineData) : Prop := reg m .r9 = B ∧ reg m .rdi = o

/-- Where they are in the vector path. -/
def Away (B o : BitVec 64) (m : MachineData) : Prop := reg m .rdi = B ∧ reg m .r14 = o

/-- The search's end without a `,`. -/
def Fin [Host] (k : Nat) (B o : BitVec 64) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 364) ∧ Home B o st.data) ∨ (st.pc = Host.addrOf (k + 386) ∧ Away B o st.data)

/-- One search: a byte found `i` after the position `p`, or the end. -/
def Hit [Host] (k n p : Nat) (B o : BitVec 64) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 339) ∧ Home B o st.data ∧ (reg st.data .rax).toNat = p ∧
    ∃ i, p + i < n ∧ (reg st.data .r8).toNat = i) ∨ Fin k B o st

/-- The vector path's registers: at `p`, the rest of the slice and its length. -/
structure Vec (B o : BitVec 64) (n p : Nat) (m : MachineData) : Prop where
  away : Away B o m
  a : reg m .rcx = B + BitVec.ofNat 64 p
  d : (reg m .rdx).toNat = n - p
  p : (reg m .rax).toNat = p

end

public section

theorem Ctx.kp [Kraken.Labels] {B : BitVec 64} {n : Nat} {m m' : MachineData} (h : Ctx B n m) (hk : Kp cl m m') :
    Ctx B n m' :=
  ⟨by rw [hk.mem]; exact h.rd, by rw [hk.regs .r13 rfl]; exact h.hn, by rw [hk.mem]; exact h.c2⟩

section
variable [Host] {k n p : Nat} {B o : BitVec 64} {m0 : MachineData} {st : MachineState}

/-- The rest after the vector loop, from directive `319`: `e` bytes are done. -/
theorem tail_run (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (h0 : Kp cl m0 st.data) (hpn : p ≤ n)
    (hv : Vec B o n p st.data) {e : Nat} (he : (reg st.data .rsi).toNat = e) (hen : e ≤ n - p)
    (hpc : st.pc = Host.addrOf (k + 319)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl m0 st'.data ∧ Hit k n p B o st') st := by
  have hw := h.rd.2
  unfold NoWrap at hw
  have hn13 := (reg st.data .r13).isLt
  have hn := h.hn
  refine ro_walk hp wV (by decide +kernel) cl (by decide +kernel) hpc [] trivial rfl trivial trivial trivial trivial
    ⟨fun s1 hr hc hs hk ↦ ?_, fun s1 hr hc hs hk ↦ ?_, trivial⟩
  · exact .done _ ⟨h0.trans hk, .inr (.inr ⟨hs, (hr .rdi _ rfl).trans hv.away.1, (hr .r14 _ rfl).trans hv.away.2⟩)⟩
  have c1 := hc.1
  have e1 := hr .rcx _ rfl
  have e2 := hr .rdx _ rfl
  have e3 : reg s1.data .rdi = o := (hr .rdi _ rfl).trans hv.away.2
  have e4 : reg s1.data .r9 = B := (hr .r9 _ rfl).trans hv.away.1
  have e5 : reg s1.data .r8 = 0#64 := hr .r8 _ rfl
  have e6 : (reg s1.data .rsi).toNat = e := (congrArg BitVec.toNat (hr .rsi _ rfl)).trans he
  have e7 : (reg s1.data .rax).toNat = p := (congrArg BitVec.toNat (hr .rax _ rfl)).trans hv.p
  evals at c1 e1 e2
  rw [hv.d, he] at c1
  have x1 : reg s1.data .rcx = B + BitVec.ofNat 64 (p + e) := by
    rw [e1, hv.a, BitVec.add_comm, BitVec.add_assoc, word_eq he, BitVec.zero_add, ← BitVec.ofNat_add]
  have x2 : (reg s1.data .rdx).toNat = n - p - e := by
    have y : (reg st.data .r13 - reg st.data .rsi).toNat = n - e := by rw [nsub (by omega), hn, he]
    rw [e2, nsub (by rw [y, hv.p]; omega), y, hv.p]
    omega
  have h := h.kp hk
  refine Eventually.bind (cgTail_run hp (A := B + BitVec.ofNat 64 (p + e)) (C0 := 0#64) (n := n - p - e) (i0 := 0)
    (by omega) (h.rd.sub (by omega) (by omega)) (by omega) (by rw [x1, e5]) (by rw [e5]; rfl) (word_eq x2) hs)
    fun s2 ⟨hk2, h2⟩ ↦ ?_
  have hkr := hk2.regs
  have hk2 := hk2.widen (cl' := cl) (by decide +kernel)
  have hk02 := (h0.trans hk).trans hk2
  rcases h2 with ⟨hs2, -⟩ | ⟨hs2, j, hj, h8⟩
  · refine ro_walk hp wT (by decide +kernel) cl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial trivial
      ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨hk02.trans hk3, .inr (.inl ⟨hs3, ?_, ?_⟩)⟩, trivial⟩
    · exact (hr3 .r9 _ rfl).trans ((hkr .r9 rfl).trans e4)
    · exact (hr3 .rdi _ rfl).trans ((hkr .rdi rfl).trans e3)
  · refine ro_walk hp wD (by decide +kernel) cl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial trivial
      ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨hk02.trans hk3, .inl ⟨hs3, ⟨?_, ?_⟩, ?_, e + j, by omega, ?_⟩⟩, trivial⟩
    · exact (hr3 .r9 _ rfl).trans ((hkr .r9 rfl).trans e4)
    · exact (hr3 .rdi _ rfl).trans ((hkr .rdi rfl).trans e3)
    · exact (congrArg BitVec.toNat (hr3 .rax _ rfl)).trans ((congrArg BitVec.toNat (hkr .rax rfl)).trans e7)
    · have e8 := hr3 .r8 _ rfl
      evals at e8
      have y1 : (reg s2.data .rsi).toNat = e := (congrArg BitVec.toNat (hkr .rsi rfl)).trans e6
      have y2 := word_val h8 (by omega)
      rw [e8, nadd (by omega), y1, y2]

/-- The vector loop, from directive `305`. -/
theorem vec_run (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (h0 : Kp cl m0 st.data) (hpn : p + 16 ≤ n)
    (hv : Vec B o n p st.data) (he : (reg st.data .rsi).toNat ≤ n - p - 16)
    (hl : (reg st.data .r8).toNat = n - p - 16) (hpc : st.pc = Host.addrOf (k + 305)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl m0 st'.data ∧ Hit k n p B o st') st := by
  have hw := h.rd.2
  unfold NoWrap at hw
  have hn13 := (reg st.data .r13).isLt
  have hn := h.hn
  refine Eventually.bind (cgVec_run hp (n := n - p) (by omega) (by omega) (h.rd.sub (by omega) (by omega)) hv.a h.c2 hl
    he hpc)
    fun s1 ⟨hk, hs, h1⟩ ↦ ?_
  have hkr := hk.regs
  have hk := hk.widen (cl' := cl) (by decide +kernel)
  exact tail_run hp (h.kp hk) (h0.trans hk) (by omega)
    ⟨⟨(hkr .rdi rfl).trans hv.away.1, (hkr .r14 rfl).trans hv.away.2⟩, (hkr .rcx rfl).trans hv.a,
      (congrArg BitVec.toNat (hkr .rdx rfl)).trans hv.d, (congrArg BitVec.toNat (hkr .rax rfl)).trans hv.p⟩ rfl h1 hs

/-- **One search**, from directive `263`. -/
theorem find_run (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (h0 : Kp cl m0 st.data) (hm : Home B o st.data)
    (hP : (reg st.data .rax).toNat = p) (hpn : p ≤ n) (hpc : st.pc = Host.addrOf (k + 263)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl m0 st'.data ∧ Hit k n p B o st') st := by
  have hw := h.rd.2
  unfold NoWrap at hw
  have hn13 := (reg st.data .r13).isLt
  have hn := h.hn
  have x0 : (reg st.data .r13 - reg st.data .rax).toNat = n - p := by rw [nsub (by omega), hn, hP]
  have xa : reg st.data .r9 + reg st.data .rax = B + BitVec.ofNat 64 p := by
    rw [hm.1, word_eq hP, BitVec.zero_add]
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
    have e5 : reg s1.data .r8 = 0#64 := hr .r8 _ rfl
    have h := h.kp hk
    generalize hE : (reg s1.data .rsi).toNat = e at x3 x4
    refine Eventually.bind (cgHead_run hp (A := B + BitVec.ofNat 64 p) (C0 := 0#64) (n := e) (i0 := 0) (by omega)
      ((h.rd.sub (k := n - p) (by omega) (by omega)).take (by omega)) (by omega) (by rw [e1, e5]) (by rw [e5]; rfl)
      (word_eq hE) hs) fun s2 ⟨hk2, h2⟩ ↦ ?_
    have hkr := hk2.regs
    have hk2 := hk2.widen (cl' := cl) (by decide +kernel)
    have y1 : reg s2.data .rcx = B + BitVec.ofNat 64 p := (hkr .rcx rfl).trans e1
    have y2 : (reg s2.data .rdx).toNat = n - p := by rw [hkr .rdx rfl, e2, x0]
    have y3 : (reg s2.data .rsi).toNat = e := by rw [hkr .rsi rfl]; exact hE
    have y4 : (reg s2.data .rax).toNat = p := by
      rw [hkr .rax rfl, show reg s1.data .rax = _ from hr .rax _ rfl]; exact hP
    have y5 : reg s2.data .r9 = B := by rw [hkr .r9 rfl, show reg s1.data .r9 = _ from hr .r9 _ rfl]; exact hm.1
    have y6 : reg s2.data .rdi = o := by rw [hkr .rdi rfl, show reg s1.data .rdi = _ from hr .rdi _ rfl]; exact hm.2
    have h0 := (h0.trans hk).trans hk2
    have h := h.kp hk2
    rcases h2 with ⟨hs2, -⟩ | ⟨hs2, j, hj, h8⟩
    · refine ro_walk hp wA (by decide +kernel) cl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial
        trivial ⟨fun s3 hr3 hc3 hs3 hk3 ↦ ?_, fun s3 hr3 hc3 hs3 hk3 ↦ ?_, trivial⟩
      all_goals
        have hv : Vec B o n p s3.data := ⟨⟨(hr3 .rdi _ rfl).trans y5, (hr3 .r14 _ rfl).trans y6⟩,
          (hr3 .rcx _ rfl).trans y1, (congrArg BitVec.toNat (hr3 .rdx _ rfl)).trans y2,
          (congrArg BitVec.toNat (hr3 .rax _ rfl)).trans y4⟩
        have z1 : (reg s3.data .rsi).toNat = e := (congrArg BitVec.toNat (hr3 .rsi _ rfl)).trans y3
        have z2 := hr3 .r8 _ rfl
        have c3 := hc3.1
        evals at z2 c3
        rw [nneg16 (by omega), y2, y3] at c3
      · exact tail_run hp (h.kp hk3) (h0.trans hk3) hpn hv z1 (by omega) hs3
      · exact vec_run hp (h.kp hk3) (h0.trans hk3) (by omega) hv (by omega) (by rw [z2, nneg16 (by omega), y2]) hs3
    · exact .done _ ⟨h0, .inl ⟨hs2, ⟨y5, y6⟩, y4, j, by omega, word_val h8 (by omega)⟩⟩
  · have c1 := hc.2.1
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e3 : reg s1.data .rsi = 0#64 := hr .rsi _ rfl
    have e4 := hr .r8 _ rfl
    evals at c1 e1 e2 e4
    rw [x0, nlit (by omega)] at c1
    refine vec_run hp (h.kp hk) (h0.trans hk) (by omega) ⟨⟨(hr .rdi _ rfl).trans hm.1, (hr .r14 _ rfl).trans hm.2⟩,
      by rw [e1, xa], by rw [e2, x0], (congrArg BitVec.toNat (hr .rax _ rfl)).trans hP⟩
        (by rw [e3]; exact Nat.zero_le _)
      ?_ hs
    rw [e4, nneg16 (by omega), x0]
  · exact .done _ ⟨h0.trans hk, .inr (.inl ⟨hs, (hr .r9 _ rfl).trans hm.1, (hr .rdi _ rfl).trans hm.2⟩)⟩
  · have c2 := hc.1
    have e1 := hr .rcx _ rfl
    have e2 := hr .rdx _ rfl
    have e5 : reg s1.data .r8 = 0#64 := hr .r8 _ rfl
    evals at c2 e1 e2
    rw [hn, hP] at c2
    have h := h.kp hk
    refine Eventually.bind (cgShort_run hp (A := B + BitVec.ofNat 64 p) (C0 := 0#64) (n := n - p) (i0 := 0) (by omega)
      (h.rd.sub (by omega) (by omega)) (by omega) (by rw [e1, xa, e5]) (by rw [e5]; rfl) (word_eq (by rw [e2, x0])) hs)
      fun s2 ⟨hk2, h2⟩ ↦ ?_
    have hkr := hk2.regs
    have hk2 := hk2.widen (cl' := cl) (by decide +kernel)
    have y5 : reg s2.data .r9 = B := (hkr .r9 rfl).trans ((hr .r9 _ rfl).trans hm.1)
    have y6 : reg s2.data .rdi = o := (hkr .rdi rfl).trans ((hr .rdi _ rfl).trans hm.2)
    have h0 := (h0.trans hk).trans hk2
    rcases h2 with ⟨hs2, -⟩ | ⟨hs2, j, hj, h8⟩
    · exact ro_walk hp wS (by decide +kernel) cl (by decide +kernel) hs2 [] trivial rfl trivial trivial trivial trivial
        ⟨fun s3 hr3 _ hs3 hk3 ↦ .done _ ⟨h0.trans hk3, .inr (.inl
          ⟨hs3, (hr3 .r9 _ rfl).trans y5, (hr3 .rdi _ rfl).trans y6⟩)⟩, trivial⟩
    · refine .done _ ⟨h0, .inl ⟨hs2, ⟨y5, y6⟩, ?_, j, by omega, word_val h8 (by omega)⟩⟩
      rw [hkr .rax rfl, show reg s1.data .rax = _ from hr .rax _ rfl]
      exact hP

/-- **The next `,`**: from directive `263`, at a position `p0` of the slice; to `347` at a `,` at a position `q ≥ p0`,
which is in R8 and the next one in R14, or to the search's end. -/
theorem search (hp : NativeRustcX64.Placed code k) (h : Ctx B n st.data) (hm : Home B o st.data) {p0 : Nat}
    (hP : (reg st.data .rax).toNat = p0) (hpn : p0 ≤ n) (hpc : st.pc = Host.addrOf (k + 263)) :
    Eventually (step1 Host.exe) (fun st' ↦ Kp cl st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 347) ∧ Home B o st'.data ∧ ∃ q, p0 ≤ q ∧ q < n ∧ (reg st'.data .r8).toNat = q ∧
        (reg st'.data .r14).toNat = q + 1) ∨ Fin k B o st')) st := by
  refine loop (fun μ s ↦ Kp cl st.data s.data ∧ ∃ p, p0 ≤ p ∧ p ≤ n ∧ μ = n - p ∧ Home B o s.data ∧
      (reg s.data .rax).toNat = p ∧ s.pc = Host.addrOf (k + 263)) ?_
    ⟨Kp.refl _, p0, Nat.le_refl _, hpn, rfl, hm, hP, hpc⟩
  clear hm hP hpn hpc
  rintro μ s ⟨hk0, p, hp0, hpn, rfl, hm, hP, hpc⟩
  refine Eventually.bind (find_run hp (h.kp hk0) hk0 hm hP hpn hpc) fun s1 ⟨hk1, h1⟩ ↦ ?_
  rcases h1.symm with hf | ⟨hs1, hm1, hP1, i, hi, h8⟩
  · exact .done _ (.inl ⟨hk1, .inr hf⟩)
  have h := h.kp hk1
  have hn := h.hn
  have hn13 := (reg s1.data .r13).isLt
  have hw := h.rd.2
  unfold NoWrap at hw
  have x1 : (reg s1.data .rax + reg s1.data .r8).toNat = p + i := by rw [nadd (by omega), hP1, h8]
  have x2 : (reg s1.data .r8 + reg s1.data .rax + BitVec.ofNat 64 1).toNat = p + i + 1 := by
    rw [BitVec.add_comm (reg s1.data .r8), ninc (by omega), x1]
  refine ro_walk hp wF (by decide +kernel) cl (by decide +kernel) hs1
    [(reg s1.data .r9 + (reg s1.data .rax + reg s1.data .r8), 1)] ⟨rfl, trivial⟩ rfl ⟨?_, trivial⟩ trivial trivial
    ⟨alias0 (by evalb <;> rfl), trivial⟩
    ⟨fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_, fun st' hr hc hs hk ↦ ?_,
      fun st' hr hc hs hk ↦ ?_, trivial⟩
  · rw [hm1.1, word_eq x1, BitVec.zero_add]
    exact h.rd.sub (by omega) (by omega)
  all_goals
    have hm2 : Home B o st'.data := ⟨(hr .r9 _ rfl).trans hm1.1, (hr .rdi _ rfl).trans hm1.2⟩
    have hk2 := hk1.trans hk
  · exact .done _ (.inl ⟨hk2, .inr (.inl ⟨hs, hm2⟩)⟩)
  · have e1 := hr .rax _ rfl
    evals at e1
    exact .done _ (.inr ⟨n - (p + i + 1), by omega, hk2, p + i + 1, by omega, by omega, rfl, hm2, by rw [e1, x2], hs⟩)
  · exact .done _ (.inl ⟨hk2, .inr (.inl ⟨hs, hm2⟩)⟩)
  · have e1 := hr .rax _ rfl
    evals at e1
    exact .done _ (.inr ⟨n - (p + i + 1), by omega, hk2, p + i + 1, by omega, by omega, rfl, hm2, by rw [e1, x2], hs⟩)
  · have e1 := hr .r8 _ rfl
    have e2 := hr .r14 _ rfl
    evals at e1 e2
    exact .done _ (.inl ⟨hk2, .inl ⟨hs, hm2, p + i, by omega, by omega, by rw [e1, x1], by rw [e2, x2]⟩⟩)

end

end

end ProverAsm.Runtime.Topo.PerfCores.CgComma
