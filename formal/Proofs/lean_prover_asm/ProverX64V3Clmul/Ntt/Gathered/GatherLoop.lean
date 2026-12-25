module

public import ProverX64V3Clmul.Ntt.Gathered.PieceLoop

/-!
# `GatheredPass::run`'s closure: a gather copies the group into a buffer

For either copy of the loop (`GatherSite`) and any `R` rows apart (`GOk`): from the first row's head (`GRow` at `0`)
the machine reaches the exit with every row in the buffer (`GFin`), no other byte changed but the calls' stack, and RSP
kept (`gather_loop`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

@[expose] public section

/-- **A gather's hypotheses**, for the data of a piece loop (`PArgs`) of `R` rows of one piece: the row `q` from
`B0 + 8 q RS` to `D0 + 8 q pc`; the frame's words the loop reads. -/
structure GOk [Kraken.Labels] (L : GatherSite) (x : PArgs) : Prop extends FOk x [] L.reads where
  kE : x.K = 1
  dstE : ∀ q < x.R, x.dst q = x.D0 + BitVec.ofNat 64 (8 * (q * x.pc))
  srcE : ∀ q < x.R, x.src q = x.B0 + BitVec.ofNat 64 (8 * (q * x.RS))
  ePc : ∀ o, L.oPc = some o → x.rw o = BitVec.ofNat 64 x.pc
  eSt : ∀ o, L.st = .inr o → x.rw o = BitVec.ofNat 64 (8 * x.RS)

/-- The registers over all rows. -/
structure GReg [Kraken.Labels] (L : GatherSite) (x : PArgs) (d : MachineData) : Prop where
  st : ∀ r, L.st = .inl r → reg d r = BitVec.ofNat 64 (8 * x.RS)
  ind : L.ind = true → reg d .r12 = (Kraken.Labels.label! "memcpy").toBitVec
  keep : ∀ r ∈ L.keep, reg d r = x.r0 r

/-- **At row `q`'s head.** -/
structure GRow [Kraken.Labels] (L : GatherSite) (x : PArgs) (q : Nat) (d : MachineData) : Prop where
  lt : q < x.R
  rsp : reg d .rsp = x.F
  regs : GReg L x d
  pc : L.oPc = none → reg d L.pc = BitVec.ofNat 64 x.pc
  rem : reg d L.rem = BitVec.ofNat 64 ((x.R - q) * x.pc)
  dst : reg d L.dst = x.dst q
  src : reg d L.src = x.src q
  df : d.df = false
  mem : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk []) q d.dmem

/-- **Around the call on row `q`**, the `n` rows copied apart. -/
structure GIn [Kraken.Labels] (L : GatherSite) (x : PArgs) (q n : Nat) (d : MachineData) : Prop where
  lt : q < x.R
  regs : GReg L x d
  pc : reg d L.pc = BitVec.ofNat 64 x.pc
  by_ : reg d L.by_ = BitVec.ofNat 64 (8 * x.pc)
  rem : reg d L.rem = BitVec.ofNat 64 ((x.R - (q + 1)) * x.pc)
  dst : reg d L.dst = x.dst q
  src : reg d L.src = x.src q
  df : d.df = false
  mem : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk []) n d.dmem

/-- **After the last row.** -/
structure GFin (L : GatherSite) (x : PArgs) (d : MachineData) : Prop where
  rsp : reg d .rsp = x.F
  keep : ∀ r ∈ L.keep, reg d r = x.r0 r
  df : d.df = false
  mem : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk []) x.R d.dmem

end

public section

section
variable {L : GatherSite} {x : PArgs}

variable [Host] {code : List Directive} {k : Nat} (hp : Placed code k) (C : L.Code code) (hx : GOk L x)

omit [Host] in
include C in
/-- `wellFormed`, as facts. -/
theorem gwf_facts : (∀ o ∈ L.reads, o + 16 ≤ frN) ∧
    ∀ r ∈ [L.rem, L.pc, L.dst, L.src, L.by_] ++ L.rowRegs, calleeSaved r = true := by
  have h := C.wf
  simp only [GatherSite.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h

theorem GReg.trans {d d' : MachineData} (h : GReg L x d) (hk : ∀ r ∈ L.rowRegs, reg d' r = reg d r) : GReg L x d' :=
  ⟨fun r hr ↦ (hk _ (by simp [GatherSite.rowRegs, hr])).trans (h.st r hr),
    fun hi ↦ (hk _ (by simp [GatherSite.rowRegs, hi])).trans (h.ind hi),
    fun r hr ↦ (hk _ (List.mem_append_right _ hr)).trans (h.keep r hr)⟩

include C hx in
/-- The words the loop reads, with `n` rows copied. -/
theorem GOk.reads {n : Nat} (hn : n ≤ x.R) {d : MachineData}
    (hC : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk []) n d.dmem) {o : Nat} (ho : o ∈ L.reads) (ret : BitVec 64) :
    (PieceSite.fw o).eval (frE x.F d ret) = x.rw o :=
  fw_eval (hx.toFOk.rdAt ho ((gwf_facts C).1 o ho) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (by rw [hx.kE, Nat.mul_one]; exact hn) hC)

include hp C hx

/-- **A row**: its call and the cursors one row on, to the next row's head or the exit. -/
theorem gather_row (hcpy : MemcpySpec x.Sc) {q : Nat} {st : MachineState} (h : GRow L x q st.data)
    (hpc : st.pc = Host.addrOf (k + L.head)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + L.head) ∧ GRow L x (q + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + L.exit) ∧ GFin L x st'.data)) st := by
  obtain ⟨w1, w2⟩ := gwf_facts C
  have hN : x.R * x.K = x.R := by rw [hx.kE, Nat.mul_one]
  have hq := h.lt
  have hlt := hx.lt
  rw [hN] at hlt
  have hP := hx.geo.pos
  have hleW : (x.R - (q + 1)) * x.pc ≤ x.R * x.pc := Nat.mul_le_mul_right _ (by omega)
  have hpcle : x.pc ≤ x.R * x.pc := Nat.le_mul_of_pos_left _ (by omega)
  let ret : BitVec 64 := (Host.addrOf (k + L.ret)).toBitVec
  obtain ⟨hwf, hm⟩ := hx.toFOk.env (by omega) h.mem h.rsp ret
  have hpcS : L.pcS.eval (frE x.F st.data ret) = BitVec.ofNat 64 x.pc := by
    unfold GatherSite.pcS
    cases ho : L.oPc with
    | none => exact h.pc ho
    | some o => exact (hx.reads C (Nat.le_of_lt hq) h.mem (by simp [GatherSite.reads, ho]) ret).trans (hx.ePc o ho)
  have h8 : (Sym.bin .mul .W64 L.pcS (.lit 8)).eval (frE x.F st.data ret) = BitVec.ofNat 64 (8 * x.pc) := by
    rw [ev_mul, hpcS, ev_lit, ← BitVec.ofNat_mul, Nat.mul_comm]
  refine Eventually.bind (p := fun st1 ↦ GIn L x q q st1.data ∧ st1.pc = Kraken.Labels.label! "memcpy" ∧
      retOf st1.data = Host.addrOf (k + L.ret) ∧ rspOf st1.data = x.F - 8#64 ∧ reg st1.data .rdi = x.dst q ∧
      reg st1.data .rsi = x.src q ∧ reg st1.data .rdx = BitVec.ofNat 64 (8 * x.pc))
    (walk_cases hp C.wH hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_)
    fun st1 ⟨h1, hpc1, hret1, hrsp1, hdi1, hsi1, hdx1⟩ ↦ ?_
  · have := List.all_eq_true.mp C.okH lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at this
    rw [this.1]
    cases L.ind <;> rfl
  · have hok := List.all_eq_true.mp C.okH lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at hok
    obtain ⟨hs, h1, h2, h3, h4, h5, h6, h7, h9, h10, h11, hwr⟩ := hok
    rw [hs] at hpc'
    have hstk : SameOutside st.data.dmem st'.data.dmem (x.Stk []) :=
      hx.toFOk.within (fun _ h ↦ absurd h List.not_mem_nil) hwf hm' hwr fun p hp ↦ .inl (List.mem_singleton.mp hp)
    have hjump : st'.pc = Kraken.Labels.label! "memcpy" ∧ retOf st'.data = Host.addrOf (k + L.ret) := by
      cases hi : L.ind with
      | false => rw [hi] at hpc'; exact hpc'
      | true =>
        rw [hi] at hpc'
        refine ⟨hpc'.1.trans ?_, hpc'.2⟩
        rw [show (Sym.reg .r12).eval (frE x.F st.data ret) = _ from h.regs.ind hi]
        rfl
    refine ⟨⟨hq, h.regs.trans fun r hr ↦ hm'.regs r _ (h11 r hr), (hm'.regs _ _ h6).trans hpcS,
      (hm'.regs _ _ h5).trans h8, ?_, (hm'.regs _ _ h7).trans h.dst, (hm'.regs _ _ h9).trans h.src, hm'.df.trans h.df,
      h.mem.frame hx.pieces (by omega) hstk (hm'.kept_ro hwf)⟩, hjump.1, hjump.2, (hm'.regs _ _ h4).trans ?_,
      (hm'.regs _ _ h1).trans h.dst, (hm'.regs _ _ h2).trans h.src, (hm'.regs _ _ h3).trans h8⟩
    · rw [show reg st'.data L.rem = _ from hm'.regs _ _ h10, ev_sub, hpcS]
      show reg st.data L.rem - _ = _
      rw [h.rem, show x.R - q = x.R - (q + 1) + 1 by omega, Nat.succ_mul, BitVec.ofNat_add, BitVec.add_sub_cancel]
    · show x.F - 8#64 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine piece_call hcpy hx.pieces hx.geo (n := q) (by omega) h1.mem hpc1 hret1 hdi1 hsi1 hdx1 hrsp1 h1.df
    fun st2 hpc2 hrsp2 hsv hdf2 hC2 _ _ ↦ ?_
  have hsv' : ∀ r ∈ [L.rem, L.pc, L.dst, L.src, L.by_] ++ L.rowRegs, reg st2.data r = reg st1.data r := fun r hr ↦
    hsv r (w2 r hr)
  have hr2 := h1.regs.trans fun r hr ↦ hsv' r (List.mem_append_right _ hr)
  have e2pc := (hsv' L.pc (by simp)).trans h1.pc
  have e2by := (hsv' L.by_ (by simp)).trans h1.by_
  have e2rem := (hsv' L.rem (by simp)).trans h1.rem
  have e2dst := (hsv' L.dst (by simp)).trans h1.dst
  have e2src := (hsv' L.src (by simp)).trans h1.src
  obtain ⟨hwf2, hm2⟩ := hx.toFOk.env (n := q + 1) (by omega) hC2 hrsp2 0
  have hstS : L.stS.eval (frE x.F st2.data 0) = BitVec.ofNat 64 (8 * x.RS) := by
    unfold GatherSite.stS
    cases ho : L.st with
    | inl r => exact hr2.st r ho
    | inr o => exact (hx.reads C hq hC2 (by simp [GatherSite.reads, ho]) 0).trans (hx.eSt o ho)
  have hrowC : L.rowC.eval (frE x.F st2.data 0) = decide (q + 1 < x.R) := by
    refine (ule_eval (E := frE x.F st2.data 0) (a := .reg L.pc) (b := .reg L.rem) (m := x.pc)
      (n := (x.R - (q + 1)) * x.pc) (by omega) (by omega) e2pc e2rem).trans ?_
    refine decide_eq_decide.mpr ⟨fun hl ↦ Nat.lt_of_not_le fun hc ↦ ?_, fun hl ↦ Nat.le_mul_of_pos_left _ (by omega)⟩
    rw [show x.R - (q + 1) = 0 by omega, Nat.zero_mul] at hl
    omega
  refine walk_cases hp C.wR hwf2 (fun lf hlf ↦ ?_) hpc2 hm2 fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp C.okR lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at this
    rcases this.2 with h' | h' <;> rw [h'.2] <;> trivial
  have hok := List.all_eq_true.mp C.okR lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at hok
  obtain ⟨hmem, k1, k2, k3, k4, k5, k6, k7⟩ := hok
  have hd : st'.data.dmem = st2.data.dmem := hm'.dmem_eq_ro hwf2 hmem
  have hr' := hr2.trans (d' := st'.data) fun r hr ↦ hm'.regs r _ (k6 r hr)
  have hrsp' : reg st'.data .rsp = x.F := by
    refine (hm'.regs _ _ k1).trans ?_
    show x.F - 8#64 + BitVec.ofNat 64 8 = _
    rw [BitVec.sub_add_cancel]
  rcases Bool.or_eq_true _ _ |>.mp k7 with k7 | k7 <;> simp only [Bool.and_eq_true, beq_iff_eq] at k7
  · rw [k7.1] at hc'
    rw [k7.2] at hpc'
    have hl : q + 1 < x.R := of_decide_eq_true (hrowC.symm.trans hc'.1)
    refine .inl ⟨hpc', ⟨hl, hrsp', hr', fun _ ↦ (hm'.regs _ _ k3).trans e2pc, (hm'.regs _ _ k2).trans e2rem, ?_, ?_,
      hm'.df.trans hdf2, by rw [hd]; exact hC2⟩⟩
    · rw [show reg st'.data L.dst = _ from hm'.regs _ _ k4, ev_add]
      show reg st2.data L.by_ + reg st2.data L.dst = _
      rw [BitVec.add_comm, e2dst, e2by, hx.dstE q hq, hx.dstE (q + 1) hl, NativeRustcX64.Sym.addr_add, ← Nat.mul_add,
        ← Nat.succ_mul]
    · rw [show reg st'.data L.src = _ from hm'.regs _ _ k5, ev_add, hstS]
      show _ + reg st2.data L.src = _
      rw [BitVec.add_comm, e2src, hx.srcE q hq, hx.srcE (q + 1) hl, NativeRustcX64.Sym.addr_add, ← Nat.mul_add,
        ← Nat.succ_mul]
  · rw [k7.1] at hc'
    rw [k7.2] at hpc'
    have hl : ¬ q + 1 < x.R := of_decide_eq_false (hrowC.symm.trans hc'.1)
    refine .inr ⟨hpc', hrsp', hr'.keep, hm'.df.trans hdf2, ?_⟩
    rw [hd, show x.R = q + 1 by omega]
    exact hC2

/-- **A gather's loop**, from row `q`'s head to the exit. -/
theorem gather_rows (hcpy : MemcpySpec x.Sc) : ∀ (n q : Nat) (st : MachineState), x.R - q ≤ n → GRow L x q st.data →
    st.pc = Host.addrOf (k + L.head) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.exit) ∧ GFin L x st'.data) st
  | 0, _, _, hn, h, _ => absurd h.lt (by omega)
  | n + 1, q, _, hn, h, hpc => (gather_row hp C hx hcpy h hpc).bind fun st' h' ↦
    h'.elim (fun h' ↦ gather_rows hcpy n (q + 1) st' (by omega) h'.2 h'.1) fun h' ↦ .done _ h'

/-- **A gather's loop** from the first row's head to the exit, every row copied. -/
theorem gather_loop (hcpy : MemcpySpec x.Sc) {st : MachineState} (h : GRow L x 0 st.data)
    (hpc : st.pc = Host.addrOf (k + L.head)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.exit) ∧ GFin L x st'.data) st :=
  gather_rows hp C hx hcpy x.R 0 st (Nat.sub_le _ _) h hpc

end

end

end ProverX64V3Clmul.Ntt.Gathered
