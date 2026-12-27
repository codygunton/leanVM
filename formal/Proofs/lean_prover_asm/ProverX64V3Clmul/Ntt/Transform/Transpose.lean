module

public import ProverX64V3Clmul.Ntt.Transform.TransposeArith
import all ProverX64V3Clmul.Ntt.Transform.TransposeWalks
import ProverAsm.Heavy

/-!
# `transform`: the transpose's setup, from `.L…_36` (`c196r`) to its call of `__tls_get_addr`

`Pre.s196`: from `c196r`, with rows of at most `4096` words, the machine reaches directive 290, the call of
`__tls_get_addr@PLT`, before it runs (`Call.AtTlsT`). RDI is the address of `IN_TASK`'s `tls_index`, RSP is as in the
body, R14 is the task count, and the frame holds the closure (`Tlm`). The facts at `c196r` hold, so the direction flag
is clear and memory is the entry's but in the frame. Every other leaf of the walks is refuted:

| stop | assert | why it does not fire |
| --- | --- | --- |
| 1579 | the window's rows are `2^log_d` | the plan does not read the lanes (`Pre.rows_full`) |
| 1554 | the window holds `num_ntts << (log_d - start)` words | the window's length is in R8 (`c196r`) |
| 1584 | `n_lanes ≠ 0` | `TransformPre` |
| 1589 | `n_lanes ≤ num_ntts` | `TransformPre` |
| 1596 | the message's length is `n_lanes << (log_d - start)` | `TransformPre` |
| 1601 | `num_ntts ≤ 4096` | the step's hypothesis, which `TransformPre` does not give |
| 1608 | a tile's rows divide the rows | both are powers of two (`tile_pow`) |

The call also needs the 16 bytes of the `tls_index` at `addrOf inTaskTlsIndexLabel`, mapped and not wrapping around.
`TransformPre` does not say it. `TransformPreOnce` does, and `Call.Entry.of_pre` (`WholePre.lean`) gives it to the call.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-! ## The state at the call -/

section
variable [Kraken.Labels]

/-- **The facts at the transpose's call**: those at `c196r`, and the closure's values. -/
structure Call.P290 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  plan : c.P196r g d
  tlm : Tlm g c.a.numNtts c.a.nLanes (c.a.N - c.a.start) c.a.msg.length c.a.w c.a.msgPtr

/-- **The numbers of the setup** at a call, a tile of `2^a` rows. -/
abbrev Call.SetupAt (c : Call) (E : Env) (a : Nat) : Prop :=
  Setup E c.a.N c.a.start c.a.numNtts c.a.nLanes c.a.msg.length a c.a.w c.a.msgPtr

end

section
variable [Host] {k : Nat} {c : Call}

/-- **The machine at the transpose's call of `__tls_get_addr@PLT`**, which it has not run: at directive 290 (`At2`) with
the facts `P290`, RDI the address of `IN_TASK`'s `tls_index`, and RSP the frame's, `616` bytes below the entry's. -/
def Call.AtTlsT (c : Call) (k : Nat) (g : Nat → BitVec 64) (s : MachineState) : Prop :=
  At2 k c.m0 fsz c.Out (fun _ _ => False) c290 c.P290 g s ∧ reg s.data .rdi = addrOf inTaskTlsIndexLabel ∧
    rspOf s.data = rspOf c.m0 - BitVec.ofNat 64 616

/-- At `c290` with the facts `P290`, RDI and RSP are the call's. -/
theorem Call.atTlsT_of {g : Nat → BitVec 64} {s : MachineState}
    (hB : At2 k c.m0 fsz c.Out (fun _ _ => False) c290 c.P290 g s) : c.AtTlsT k g s := by
  refine ⟨hB, hB.m.regs .rdi _ c290_regs.2, ?_⟩
  have hr : rspOf s.data = (c290.envAt k g s.data).base 0 + BitVec.ofInt 64 8 := hB.m.regs .rsp _ c290_regs.1
  have hb : (c290.envAt k g s.data).base 0 = g 17 :=
    Env.base_eq (regions_at (A := c290) (r := 0) (j := 17) (n := fsz + 8) rfl)
  have h17 : g 17 + 624#64 = rspOf c.m0 := hB.fixed.base
  rw [hr, hb, ← h17]
  change g 17 + 8#64 = g 17 + 624#64 - 616#64
  bv_omega

/-! ## What the setup reads -/

/-- The window's rows are the domain's when the plan does not read the lanes. -/
theorem Pre.rows_full (h : Pre c) (hrl : ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start) :
    c.a.windowRows = 2 ^ c.a.N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, hrows, -⟩ := h.pre
  exact hrows.elim id fun hr => absurd ((rebuildsFromLanes_iff _ _ _ _).1 hr.2).1 hrl

/-- A row has at least the message's lanes. -/
theorem Pre.lanes_le (h : Pre c) : c.a.nLanes ≤ c.a.numNtts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnlN, -⟩ := h.pre
  exact hnlN

/-- **The source's words at a cut of the plan** (region `3`, R8's 32 bytes): as at the entry. -/
theorem Pre.src_load (h : Pre c) {A : Cut2} (hAl : BaseLike A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st)
    (hF : c.Fr0 st.data) {o v : Nat} (ho : o + 8 ≤ 32) (hw : UsizeAt c.m0.dmem (off c.a.src o) v) :
    (A.envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v := by
  have hb3 : (A.envAt k g st.data).regions[3]? = some (reg c.m0 .r8, 32) :=
    (regions_at (A := A) (r := 3) (j := Reg64.r8.idx) (n := 32) (by rw [hAl.rs]; rfl)).trans
      (congrArg (fun x => some (x, 32)) (hA.fixed.regs .r8))
  obtain ⟨_, _, -, -, -, -, -, -, hr8, -⟩ := h.args
  obtain ⟨hall, hpw⟩ := h.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, -, aFS, -⟩, -⟩ := hpw
  obtain ⟨-, -, -, ⟨hnS, -⟩, -⟩ := hall
  have hw' : UsizeAt c.m0.dmem (reg c.m0 .r8 + BitVec.ofNat 64 o) v := by
    rw [hr8]
    exact hw
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb3 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame_same hF aFS hnS (by omega)

/-- The ghosts `56` to `61` set, at a cut whose facts name none of them. -/
theorem Call.upd6 {A : Cut2} (hAl : BaseLike A) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ {g g' : Nat → BitVec 64} {d : MachineData}, (∀ j < 44, g' j = g j) → P g d → P g' d)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st)
    (hS : stFree (some 56) A.S = true ∧ stFree (some 57) A.S = true ∧ stFree (some 58) A.S = true ∧
      stFree (some 59) A.S = true ∧ stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true)
    (x0 x1 x2 x3 x4 x5 : BitVec 64) :
    ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) A P g' st ∧ g' 56 = x0 ∧ g' 57 = x1 ∧ g' 58 = x2 ∧ g' 59 = x3 ∧
      g' 60 = x4 ∧ g' 61 = x5 := by
  obtain ⟨f0, f1, f2, f3, f4, f5⟩ := hS
  have h0 := Call.upd (c := c) (P := P) (j := 56) (x := x0) hAl hP hA (by decide) f0
  have h1 := Call.upd (c := c) (P := P) (j := 57) (x := x1) hAl hP h0 (by decide) f1
  have h2 := Call.upd (c := c) (P := P) (j := 58) (x := x2) hAl hP h1 (by decide) f2
  have h3 := Call.upd (c := c) (P := P) (j := 59) (x := x3) hAl hP h2 (by decide) f3
  have h4 := Call.upd (c := c) (P := P) (j := 60) (x := x4) hAl hP h3 (by decide) f4
  have h5 := Call.upd (c := c) (P := P) (j := 61) (x := x5) hAl hP h4 (by decide) f5
  refine ⟨_, h5, ?_, ?_, ?_, ?_, ?_, setG_eq⟩
  · rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide),
      setG_eq]
  · rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_eq]

omit [Host] in
/-- `c196r` is a cut of the plan. -/
theorem c196r_like : BaseLike c196r := ⟨rfl, rfl, rfl, rfl⟩

/-- **The setup's numbers at `c196r`**, for rows of at most `4096` words: the divisions' ghosts can be their results. -/
theorem Pre.setup (hp : Pre c) (hn4 : c.a.numNtts ≤ 4096) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g st) :
    ∃ g' a, At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g' st ∧
      c.SetupAt (c196r.envAt k g' st.data) a := by
  obtain ⟨_, _, -, -, hwin, hrcx, hsN, hN63, -, -, h8, h16, h24, hlen, hnl0, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hfull := hp.rows_full hA.p.1.1.2
  obtain ⟨a, htile, ham, hchunk⟩ := tile_pow (m := c.a.N - c.a.start) hn0 hn4
  obtain ⟨g1, hA1, e56, e57, e58, e59, e60, e61⟩ := Call.upd6 (c := c) (P := c.P196r) c196r_like P196r_low hA c196r_free
    ((BinOp.apply .merge .W16 (BitVec.ofNat 64 (c.a.nLanes * 2 ^ (c.a.N - c.a.start)))
      (BitVec.ofNat 64 4096)).replaceLow (BitVec.ofNat 16 (4096 / c.a.numNtts)))
    ((BitVec.ofNat 64 0).replaceLow (BitVec.ofNat 16 (4096 % c.a.numNtts)))
    (BitVec.ofNat 64 (2 ^ (c.a.N - c.a.start) / 2 ^ a)) (BitVec.ofNat 64 0)
    (BitVec.ofNat 64 (2 ^ (c.a.N - c.a.start) / 2 ^ a)) (BitVec.ofNat 64 0)
  have hF : c.Fr0 st.data := hA1.p.1.1.1.1.1.1.1.2.1
  have h0 : UsizeAt c.m0.dmem (off c.a.win 0) c.a.w.toNat := by
    rw [show off c.a.win 0 = c.a.win from BitVec.add_zero _]
    exact hwin.1
  have l0 := hp.win_load c196r_like hA1 hF (o := 0) (by decide) h0
  have s8 := hp.src_load c196r_like hA1 hF (o := 8) (by decide) h8
  exact ⟨g1, a, hA1,
    { sN := hsN, N63 := hN63, n0 := hn0, n4 := hn4, nl0 := hnl0, nln := hp.lanes_le, lenE := hlen, lenlt := h16.1
      win := hfull ▸ hwin.2.1.1
      tile := htile, aN := ham, chunk := hchunk
      v2 := ofNat_of_toNat ((congrArg BitVec.toNat (hA1.fixed.regs .rcx)).trans hrcx)
      v21 := ofNat_of_toNat hA1.p.1.1.1.1.1.1.1.2.2.2.1
      v28 := ofNat_of_toNat (hA1.p.1.2.trans hfull)
      v39 := ofNat_of_toNat (hA1.p.2.trans (congrArg (· * c.a.numNtts) hfull))
      w0 := l0.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      w16 := hp.win_load c196r_like hA1 hF (o := 16) (by decide) hwin.2.2.1
      s8 := s8.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
      s16 := hp.src_load c196r_like hA1 hF (o := 16) (by decide) h16
      s24 := hp.src_load c196r_like hA1 hF (o := 24) (by decide) h24
      v56 := e56, v57 := e57, v58 := e58, v59 := e59, v60 := e60, v61 := e61 }⟩

/-! ## `c196r` to the first division's return -/

/-- **From `c196r` to 234**, past the division 233: the six asserts on the way hold. -/
theorem Call.s196_234 (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g st) {a : Nat}
    (h : c.SetupAt (c196r.envAt k g st.data) a) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 234) ∧
      Match (c196r.envAt k g st.data) (afterDiv 56 57 w196.S6) s.data) st := by
  have hslice := h.slice_le
  have hn0 := h.n0
  have hn4 := h.n4
  have hnl0 := h.nl0
  have hnln := h.nln
  have hlenE := h.lenE
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w196
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
      fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 1579, the window's rows are `2^log_d`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, h.v28, h.v21, h.a_dom, cmp_eq_nat, toNat_small h.dom_lt, Bool.not_eq_true',
      decide_eq_false_iff_not] at h0
    exact h0 trivial
  · -- 1554, the window's slice of `num_ntts << (log_d - start)` words: at most the window's
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, h.w16, h.v39, h.v21, h.v2, h.a_sub, h.a_and, h.a_nm, cmp_ult, cmp_eq_nat,
      toNat_small h.slice_lt, toNat_small h.win, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    omega
  · -- 1584, `n_lanes ≠ 0`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, h.s24, ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq_nat,
      toNat_small (Nat.lt_of_le_of_lt h.nln h.num_lt), toNat_small (show 0 < 2 ^ 64 by decide),
      decide_eq_true_eq] at h0
    omega
  · -- 1589, `n_lanes ≤ num_ntts`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, h.s24, h.w16, cmp_ult, toNat_small (Nat.lt_of_le_of_lt h.nln h.num_lt),
      toNat_small h.num_lt, decide_eq_true_eq] at h0
    omega
  · -- 1596, the message's length `n_lanes << (log_d - start)`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, h.s24, h.s16, h.v21, h.v2, h.a_sub, h.a_and, h.a_lm, cmp_eq_nat,
      toNat_small h.lenlt, toNat_small h.lanes_lt, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact h0 hlenE
  · -- 1601, `num_ntts ≤ 4096`
    exfalso
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, h.w16, cmp_ult, toNat_small h.num_lt, toNat_small (show 4097 < 2 ^ 64 by decide),
      Bool.not_eq_true', decide_eq_false_iff_not] at h0
    omega
  · -- 233, `divw %di`: `4096 / num_ntts`
    obtain ⟨rax, rdx, rdi⟩ := w196_regs
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 233) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BinOp.apply .merge .W16
        (BitVec.ofNat 64 (c.a.nLanes * 2 ^ (c.a.N - c.a.start))) (BitVec.ofNat 64 4096) :=
      (hm.regs .rax _ rax).trans (by simp only [Sym.eval, h.m_eval, h.s24, h.a_lm])
    have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ rdx
    have hrdi : d.regs.get64 .rdi = BitVec.ofNat 64 c.a.numNtts := (hm.regs .rdi _ rdi).trans h.w16
    have hlow : (low .W16 (BitVec.ofNat 64 c.a.numNtts)).toNat = c.a.numNtts := by
      rw [toNat_low, toNat_small h.num_lt, show Width.W16.bits = 16 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    refine step_divw (k := k + 233) (r := .rdi) (i := 56) (j := 57) (placed_infix hk code_div196.1) hm ?_ ?_ ?_ ?_
    · rw [hrdi]
      intro hz
      have h0 : (low .W16 (BitVec.ofNat 64 c.a.numNtts)).toNat = 0 := (congrArg BitVec.toNat hz).trans rfl
      omega
    · rw [hrax, hrdx, hrdi, merge_div, hlow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
    · rw [hrax, hrdx, hrdi, merge_div, hlow]
      exact h.v56
    · rw [hrax, hrdx, hrdi, merge_div, hlow]
      exact h.v57

/-! ## 234 to the call -/

/-- **An edge into `c290`** from a state after the last division, `q` and `r` its quotient and remainder. -/
theorem Pre.at290 (hp : Pre c) {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g st) {a : Nat}
    (h : c.SetupAt (c196r.envAt k g st.data) a) {S : SState} (hm : Match (c196r.envAt k g st.data) S s.data)
    (hpc : s.pc = Host.addrOf (k + c290.i)) (hok : edgeOk2 (σ290 S) c196r c290 7 S limF = true) {q r : Sym}
    (hσ : σ290 S = σ290v (r14S q r)) (hq : q.eval (c196r.envAt k g st.data) =
      BitVec.ofNat 64 (2 ^ (c.a.N - c.a.start) / 2 ^ a))
    (hr : r.eval (c196r.envAt k g st.data) = BitVec.ofNat 64 0) : ∃ g', c.AtTlsT k g' s := by
  have hlk : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39], (σ290 S).lookup j = none := by
    rw [hσ]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
  have hg : ∀ j, gOf (σ290 S) (c196r.envAt k g st.data) j =
      (sv (σ290v (r14S q r)) j).eval (c196r.envAt k g st.data) := fun j =>
    congrArg (fun σ => gOf σ (c196r.envAt k g st.data) j) hσ
  exact ⟨_, Call.atTlsT_of (hp.edge (A := c196r) (B := c290) (P := c.P196r) (P' := c.P290) (σ := σ290 S) c196r_like
    ⟨rfl, rfl, rfl, rfl⟩ hA hA.p.1.1.1.1.1.1.1.1 hA.p.1.1.1.1.1.1.1.2.1 hm hpc hok (by rw [hσ]; rfl) fun hd hf =>
      ⟨P196r_of hA.p hd hf fun j hj => gOf_none (hlk j hj) _, h.tlm (r14_eval hq hr) hg⟩)⟩

/-- **From 234 to the call at 290**: the assert 1608 holds, and the task count is the output's words by a tile's. -/
theorem Pre.s234_290 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st s : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g st) {a : Nat}
    (h : c.SetupAt (c196r.envAt k g st.data) a) (hpc : s.pc = Host.addrOf (k + 234))
    (hm : Match (c196r.envAt k g st.data) (afterDiv 56 57 w196.S6) s.data) :
    Eventually (step1 Host.exe) (fun s => ∃ g', c.AtTlsT k g' s) s := by
  have hD0 := h.tile0
  have hD32 : 2 ^ a * c.a.numNtts < 2 ^ 32 := Nat.lt_of_le_of_lt h.chunk (by decide)
  have hD64 : 2 ^ a * c.a.numNtts < 2 ^ 64 := Nat.lt_of_le_of_lt h.chunk (by decide)
  obtain ⟨rax1, rdx1, r101, rax2, rdx2, r102⟩ := w234_regs
  refine walk_then (cuts := cuts) (jt := jt) hk w234 hA.wf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun _ ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- 1608, a tile's rows divide the rows: both are powers of two
    exfalso
    obtain ⟨h0, -⟩ := hc
    have ha0 : 1 ≤ 2 ^ Nat.log2 (4096 / c.a.numNtts) := Nat.two_pow_pos _
    have hm0 : 1 ≤ 2 ^ (c.a.N - c.a.start) := Nat.two_pow_pos _
    have hmin := h.tile_min
    simp only [SBool.eval, Sym.eval, h.v21, h.v2, h.a_sub, h.a_and, h.a_rows, h.a_pp, cmp_ult, cmp_eq_nat,
      toNat_small h.pp_lt, toNat_small h.rows_lt, add_m1 hm0, add_m1 ha0, Bool.not_eq_true',
      decide_eq_false_iff_not] at h0
    have hite : (if decide (2 ^ (c.a.N - c.a.start) < 2 ^ Nat.log2 (4096 / c.a.numNtts)) = true then
        BitVec.ofNat 64 (2 ^ (c.a.N - c.a.start) - 1)
        else BitVec.ofNat 64 (2 ^ Nat.log2 (4096 / c.a.numNtts) - 1)) = BitVec.ofNat 64 (2 ^ a - 1) := by
      by_cases hlt : 2 ^ (c.a.N - c.a.start) < 2 ^ Nat.log2 (4096 / c.a.numNtts)
      · rw [ite_eq_left (decide_eq_true hlt), ← hmin, Nat.min_eq_right (Nat.le_of_lt hlt)]
      · rw [ite_eq_right (mt of_decide_eq_true hlt), ← hmin, Nat.min_eq_left (Nat.le_of_not_lt hlt)]
    rw [hite] at h0
    have hz : (BinOp.apply .and .W64 (BitVec.ofNat 64 (2 ^ a - 1))
        (BitVec.ofNat 64 (2 ^ (c.a.N - c.a.start)))).toNat = 0 := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [toNat_small (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h.tile_lt), toNat_small h.rows_lt, pred_and_pow h.aN]
    exact h0 hz
  · -- 278, `divl %r10d`: the dividend and the divisor are below `2^32`
    obtain ⟨h0, -⟩ := hc
    change SBool.eval (c196r.envAt k g st.data) (.cmp .eq .W64 (.bin .shr .W64
      (.bin .or .W64 (.bin .shl .W64 (.load 1 16 8) mS) (.bin .mul .W64 tileS (.load 1 16 8))) (.lit 32)) (.lit 0)) =
        true at h0
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
        ((Sym.bin .shl .W64 (.load 1 16 8) mS).eval (c196r.envAt k g st.data))
        ((Sym.bin .mul .W64 tileS (.load 1 16 8)).eval (c196r.envAt k g st.data))) (BitVec.ofNat 64 32))
        (BitVec.ofNat 64 0) = true := h0
    rw [h.words_eval, h.chunk_eval, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero h.slice_lt hD64,
      decide_eq_true_eq] at h1
    have hR32 := h1.1
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 278) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (c.a.numNtts * 2 ^ (c.a.N - c.a.start)) := by
      have ht : d.regs.get64 .rax = UnOp.apply .trunc .W32
          ((Sym.bin .shl .W64 (.load 1 16 8) mS).eval (c196r.envAt k g st.data)) := hm.regs .rax _ rax1
      rw [ht, h.words_eval, ProverAsm.Commit.X64.Absorb.trunc32_apply hR32]
    have hr10 : d.regs.get64 .r10 = BitVec.ofNat 64 (2 ^ a * c.a.numNtts) := (hm.regs .r10 _ r101).trans h.chunk_eval
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx1
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat hR32 hD32
    have hq32 : 2 ^ (c.a.N - c.a.start) / 2 ^ a < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_mul_of_pos_left _ h.n0)) hR32
    refine Eventually.bind (step_div (Or.inl rfl) (r := .r10) (i := 58) (j := 59)
      (placed_infix hk code_div196.2.1) hm (by rw [hrdx]; rfl)
      (by rw [hr10]; exact ProverAsm.Commit.X64.Absorb.low32_ne hD32 hD0)
      (by rw [hrax, hr10, hq, h.quot]; exact h.v58) (by rw [hrax, hr10, hr, h.rem]; exact h.v59))
      fun _ ⟨hps, hms⟩ => ?_
    exact walk_then hk w279 hA.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => .done _ (hp.at290 hA h hm' hpc' w279_0 σ290_vals.1
        (by
          change UnOp.apply .trunc .W32 ((c196r.envAt k g st.data).vars 58) = _
          rw [h.v58, ProverAsm.Commit.X64.Absorb.trunc32_apply hq32]) h.v59), trivial⟩
  · -- 272, `divq %r10`
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 272) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (c.a.numNtts * 2 ^ (c.a.N - c.a.start)) :=
      (hm.regs .rax _ rax2).trans h.words_eval
    have hr10 : d.regs.get64 .r10 = BitVec.ofNat 64 (2 ^ a * c.a.numNtts) := (hm.regs .r10 _ r102).trans h.chunk_eval
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx2
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Absorb.div64_apply _ _ h.slice_lt hD64
    refine Eventually.bind (step_div (Or.inr rfl) (r := .r10) (i := 60) (j := 61)
      (placed_infix hk code_div196.2.2) hm (by rw [hrdx]; rfl)
      (by rw [hr10]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hD64 hD0)
      (by rw [hrax, hr10, hq, h.quot]; exact h.v60) (by rw [hrax, hr10, hr, h.rem]; exact h.v61))
      fun _ ⟨hps, hms⟩ => ?_
    exact walk_then hk w273 hA.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => .done _ (hp.at290 hA h hm' hpc' w273_0 σ290_vals.2 h.v60 h.v61), trivial⟩

/-- **From `c196r` to the transpose's call of `__tls_get_addr@PLT`** at directive 290, which has not run, for rows of at
most `4096` words. Every stop on the way is refuted (the module's table). The call itself needs `IN_TASK`'s `tls_index`
at RDI mapped and not wrapping around, which this theorem does not give. -/
theorem Pre.s196 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hn4 : c.a.numNtts ≤ 4096)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', c.AtTlsT k g' s) st := by
  obtain ⟨g1, a, hA1, h⟩ := hp.setup hn4 hA
  exact (Call.s196_234 hk hA1 h).bind fun _ hs => hp.s234_290 hk hA1 h hs.1 hs.2

end

end

#guard_axioms Call.atTlsT_of
#guard_axioms Pre.setup
#guard_axioms Call.s196_234
#guard_axioms Pre.at290
#guard_axioms Pre.s234_290
#guard_axioms Pre.s196

end ProverX64V3Clmul.Ntt.Transform
