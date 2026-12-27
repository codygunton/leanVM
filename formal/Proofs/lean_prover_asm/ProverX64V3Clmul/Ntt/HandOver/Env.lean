module

public import ProverX64V3Clmul.Ntt.HandOver.Site
public import ProverX64V3Clmul.Pool.Basic

/-!
# `hand_over`'s task loop: the walks' environments

- `headEnv k d`: the head's, at the machine `d`: the frame (`F`, `fsz` bytes) and the job's words
  the loop reads (the environment's two words, the view, the captures' word, the captures,
  `first_row`, `log_rows`, the sink's `call` slot), read only; the division's quotient and remainder
  its variables `0` and `1`; the return address the sink's call's (`ret`);
- `retEnv d`: after the sink's call, the frame; `stEnv k d`: at the panic's site, the frame.

`Words`: the job's words that the loop reads, the part of `Inv` that does not speak of the sink's job.

`Head`: the machine at the loop's head for task `t`. `headEnv_wf`, `match_head`: the head's machine
is `headS`'s; `head_loads`: the values of the job's words.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

@[expose] public section

namespace Ctx

variable (x : Ctx)

/-- The sink's vtable's `call` slot. -/
def vtSlot : BitVec 64 := x.s.vtable + BitVec.ofNat 64 vtableCall

/-- The head's regions. -/
def regionsH : List (BitVec 64 × Nat) :=
  [(x.F, x.L.fsz), (x.e, 16), (x.view, 24), (x.clp, 8), (x.hs, 32), (x.pf, 8), (x.pl, 1), (x.vtSlot, 8)]

/-- The division's quotient and remainder. -/
def divVars (i : Nat) : BitVec 64 :=
  if i = 0 then BitVec.ofNat 64 (x.len / x.chunk) else BitVec.ofNat 64 (x.len % x.chunk)

/-- The head's environment at `d`. -/
def headEnv [Host] (k : Nat) (d : MachineData) : Env :=
  { Env.ofMachine d x.regionsH x.divVars (Host.addrOf (k + x.L.ret)).toBitVec with
    roRegions := [1, 2, 3, 4, 5, 6, 7] }

/-- After the sink's call. -/
def retEnv (d : MachineData) : Env := Env.ofMachine d [(x.F, x.L.fsz)]

/-- At the panic's site. -/
def stEnv [Host] (k : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(x.F, x.L.fsz)] (fun _ ↦ 0) (Host.addrOf (k + x.L.panicRet)).toBitVec

/-- The frame's bytes from `F + 8` as at the start (`mf`). -/
def FrameAt (d : DataMem) : Prop :=
  ∀ i, 8 ≤ i → i < x.L.fsz → d.get? (x.F + BitVec.ofNat 64 i) = x.mf.get? (x.F + BitVec.ofNat 64 i)

/-- The registers the loop keeps, as at the start (`r0`). -/
def Saved3 (d : MachineData) : Prop := ∀ r ∈ [Reg64.rbp, .r12, .r13], reg d r = x.r0 r

end Ctx

/-- **The loop's head**, task `t`, the calls so far leaving `G` unstated and the runtime at `σ`. -/
structure Head [Kraken.Labels] (x : Ctx) (G : BitVec 64 → Prop) (σ : RtState) (t : Nat) (d : MachineData) :
    Prop where
  lo : x.c.start ≤ t
  hi : t < x.c.stop
  rc : reg d x.L.cR = BitVec.ofNat 64 t
  rb : reg d x.L.bR = BitVec.ofNat 64 x.c.stop
  re : reg d x.L.eR = x.e
  rsp : reg d .rsp = x.F + 8#64
  saved : x.Saved3 d
  frame : x.FrameAt d.dmem
  keep : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p
  wr : SameOutside x.m0.dmem d.dmem x.Wr
  acc : Acc x.rt x.Stk x.σ0 x.T x.lines x.lines x.m0 x.j x.J x.H G σ d.dmem (x.E t)
  df : d.df = false

/-! ## Words -/

theorem load_usize [Kraken.Labels] {env : Env} {r o n : Nat}
    (h : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 o) n) : env.load r o 8 = BitVec.ofNat 64 n := by
  rw [NativeRustcProverX64.Transcript.load_word h.2]
  rfl

theorem add_ofNat_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a

theorem ofNat_toNat' (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem load_byte [Kraken.Labels] {env : Env} {r : Nat} {v : Nat}
    (h : BytesAt env.mem0 (env.base r) [UInt8.ofNat v]) (hv : v < 256) : env.load r 0 1 = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  have h0 : env.mem0.get? (env.base r) = some (UInt8.ofNat v) := by
    have := h 0 (by simp)
    rwa [add_ofNat_zero] at this
  have hw : wordOf env.mem0 (env.base r + BitVec.ofNat 64 0) 1 = v := by
    simp only [wordOf, List.range_one, List.map_singleton, List.sum_singleton, add_ofNat_zero, h0,
      Option.getD_some, Nat.pow_zero, Nat.mul_one]
    rw [UInt8.toNat_ofNat']
    omega
  rw [hw]

/-- Two intervals of positive length with no common byte are apart. -/
theorem apart_of_ne {a b : BitVec 64} {n m : Nat} (ha : a.toNat + n ≤ 2 ^ 64)
    (hn : 0 < n) (hm : 0 < m) (h : ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat := by
  by_contra hc
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) 0 hm ?_
    rw [add_ofNat_zero]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hn (a.toNat - b.toNat) (by omega) ?_
    rw [add_ofNat_zero]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

namespace HoArgs

variable {x : HoArgs} {d d' : DataMem}

/-- **The job's words that the loop reads**: the environment, the sink's captures, the first row, the block's log and
the sink's `call` slot. This is the part of `Inv` that does not speak of the sink's job. -/
def Words (x : HoArgs) (d : DataMem) : Prop :=
  ChunksEnvAt d x.env x.e x.clp x.hs x.view x.w (x.numNtts * 2 ^ x.lr) (x.held * x.numNtts) ∧
    WordsAt d x.hs [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat), (24, x.pl.toNat)] ∧
    UsizeAt d x.pf x.firstRow ∧ BytesAt d x.pl [UInt8.ofNat x.lr] ∧ VtableSlotAt d x.s.vtable vtableCall x.s.entry

theorem Inv.words (h : x.Inv d) : x.Words d := by
  obtain ⟨h1, h2, h3, h4, -, h5, -, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The words move to memory that agrees on the job's regions. -/
theorem Words.of_agree (h : x.Words d) (hag : ∀ p, InRegions x.rs p → d'.get? p = d.get? p) : x.Words d' := by
  have hR : ∀ r ∈ x.rs, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ hag _ ⟨r, hr, inRange_add' hi⟩
  have U : ∀ {r : BitVec 64 × Nat} {o n : Nat}, r ∈ x.rs → o + 8 ≤ r.2 → UsizeAt d (r.1 + BitVec.ofNat 64 o) n →
      UsizeAt d' (r.1 + BitVec.ofNat 64 o) n :=
    fun hr ho hu ↦ usize_of_agree hu fun i hi ↦ by rw [Sym.addr_add]; exact hR _ hr _ (by omega)
  have U0 : ∀ {r : BitVec 64 × Nat} {n : Nat}, r ∈ x.rs → 8 ≤ r.2 → UsizeAt d r.1 n → UsizeAt d' r.1 n :=
    fun hr ho hu ↦ usize_of_agree hu fun i hi ↦ hR _ hr _ (by omega)
  obtain ⟨⟨he, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, hvt⟩ := h
  refine ⟨⟨U0 (r := (x.env, 8)) (by simp [HoArgs.rs]) le_rfl he, U0 (r := (x.e, 16)) (by simp [HoArgs.rs])
      (by simp) he0, U (r := (x.e, 16)) (by simp [HoArgs.rs]) le_rfl he8,
      U0 (r := (x.clp, 8)) (by simp [HoArgs.rs]) le_rfl hc, U0 (r := (x.view, 24)) (by simp [HoArgs.rs])
      (by simp) hv0, U (r := (x.view, 24)) (by simp [HoArgs.rs]) (by simp) hv8,
      U (r := (x.view, 24)) (by simp [HoArgs.rs]) le_rfl hv16⟩, fun q hq ↦ ?_,
    U0 (r := (x.pf, 8)) (by simp [HoArgs.rs]) le_rfl hpf, fun i hi ↦ ?_,
    ⟨hvt.1.of_agree fun i hi ↦ hR (x.s.vtable + BitVec.ofNat 64 vtableCall, 8) (by simp [HoArgs.rs]) i hi, hvt.2⟩⟩
  · have h32 : q.1 + 8 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp
    exact U (r := (x.hs, 32)) (by simp [HoArgs.rs]) h32 (hw q hq)
  · rw [hR (x.pl, 1) (by simp [HoArgs.rs]) i hi]
    exact hpl i hi

end HoArgs

theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of_forall fun b hb ↦ h b (List.mem_cons_of_mem _ hb)⟩

theorem regionsH_tail {x : Ctx} : ∀ q ∈ x.regionsH.tail, q ∈ x.rs.tail ∧ 0 < q.2 := by
  intro q hq
  simp only [Ctx.regionsH, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [HoArgs.rs, Ctx.vtSlot]

theorem regionsH_eq (x : Ctx) : x.regionsH = (x.F, x.L.fsz) :: x.regionsH.tail := rfl

section
variable [Host] (x : Ctx) {k : Nat} {d : MachineData}

/-- **The head's environment is well formed**: the frame and the job's regions are data memory that does not wrap
around, and the frame is off the regions that the loop reads. -/
theorem Ctx.headEnv_wfRo (h8 : 0 < x.L.fsz) (hfm : Mapped d.dmem x.F x.L.fsz) (hF : x.F.toNat + x.L.fsz ≤ 2 ^ 64)
    (hrm : ∀ q ∈ x.rs, Mapped d.dmem q.1 q.2) (hnw : ∀ q ∈ x.rs, NoWrap q.1 q.2)
    (hdis : ∀ i < x.L.fsz, ¬ InRegions x.rs.tail (x.F + BitVec.ofNat 64 i)) : (x.headEnv k d).WFRo := by
  refine Env.wf_of_ro (allOf_of_forall fun q hq ↦ ?_) ?_
  · change q ∈ x.regionsH at hq
    rw [regionsH_eq] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hfm, by unfold NoWrap; omega⟩
    · obtain ⟨hmem, -⟩ := regionsH_tail q hq
      exact ⟨hrm q (List.mem_of_mem_tail hmem), hnw q (List.mem_of_mem_tail hmem)⟩
  · intro r r' b b' n n' hr hne h1 h2
    change x.regionsH[r]? = some (b, n) at h1
    change x.regionsH[r']? = some (b', n') at h2
    have hl : x.regionsH.length = 8 := rfl
    have hr8 := (List.getElem?_eq_some_iff.mp h1).1
    change r ∉ [1, 2, 3, 4, 5, 6, 7] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain rfl : r = 0 := by omega
    obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 := ⟨r' - 1, by omega⟩
    rw [regionsH_eq, List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [regionsH_eq, List.getElem?_cons_succ] at h2
    obtain ⟨hmem, hpos⟩ := regionsH_tail _ (List.mem_of_getElem? h2)
    cases h1
    exact apart_of_ne hF (by omega) hpos fun i hi j hj he ↦
      hdis i hi ⟨(b', n'), hmem, he ▸ inRange_add' hj⟩

/-- **The job's words at the head.** -/
theorem Ctx.loads (hlr : x.lr ≤ 63) (hw : x.Words d.dmem) :
    (x.headEnv k d).load 1 0 8 = x.clp ∧ (x.headEnv k d).load 1 8 8 = x.view ∧
    (x.headEnv k d).load 2 0 8 = x.w ∧ (x.headEnv k d).load 2 8 8 = BitVec.ofNat 64 x.chunk ∧
    (x.headEnv k d).load 2 16 8 = BitVec.ofNat 64 x.len ∧ (x.headEnv k d).load 3 0 8 = x.hs ∧
    (x.headEnv k d).load 4 0 8 = x.s.data ∧ (x.headEnv k d).load 4 8 8 = x.s.vtable ∧
    (x.headEnv k d).load 4 16 8 = x.pf ∧ (x.headEnv k d).load 4 24 8 = x.pl ∧
    (x.headEnv k d).load 5 0 8 = BitVec.ofNat 64 x.firstRow ∧ (x.headEnv k d).load 6 0 1 = BitVec.ofNat 64 x.lr ∧
    (x.headEnv k d).load 7 0 8 = x.s.entry.toBitVec := by
  obtain ⟨⟨-, he0, he8, hc, hv0, hv8, hv16⟩, hw, hpf, hpl, hvt⟩ := hw
  have hU : ∀ {r o n : Nat} {a : BitVec 64}, (x.headEnv k d).base r = a →
      UsizeAt d.dmem (a + BitVec.ofNat 64 o) n → (x.headEnv k d).load r o 8 = BitVec.ofNat 64 n :=
    fun hb hu ↦ load_usize (by rw [hb]; exact hu)
  have z : ∀ {a : BitVec 64} {n : Nat}, UsizeAt d.dmem a n → UsizeAt d.dmem (a + BitVec.ofNat 64 0) n :=
    fun hu ↦ by rw [add_ofNat_zero]; exact hu
  have hw' : ∀ q ∈ [(0, x.s.data.toNat), (8, x.s.vtable.toNat), (16, x.pf.toNat), (24, x.pl.toNat)],
      UsizeAt d.dmem (x.hs + BitVec.ofNat 64 q.1) q.2 := hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU (r := 1) (o := 0) (a := x.e) rfl (z he0), ofNat_toNat']
  · rw [hU (r := 1) (o := 8) (a := x.e) rfl he8, ofNat_toNat']
  · rw [hU (r := 2) (o := 0) (a := x.view) rfl (z hv0), ofNat_toNat']
  · rw [hU (r := 2) (o := 8) (a := x.view) rfl hv8]; rfl
  · rw [hU (r := 2) (o := 16) (a := x.view) rfl hv16]; rfl
  · rw [hU (r := 3) (o := 0) (a := x.clp) rfl (z hc), ofNat_toNat']
  · rw [hU (r := 4) (o := 0) (a := x.hs) rfl (hw' (0, x.s.data.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 8) (a := x.hs) rfl (hw' (8, x.s.vtable.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 16) (a := x.hs) rfl (hw' (16, x.pf.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 4) (o := 24) (a := x.hs) rfl (hw' (24, x.pl.toNat) (by simp)), ofNat_toNat']
  · rw [hU (r := 5) (o := 0) (a := x.pf) rfl (z hpf)]
  · exact load_byte hpl (by omega)
  · rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show BitVec.ofNat 64 (wordOf d.dmem (x.vtSlot + BitVec.ofNat 64 0) 8) = _
    rw [add_ofNat_zero, show wordOf d.dmem x.vtSlot 8 = x.s.entry.toBitVec.toNat from hvt.1.2, ofNat_toNat']

/-- **The head's machine is `headS`'s**: RSP at the frame's `8`, `eR` the environment's words. -/
theorem Ctx.match_headS (hlr : x.lr ≤ 63) (hw : x.Words d.dmem) (hrsp : reg d .rsp = x.F + 8#64)
    (hre : reg d x.L.eR = x.e) : Match (x.headEnv k d) x.L.headS d := by
  obtain ⟨l1, l2, -, -, -, l3, -, l4, l5, l6, -, -, -⟩ := x.loads (k := k) hlr hw
  have z : ∀ a : BitVec 64, a = a + BitVec.ofInt 64 0 := fun a ↦ (BitVec.add_zero a).symm
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · show reg d .rsp = x.F + BitVec.ofInt 64 8
    rw [hrsp]; rfl
  · show reg d x.L.eR = x.e + BitVec.ofInt 64 0
    rw [hre]; exact z _
  · show (x.headEnv k d).load 1 8 8 = x.view + BitVec.ofInt 64 0
    rw [l2]; exact z _
  · show (x.headEnv k d).load 1 0 8 = x.clp + BitVec.ofInt 64 0
    rw [l1]; exact z _
  · show (x.headEnv k d).load 3 0 8 = x.hs + BitVec.ofInt 64 0
    rw [l3]; exact z _
  · show (x.headEnv k d).load 4 16 8 = x.pf + BitVec.ofInt 64 0
    rw [l5]; exact z _
  · show (x.headEnv k d).load 4 24 8 = x.pl + BitVec.ofInt 64 0
    rw [l6]; exact z _
  · show (x.headEnv k d).load 4 8 8 = x.s.vtable + BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40)
    rw [l4, BitVec.add_assoc, show BitVec.ofNat 64 vtableCall + BitVec.ofInt 64 (-40) = 0#64 by decide,
      BitVec.add_zero]

end

section
variable [Host] {x : Ctx}

namespace Ctx.Ok

variable (h : x.Ok)
include h

/-- A frame byte's address. -/
theorem frame_toNat {i : Nat} (hi : i < x.L.fsz) : (x.F + BitVec.ofNat 64 i).toNat = x.F.toNat + i := by
  have := h.frNw
  rw [toNat_add_ofNat _ _ (by omega)]

/-- A region of the job's is data memory at `d`, which keeps the entry's mapped memory. -/
theorem rs_mapped_at {d : DataMem} (hk : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem d) {q : BitVec 64 × Nat} (hq : q ∈ x.rs) :
    Mapped d q.1 q.2 := fun _ hi ↦
  hk _ (h.keep_safe (.inl ⟨q, hq, inRange_add' hi⟩)).not_rtMem (rs_mapped h.inv ⟨q, hq, inRange_add' hi⟩)

/-- **The head's environment is well formed.** -/
theorem headEnv_wf {k : Nat} {d : MachineData} (hk : KeptOff (RtMem x.σ0 x.T x.lines x.m0.dmem) x.m0.dmem d.dmem) :
    (x.headEnv k d).WFRo :=
  x.headEnv_wfRo (by have := h.fsz8; omega) (fun i hi ↦ hk _ (h.frSafe i hi).not_rtMem (h.frSafe i hi).2.2.1) h.frNw
    (fun _ hq ↦ h.rs_mapped_at hk hq) h.nw h.frRs

/-- The job's words where the claim keeps the entry's bytes. -/
theorem words {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p) : x.Words d.dmem :=
  (HoArgs.Inv.words h.inv).of_agree fun p hp ↦ hkp p (.inl hp)

/-- **The job's words at the head**, read where the claim keeps the entry's bytes. -/
theorem head_loads {k : Nat} {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p) :
    (x.headEnv k d).load 1 0 8 = x.clp ∧ (x.headEnv k d).load 1 8 8 = x.view ∧
    (x.headEnv k d).load 2 0 8 = x.w ∧ (x.headEnv k d).load 2 8 8 = BitVec.ofNat 64 x.chunk ∧
    (x.headEnv k d).load 2 16 8 = BitVec.ofNat 64 x.len ∧ (x.headEnv k d).load 3 0 8 = x.hs ∧
    (x.headEnv k d).load 4 0 8 = x.s.data ∧ (x.headEnv k d).load 4 8 8 = x.s.vtable ∧
    (x.headEnv k d).load 4 16 8 = x.pf ∧ (x.headEnv k d).load 4 24 8 = x.pl ∧
    (x.headEnv k d).load 5 0 8 = BitVec.ofNat 64 x.firstRow ∧ (x.headEnv k d).load 6 0 1 = BitVec.ofNat 64 x.lr ∧
    (x.headEnv k d).load 7 0 8 = x.s.entry.toBitVec :=
  x.loads h.lr (h.words hkp)

/-- **The head's machine is `headS`'s.** -/
theorem match_head {k : Nat} {G : BitVec 64 → Prop} {σ : RtState} {t : Nat} {d : MachineData}
    (hd : Head x G σ t d) : Match (x.headEnv k d) x.L.headS d :=
  x.match_headS h.lr (h.words hd.keep) hd.rsp hd.re

end Ctx.Ok

end

end

end ProverX64V3Clmul.Ntt.HandOver
