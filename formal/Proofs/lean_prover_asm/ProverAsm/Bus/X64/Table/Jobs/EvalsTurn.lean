module

public import ProverAsm.Bus.X64.Table.Jobs.Evals
public import ProverAsm.Bus.X64.Table.Jobs.EvalsWalk
public import ProverAsm.Bus.X64.Table.Jobs.Share
public import ProverX64V3Clmul.Mle.MleEval.Task.Spec
import ProverAsm.Heavy

/-!
# The job of the tables' claims: a claim's run

The trampoline of `map_collect` runs `mle_eval` on each column of its claim, in any run `ρ` that gives it the allocator (`RunCfg.Heap`) and its bytes (`ClaimIn`).

- `ClaimIn`: the claim's entry, its memory and where its bytes lie. `At19`: the head of task `t`, with the values before it in the output.
- `turn`: one task: the call of `mle_eval` (`mle_pre`, `task_fn`), the value stored, to the next head or to the return. `claim_run`: the whole claim.
-/

namespace ProverAsm.Bus.X64.Table.Evals

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open NativeRustcX64.Sym.Cfg (call_leafSR)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.KeccakGkr (Frame)
open ProverX64V3Clmul.Mle.MleEval (ksAt_word)
open ProverX64V3Clmul.Mle.MleEval.Task (TaskIn TRet mleSites task_fn taskStack)
open ProverX64V3Clmul.Mle.FillDbl (addr_ofNat_add wordAt_of_find)
open ProverX64V3Clmul.Mle.EqEval (EAt load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.EqTabSer (apart_of_out eq_add_of_inRange)
open ProverX64V3Clmul.Bus.Closure0Closure0Closure02 (code)

@[expose] public section

/-- The base of the trampoline's frame. -/
abbrev fB (m0 : MachineData) : BitVec 64 := stackBelow m0 80

/-- What a claim writes. -/
def Wt (y : EvalsJob) (S : Nat) (c : Claim) (m0 : MachineData) (q : BitVec 64) : Prop := scratch m0 S q ∨ y.own c q

/-- Column `t`'s value. -/
def val (y : EvalsJob) (t : Nat) : List UInt8 := (mleValue (y.cols.getD t []) y.point).toBytes

/-- **The entry of claim `c`** at `m0` in the run `ρ`, with the runtime `rt` at `σ` and `S` bytes of stack, `S'` of them for the allocator. -/
structure ClaimIn [Host] (ρ : RunCfg) (rt : Runtime) (y : EvalsJob) (S S' : Nat) (σ : RtState) (c : Claim) (m0 : MachineData) : Prop where
  rt : RtPre rt S σ m0
  rdi : reg m0 .rdi = y.data
  rsi : (reg m0 .rsi).toNat = c.start
  rdx : (reg m0 .rdx).toNat = c.stop
  align : (rspOf m0).toNat % 16 = 8
  df : m0.df = false
  lt : c.start < c.stop
  le : c.stop ≤ y.cols.length
  room : evalsFrame + mleFrame + S' ≤ S
  mem : y.In m0.dmem
  noWrap : ∀ r ∈ y.objs, NoWrap r.1 r.2
  /-- The bytes that the claim only reads. -/
  objs : ∀ q, InRegions y.objs q → (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q ∧ ¬ σ.own q ∧ GotApart q 1
  /-- The claim's places in the output. -/
  out : ∀ q, y.own c q → (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions y.objs q
  stk : ρ.OnStk S m0
  rd : ∀ d q, InRegions y.objs q → ρ.Rd d q
  wr : ∀ d q, y.own c q → ρ.Rd d q ∧ ρ.Wr d q

/-- **The head of task `t`.** -/
structure At19 [Host] (k : Nat) (rt : Runtime) (y : EvalsJob) (S : Nat) (σ : RtState) (c : Claim) (m0 : MachineData) (t : Nat) (σc : RtState)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 19)
  ge : c.start ≤ t
  lt : t < c.stop
  rsp : reg st.data .rsp = fB m0 + 8#64
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = y.w
  r13 : reg st.data .r13 = BitVec.ofNat 64 (16 * t + 8)
  r14 : reg st.data .r14 = BitVec.ofNat 64 c.stop
  rbp : reg st.data .rbp = BitVec.ofNat 64 (24 * t)
  df : st.data.df = false
  push : ∀ j < 6, WordAt st.data.dmem (fB m0 + BitVec.ofNat 64 (32 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat
  ret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)
  run : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 st.data
  live : σc.live = σ.live
  done : ∀ u, c.start ≤ u → u < t → BytesAt st.data.dmem (y.outA u) (val y u)

/-- **The claim's return**: the registers, no block kept, the values in the output. -/
def EvRet [Kraken.Labels] (rt : Runtime) (y : EvalsJob) (S : Nat) (σ : RtState) (c : Claim) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ st.data.df = false ∧
    (∃ σ', Frame rt σ σ' (Wt y S c m0) (fun _ ↦ False) m0 st.data ∧ σ'.live = σ.live) ∧
    ∀ u, c.start ≤ u → u < c.stop → BytesAt st.data.dmem (y.outA u) (val y u)

end

public section

/-! ## The job's objects -/

/-- The pairs of a slice's words. -/
theorem pairs_get (f : Nat → Nat) : ∀ (l : List (List K)) (n t : Nat) (h : t < l.length),
    ((l.zipIdx n).flatMap fun c ↦ [f c.2, c.1.length])[2 * t]? = some (f (n + t)) ∧
      ((l.zipIdx n).flatMap fun c ↦ [f c.2, c.1.length])[2 * t + 1]? = some l[t].length
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, n, 0, _ => by simp
  | a :: l, n, t + 1, h => by
    have := pairs_get f l (n + 1) t (Nat.lt_of_succ_lt_succ h)
    rw [show n + 1 + t = n + (t + 1) by omega] at this
    simpa [Nat.mul_succ, Nat.mul_add] using this

/-- `n` bytes at `a` of the job's objects. -/
@[expose] def Ob [Kraken.Labels] (y : EvalsJob) (a : BitVec 64) (n : Nat) : Prop := NoWrap a n ∧ ∀ i < n, InRegions y.objs (a + BitVec.ofNat 64 i)

theorem Ob.at [Kraken.Labels] {y : EvalsJob} {a q : BitVec 64} {n : Nat} (h : Ob y a n) (hq : InRange a n q) : InRegions y.objs q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  exact h.2 i hi

theorem chain_mem [Kraken.Labels] {y : EvalsJob} {x : BitVec 64 × List Nat} (hx : x ∈ y.chain) : (x.1, 8 * x.2.length) ∈ y.objs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))

theorem got_ne [Kraken.Labels] {q : BitVec 64} (h : GotApart q 1) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : gotAddr l + BitVec.ofNat 64 i ≠ q := fun e ↦
  h l hl i hi (by rw [e]; exact BarFix.self _)

section
variable [Host] {ρ : RunCfg} {rt : Runtime} {y : EvalsJob} {S S' : Nat} {σ σc : RtState} {c : Claim} {m0 : MachineData} {k t : Nat}

theorem ClaimIn.ob (h : ClaimIn ρ rt y S S' σ c m0) {a : BitVec 64} {n o n' : Nat} (hr : (a, n) ∈ y.objs) (ho : o + n' ≤ n) : Ob y (off a o) n' := by
  have hw : a.toNat + n ≤ 2 ^ 64 := h.noWrap _ hr
  refine ⟨?_, fun i hi ↦ ⟨_, hr, inRange_at a (by omega) (by omega)⟩⟩
  show (a + BitVec.ofNat 64 o).toNat + n' ≤ 2 ^ 64
  by_cases h0 : n' = 0
  · have := (a + BitVec.ofNat 64 o).isLt
    omega
  · rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- A word of the chain. -/
theorem ClaimIn.word (h : ClaimIn ρ rt y S S' σ c m0) {a : BitVec 64} {l : List Nat} (hx : (a, l) ∈ y.chain) {i v : Nat} (hi : l[i]? = some v) :
    WordAt m0.dmem (off a (8 * i)) 8 v := by
  obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
  have := h.mem.words _ hx i hl
  rwa [e] at this

omit [Host] in
theorem len16 {t n : Nat} (h : 2 * t + 1 < n) : 16 * t + 16 ≤ 8 * n := by omega

/-- The slice's two words of column `t`. -/
theorem ClaimIn.slot (h : ClaimIn ρ rt y S S' σ c m0) (ht : t < y.cols.length) :
    Ob y (off y.slice (16 * t)) 16 ∧ WordAt m0.dmem (off (off y.slice (16 * t)) 0) 8 (y.colP t).toNat ∧
      WordAt m0.dmem (off (off y.slice (16 * t)) 8) 8 y.cols[t].length := by
  obtain ⟨h1, h2⟩ := pairs_get (fun i ↦ (y.colP i).toNat) y.cols 0 t ht
  rw [Nat.zero_add] at h1
  have hx : (y.slice, (y.cols.zipIdx).flatMap fun c ↦ [(y.colP c.2).toNat, c.1.length]) ∈ y.chain := by simp [EvalsJob.chain]
  have hl := (List.getElem?_eq_some_iff.mp h2).1
  have w1 := h.word hx h1
  have w2 := h.word hx h2
  refine ⟨h.ob (chain_mem hx) (len16 hl), ?_, ?_⟩
  · rw [show off (off y.slice (16 * t)) 0 = off y.slice (16 * t + 0) from addr_ofNat_add .., show 16 * t + 0 = 8 * (2 * t) by omega]; exact w1
  · rw [show off (off y.slice (16 * t)) 8 = off y.slice (16 * t + 8) from addr_ofNat_add .., show 16 * t + 8 = 8 * (2 * t + 1) by omega]; exact w2

/-- The slice's bytes do not wrap around, so a column's number is small. -/
theorem ClaimIn.few (h : ClaimIn ρ rt y S S' σ c m0) : 16 * y.cols.length ≤ 2 ^ 64 := by
  have hpos : 0 < y.cols.length := by have := h.lt; have := h.le; omega
  have := (h.slot (t := y.cols.length - 1) (by omega)).1.1
  by_contra hc
  have hx : (y.slice, (y.cols.zipIdx).flatMap fun c ↦ [(y.colP c.2).toNat, c.1.length]) ∈ y.chain := by simp [EvalsJob.chain]
  have hw := h.noWrap _ (chain_mem hx)
  have hl := (List.getElem?_eq_some_iff.mp (pairs_get (fun i ↦ (y.colP i).toNat) y.cols 0 (y.cols.length - 1) (by omega)).2).1
  unfold NoWrap at hw
  simp only at hw
  omega

/-- The addresses of the frame. -/
theorem ClaimIn.geo (h : ClaimIn ρ rt y S S' σ c m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ 544 ≤ S ∧ (fB m0).toNat = (rspOf m0).toNat - 80 ∧
    ∀ o < 88, (fB m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 80 + o := by
  have h1 := h.rt.1.1
  have h2 := h.rt.1.2.1
  have h3 : 80 + 464 + S' ≤ S := h.room
  have h4 : (fB m0).toNat = (rspOf m0).toNat - 80 := ProverX64V3Clmul.Calib.stackBelow_toNat (by omega)
  exact ⟨h1, h2, by omega, h4, fun o ho ↦ by rw [Sym.toNat_add_ofNat _ _ (by rw [h4]; omega), h4]⟩

theorem ClaimIn.sr (h : ClaimIn ρ rt y S S' σ c m0) {q : BitVec 64} : scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 :=
  ProverX64V3Clmul.KeccakGkr.scratchRet_iff h.geo.1 h.geo.2.1

theorem ClaimIn.frm (h : ClaimIn ρ rt y S S' σ c m0) {o : Nat} (ho : o < 88) : scratchRet m0 S (fB m0 + BitVec.ofNat 64 o) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h.geo
  rw [h.sr, h5 o ho]
  omega

theorem ClaimIn.fnw (h : ClaimIn ρ rt y S S' σ c m0) : NoWrap (fB m0) 88 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.geo
  show (fB m0).toNat + 88 ≤ 2 ^ 64
  omega

/-- The frame is apart from `n` bytes that are not on the stack. -/
theorem ClaimIn.frame_apart (h : ClaimIn ρ rt y S S' σ c m0) {a : BitVec 64} {n : Nat} (hn : 0 < n) (ha : ∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) :
    Apart (fB m0) 88 a n :=
  apart_of_out (by decide) hn h.fnw fun j hj hin ↦ ha j hj (by
    obtain ⟨i, hi, e⟩ := eq_add_of_inRange hin
    rw [e]
    exact h.frm hi)

/-- The place of task `t` of the claim. -/
theorem ClaimIn.place (h : ClaimIn ρ rt y S S' σ c m0) (h1 : c.start ≤ t) (h2 : t < c.stop) : NoWrap (y.outA t) 24 ∧
    ∀ q, InRange (y.outA t) 24 q → y.own c q := by
  have hw : y.out.toNat + 24 * y.cols.length ≤ 2 ^ 64 := h.mem.outEnd
  have hle := h.le
  refine ⟨?_, fun q hq ↦ ⟨t, mem_tasksOf.2 ⟨h1, by omega⟩, hq⟩⟩
  show (y.out + BitVec.ofNat 64 (24 * t)).toNat + 24 ≤ 2 ^ 64
  rw [Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-! ## The run -/

omit [Host] in
theorem Wt.ret {q : BitVec 64} (h : Wt y S c m0 q) : scratchRet m0 S q ∨ y.own c q := h.imp_left ProverX64V3Clmul.Mle.FillTab.scratchRet_of_scratch

/-- A step of the run. -/
theorem step {σ1 σ2 : RtState} {m m' : MachineData} (F : Frame rt σ σ1 (Wt y S c m0) (fun _ ↦ False) m0 m) {W : BitVec 64 → Prop}
    (h : Frame rt σ1 σ2 W (fun _ ↦ False) m m') (hW : ∀ q, W q → Wt y S c m0 q) : Frame rt σ σ2 (Wt y S c m0) (fun _ ↦ False) m0 m' :=
  (F.trans h).mono (fun q hq ↦ hq.elim id (hW q)) fun _ h ↦ h.elim id id

/-- A walk's writes, as a step. -/
theorem ClaimIn.walked (h : ClaimIn ρ rt y S S' σ c m0) {m m' : MachineData} (F : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 m) {W : BitVec 64 → Prop}
    (hk : Kept m.dmem m'.dmem) (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ q, W q → Wt y S c m0 q) : Frame rt σc σc W (fun _ ↦ False) m m' := by
  refine ProverX64V3Clmul.Mle.EqTab.frame_of_rtAt F.rtAt hk hs (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
  · rcases (hW q hq).ret with hq | hq
    · exact ProverX64V3Clmul.Mle.FillTab.Frame.not_own F (mapped_of_scratchRet h.rt.1 hq) (h.rt.2.2.2.1 q hq) id
    · exact ProverX64V3Clmul.Mle.FillTab.Frame.not_own F (h.out q hq).1 (h.out q hq).2.2.1 id
  · rcases (hW _ hq).ret with hq | hq
    · exact h.rt.2.2.2.2.2 l hl i hi hq
    · exact got_ne (h.out _ hq).2.2.2.1 hl hi rfl

/-- The bytes that the claim only reads are as at the entry. -/
theorem ClaimIn.keep (h : ClaimIn ρ rt y S S' σ c m0) {m : MachineData} (F : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 m) {q : BitVec 64}
    (hq : InRegions y.objs q) : m.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨h1, h2, h3, -⟩ := h.objs q hq
  exact F.get_eq h3 (fun hw ↦ hw.ret.elim h2 fun hw ↦ (h.out q hw).2.2.2.2 hq) id h1

theorem ClaimIn.keepW (h : ClaimIn ρ rt y S S' σ c m0) {m : MachineData} (F : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 m) {a : BitVec 64} {n o v : Nat}
    (ho : Ob y a n) (hn : o + 8 ≤ n) (hw : WordAt m0.dmem (off a o) 8 v) : WordAt m.dmem (a + BitVec.ofNat 64 o) 8 v :=
  hw.of_agree fun i hi ↦ by
    rw [show off a o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) from addr_ofNat_add ..]
    exact h.keep F (ho.2 _ (by omega))

theorem ClaimIn.frame_kept (h : ClaimIn ρ rt y S S' σ c m0) {m : MachineData} (F : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 m) : Mapped m.dmem (fB m0) 88 :=
  fun _ hi ↦ F.kept_at (mapped_of_scratchRet h.rt.1 (h.frm hi)) (h.rt.2.2.2.1 _ (h.frm hi)) id

theorem ClaimIn.frame_in (h : ClaimIn ρ rt y S S' σ c m0) (hρ : ρ.Acc) (d : DataMem) :
    ∀ i < 88, ρ.Rd d (fB m0 + BitVec.ofNat 64 i) ∧ ρ.Wr d (fB m0 + BitVec.ofNat 64 i) := fun _ hi ↦ hρ.stk d _ (h.stk _ (h.frm hi))

/-- **`mle_eval`'s precondition at its call for column `t`**, and the bytes that it takes of the run. -/
theorem ClaimIn.mle_pre (h : ClaimIn ρ rt y S S' σ c m0) (hρ : ρ.Acc) (ht : t < y.cols.length) {m : MachineData}
    (F : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 m) (hdf : m.df = false) (hrsp : rspOf m = fB m0) (hrdi : reg m .rdi = fB m0 + BitVec.ofNat 64 8)
    (hrsi : reg m .rsi = y.colP t) (hrdx : reg m .rdx = BitVec.ofNat 64 y.cols[t].length) (hrcx : reg m .rcx = y.chiP)
    (hr8 : reg m .r8 = BitVec.ofNat 64 y.point.length) :
    MleEvalTaskPre rt (S - 80) σc y.cols[t] y.point m ∧ TaskIn ρ (S - 80) y.cols[t].length y.point.length m := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.geo
  have hal := h.align
  have hcl : y.cols[t].length = 2 ^ y.point.length := h.mem.colLen _ (List.getElem_mem ht)
  have hpl := h.mem.pointLen
  have hp63 : 2 ^ y.point.length ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) hpl
  have hrt : RtPre rt (S - 80) σc m := ProverX64V3Clmul.Mle.EqTab.RtPre.of_frame_below (d := 80) h.rt F (by rw [hrsp]; rfl) (by omega) fun _ h ↦ h.elim
  have hsr : ∀ q, scratchRet m (S - 80) q → scratchRet m0 S q := fun q hq ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hrsp, g4]; omega) (by rw [hrsp, g4]; omega), hrsp, g4] at hq
    rw [h.sr]
    omega
  have hst : (rspOf m - BitVec.ofNat 64 (S - 80)).toNat = (rspOf m0).toNat - S := by
    rw [ProverX64V3Clmul.Mle.EqTabSer.toNat_sub_of (by rw [hrsp, g4]; omega), hrsp, g4]
    omega
  -- The regions that are only read are objects.
  have hcolm : (y.colP t, 8 * y.cols[t].length) ∈ y.objs := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(y.cols[t], t), ?_, rfl⟩)))
    rw [List.mk_mem_zipIdx_iff_getElem?]
    exact List.getElem?_eq_getElem ht
  have hptm : (y.chiP, 24 * y.point.length) ∈ y.objs := List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hro : ∀ r ∈ mleEvalRo m y.cols[t].length y.point.length, r ∈ y.objs ∧ 0 < r.2 := fun r hr ↦ by
    refine ⟨?_, of_decide_eq_true (List.mem_filter.mp hr).2⟩
    rcases mem_mleEvalRo hr with rfl | rfl | hr
    · rw [hrsi]; exact hcolm
    · rw [hrcx]; exact hptm
    · exact List.mem_append_right _ hr
  have obj : ∀ r ∈ y.objs, 0 < r.2 → Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ (∀ i < r.2, ¬ scratchRet m0 S (r.1 + BitVec.ofNat 64 i)) ∧
      (∀ i < r.2, ¬ σc.own (r.1 + BitVec.ofNat 64 i)) ∧ GotApart r.1 r.2 := fun r hr h0 ↦ by
    have hw := h.noWrap r hr
    have hin : ∀ i < r.2, InRegions y.objs (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ ⟨r, hr, inRange_ofNat hi (by unfold NoWrap at hw; omega)⟩
    refine ⟨fun i hi ↦ ?_, hw, fun i hi ↦ (h.objs _ (hin i hi)).2.1,
      fun i hi ↦ ProverX64V3Clmul.Mle.FillTab.Frame.not_own F (h.objs _ (hin i hi)).1 (h.objs _ (hin i hi)).2.2.1 id, fun l hl i hi hq ↦ ?_⟩
    · rw [h.keep F (hin i hi)]; exact (h.objs _ (hin i hi)).1
    · exact got_ne (h.objs _ ⟨r, hr, hq⟩).2.2.2 hl hi rfl
  have offS : ∀ {a : BitVec 64} {n : Nat}, 0 < n → NoWrap a n → (∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i)) →
      Apart a n (rspOf m - BitVec.ofNat 64 (S - 80)) (S - 80 + 8) := fun {a n} h0 hw hn ↦
    apart_of hw (by rw [hst]; omega) h0 (by omega) fun q h1 h2 ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h1
      exact hn i hi (hsr _ h2)
  have vin : ∀ i < 24, fB m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i = fB m0 + BitVec.ofNat 64 (8 + i) := fun i _ ↦ addr_ofNat_add ..
  have hvw : NoWrap (fB m0 + BitVec.ofNat 64 8) 24 := by
    show (fB m0 + BitVec.ofNat 64 8).toNat + 24 ≤ 2 ^ 64
    rw [g5 8 (by decide)]; omega
  have kb : ∀ {a : BitVec 64} {n : Nat} {bs : List UInt8}, (a, n) ∈ y.objs → bs.length ≤ n → BytesAt m0.dmem a bs → BytesAt m.dmem a bs := fun {a n bs} hr hl hb ↦
    bytesAt_agree hb fun i hi ↦ h.keep F ⟨_, hr, inRange_ofNat (by show i < n; omega) (by have := h.noWrap _ hr; unfold NoWrap at this; simp only at this; omega)⟩
  have hn64 : ∀ {n : Nat}, n ≤ 2 ^ 63 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨hdf, by rw [hrsp, g4]; omega, hrt, ?_, by rw [hrdx, hn64 (by omega)], hcl, ?_, by rw [hr8, hn64 (by omega)], hpl, ?_, fun tb htb ↦ ?_, ⟨fun r hr ↦ ?_, ?_⟩,
    fun r hr ↦ ?_, fun r hr r' hr' ↦ ?_⟩, ⟨fun q hq ↦ h.stk q (hsr q hq), fun d i hi ↦ ?_, fun d r hr i hi ↦ ?_⟩⟩
  · rw [hrsi]
    exact ⟨(h.mem.cols t ht).1, kb hcolm (by rw [length_flatMap_K]) (h.mem.cols t ht).2⟩
  · rw [hrcx]
    exact kb hptm (by rw [length_flatMap_E]) h.mem.point.2
  · rw [hrdi]
    exact fun i hi ↦ by rw [vin i hi]; exact h.frame_kept F _ (by omega)
  · have hm : ((Kraken.label! tb.1).toBitVec, tb.2.length) ∈ y.objs := List.mem_append_right _ (List.mem_map.mpr ⟨tb, htb, rfl⟩)
    have h0 : 0 < tb.2.length := by
      simp only [mleEvalTables, List.mem_cons, List.not_mem_nil, or_false] at htb
      rcases htb with rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨o1, o2, o3, -, -⟩ := obj _ hm h0
    exact ⟨⟨kb hm (Nat.le_refl _) (h.mem.const tb htb).1, (h.mem.const tb htb).2⟩, o1, o2, offS h0 o2 o3⟩
  · obtain rfl := List.mem_singleton.mp hr
    simp only [hrdi]
    refine ⟨⟨hvw, ?_⟩, fun i hi ↦ ?_, fun l hl i hi hq ↦ ?_⟩
    · unfold Apart
      rw [g5 8 (by decide), hst]
      omega
    · show ¬ σc.own (fB m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
      rw [vin i hi]
      exact ProverX64V3Clmul.Mle.FillTab.Frame.not_own F (mapped_of_scratchRet h.rt.1 (h.frm (by omega))) (h.rt.2.2.2.1 _ (h.frm (by omega))) id
    · obtain ⟨j, hj, e⟩ := eq_add_of_inRange hq
      refine h.rt.2.2.2.2.2 l hl i hi ?_
      rw [e, vin j hj]
      exact h.frm (by omega)
  · exact List.pairwise_singleton _ _
  · obtain ⟨hr, h0⟩ := hro r hr
    obtain ⟨-, o2, o3, o4, o5⟩ := obj r hr h0
    exact ⟨⟨o2, offS h0 o2 o3⟩, o4, o5⟩
  · obtain ⟨hr, h0⟩ := hro r hr
    obtain ⟨-, o2, o3, -, -⟩ := obj r hr h0
    obtain rfl := List.mem_singleton.mp hr'
    simp only [hrdi]
    refine apart_of o2 hvw h0 (by decide) fun q h1 h2 ↦ ?_
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h1
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange h2
    refine o3 i hi ?_
    rw [e, vin j hj]
    exact h.frm (by omega)
  · rw [hrdi, vin i hi]
    exact h.frame_in hρ d _ (by omega)
  · obtain ⟨hr, h0⟩ := hro r hr
    have hw := h.noWrap r hr
    exact h.rd d _ ⟨r, hr, inRange_ofNat hi (by unfold NoWrap at hw; omega)⟩

theorem ClaimIn.ob_kept (h : ClaimIn ρ rt y S S' σ c m0) {m : MachineData} (F : Frame rt σ σc (Wt y S c m0) (fun _ ↦ False) m0 m) {a : BitVec 64} {n : Nat}
    (ho : Ob y a n) : Mapped m.dmem a n := fun i hi ↦ by rw [h.keep F (ho.2 i hi)]; exact (h.objs _ (ho.2 i hi)).1

/-- A range of the frame is on the stack. -/
theorem ClaimIn.low (h : ClaimIn ρ rt y S S' σ c m0) {o n : Nat} (hn : o + n ≤ 80) {q : BitVec 64} (hq : InRange (fB m0 + BitVec.ofNat 64 o) n q) :
    scratch m0 S q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.geo
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  rw [show fB m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = fB m0 + BitVec.ofNat 64 (o + i) from addr_ofNat_add .., ProverX64V3Clmul.KeccakGkr.scratch_iff g1,
    g5 _ (by omega)]
  omega

omit [Host] in
theorem ofNat_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

omit [Host] in
theorem saved_six : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide

/-- **One task**: from its head, `mle_eval` on its column and the value stored; then the next head, or the return after the last task, or a failed allocation. -/
theorem turn (G : ρ.Heap rt S') (hp : NativeRustcX64.Placed code k) {km kp kl kf kd : Nat} (hpe : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (h : ClaimIn ρ rt y S S' σ c m0) {st : MachineState} (A : At19 k rt y S σ c m0 t σc st) {R : MachineState → Prop}
    (next : ∀ σ' st', At19 k rt y S σ c m0 (t + 1) σ' st' → Eventually ρ.tr R st') (last : ∀ st', EvRet rt y S σ c m0 st' → Eventually ρ.tr R st')
    (fail : ∀ s ∈ mleSites km kp, ∀ st', FailAt ρ s st' → R st') : Eventually ρ.tr R st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.geo
  have hge := A.ge
  have hlt := A.lt
  have hle := h.le
  have hfew := h.few
  have hroom : 80 + 464 + S' ≤ S := h.room
  have ht : t < y.cols.length := by omega
  have z : ∀ a : BitVec 64, off a 0 = a := fun a ↦ BitVec.add_zero _
  obtain ⟨oS, wS0, wS8⟩ := h.slot ht
  have cW : (y.w, [y.o.toNat, y.clo.toNat]) ∈ y.chain := by simp [EvalsJob.chain]
  have cO : (y.o, [y.out.toNat]) ∈ y.chain := by simp [EvalsJob.chain]
  have cC : (y.clo, [y.slice.toNat, y.cols.length, y.chiP.toNat, y.point.length]) ∈ y.chain := by simp [EvalsJob.chain]
  have oW : Ob y y.w 16 := by have := h.ob (o := 0) (n' := 16) (chain_mem cW) (by simp); rwa [z] at this
  have oO : Ob y y.o 8 := by have := h.ob (o := 0) (n' := 8) (chain_mem cO) (by simp); rwa [z] at this
  have oC : Ob y y.clo 32 := by have := h.ob (o := 0) (n' := 32) (chain_mem cC) (by simp); rwa [z] at this
  -- The walk to the call.
  let env : Env := { Env.ofMachine st.data [(fB m0, 88), (y.w, 16), (y.clo, 32), (y.o, 8), (off y.slice (16 * t), 16)] (fun _ ↦ 0)
    (Host.addrOf (k + 34)).toBitVec with roRegions := [1, 2, 3, 4] }
  have apF : ∀ {a : BitVec 64} {n : Nat}, 0 < n → Ob y a n → Apart (fB m0) 88 a n := fun hn ho ↦
    h.frame_apart hn fun i hi ↦ (h.objs _ (ho.2 i hi)).2.1
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨h.frame_kept A.run, h.fnw⟩, ⟨h.ob_kept A.run oW, oW.1⟩, ⟨h.ob_kept A.run oC, oC.1⟩, ⟨h.ob_kept A.run oO, oO.1⟩,
      ⟨h.ob_kept A.run oS, oS.1⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    rcases (by omega : q' = 1 ∨ q' = 2 ∨ q' = 3 ∨ q' = 4) with rfl | rfl | rfl | rfl <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
    exacts [apF (by decide) oW, apF (by decide) oC, apF (by decide) oO, apF (by decide) oS]
  have ld : ∀ {r o v : Nat}, WordAt st.data.dmem (env.base r + BitVec.ofNat 64 o) 8 v → env.load r o 8 = BitVec.ofNat 64 v := fun hw ↦ load_of_wordAt' hw
  have l18 : env.load 1 8 8 = y.clo := (ld (r := 1) (h.keepW A.run oW (by decide) (h.word (i := 1) cW rfl))).trans (ofNat_toNat_eq _)
  have l10 : env.load 1 0 8 = y.o := (ld (r := 1) (h.keepW A.run oW (by decide) (h.word (i := 0) cW rfl))).trans (ofNat_toNat_eq _)
  have l20 : env.load 2 0 8 = y.slice := (ld (r := 2) (h.keepW A.run oC (by decide) (h.word (i := 0) cC rfl))).trans (ofNat_toNat_eq _)
  have l28 : env.load 2 8 8 = BitVec.ofNat 64 y.cols.length := ld (r := 2) (h.keepW A.run oC (by decide) (h.word (i := 1) cC rfl))
  have l216 : env.load 2 16 8 = y.chiP := (ld (r := 2) (h.keepW A.run oC (by decide) (h.word (i := 2) cC rfl))).trans (ofNat_toNat_eq _)
  have l224 : env.load 2 24 8 = BitVec.ofNat 64 y.point.length := ld (r := 2) (h.keepW A.run oC (by decide) (h.word (i := 3) cC rfl))
  have l30 : env.load 3 0 8 = y.out := (ld (r := 3) (h.keepW A.run oO (by decide) (h.word (i := 0) cO rfl))).trans (ofNat_toNat_eq _)
  have l40 : env.load 4 0 8 = y.colP t := (ld (r := 4) (h.keepW A.run oS (by decide) wS0)).trans (ofNat_toNat_eq _)
  have l48 : env.load 4 8 8 = BitVec.ofNat 64 y.cols[t].length := ld (r := 4) (h.keepW A.run oS (by decide) wS8)
  have hm : Match env goS st.data := by
    refine match_ofMachine_ro (m := st.data) (regions := [(fB m0, 88), (y.w, 16), (y.clo, 32), (y.o, 8), (off y.slice (16 * t), 16)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 34)).toBitVec) (ro := [1, 2, 3, 4]) (sregions := [88, 16, 32, 8, 16]) (known := [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.bin .add .W64 (.load 2 0 8) (.reg .r13), 4, 8)])
      ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, ?_, trivial⟩
    · show reg st.data .rsp = fB m0 + BitVec.ofInt 64 8
      rw [A.rsp]; rfl
    · show reg st.data .r12 = y.w + BitVec.ofInt 64 0
      rw [A.r12]; exact (BitVec.add_zero _).symm
    · show env.load 1 8 8 = y.clo + BitVec.ofInt 64 0
      rw [l18]; exact (BitVec.add_zero _).symm
    · show env.load 1 0 8 = y.o + BitVec.ofInt 64 0
      rw [l10]; exact (BitVec.add_zero _).symm
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show env.load 2 0 8 + reg st.data .r13 = off y.slice (16 * t) + BitVec.ofInt 64 8
      rw [l20, A.r13]
      exact (addr_ofNat_add ..).symm
  have hin : EnvIn (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) env := .of ⟨rwIn (h.frame_in G.acc _), roIn (by simp [env]) fun i hi ↦ h.rd _ _ (oW.2 i hi),
    roIn (by simp [env]) fun i hi ↦ h.rd _ _ (oC.2 i hi), roIn (by simp [env]) fun i hi ↦ h.rd _ _ (oO.2 i hi), roIn (by simp [env]) fun i hi ↦ h.rd _ _ (oS.2 i hi), trivial⟩
  obtain ⟨hmG, gsp, gdi, gsi, gdx, gcx, g8, gbx, g15, g12, g13, g14, gbp⟩ := go_out
  refine G.acc.walk hp wGo hwf hin (by simp [AllOf, Stop.RetOk, env]) A.pc hm ⟨fun _ h' ↦ ?_, fun st1 h' ↦ ?_, trivial⟩
  · -- The bounds check holds.
    have hc := h'.2.1.1
    change (!(BitVec.ult (reg st.data .rbx) (env.load 2 8 8))) = true at hc
    have : BitVec.ult (BitVec.ofNat 64 t) (BitVec.ofNat 64 y.cols.length) = true := by
      unfold BitVec.ult
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_true ht
    rw [A.rbx, l28, this] at hc
    exact absurd hc (by decide)
  obtain ⟨hm1, -, hpc1⟩ := h'
  set mc := st1.data with hmcdef
  have r1 : ∀ r v, wGo.S1.reg r = some v → reg mc r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have hrsp1 : rspOf mc = fB m0 := (r1 _ _ gsp).trans (BitVec.add_zero _)
  have hk1 : Kept st.data.dmem mc.dmem := hm1.kept_ro hwf
  have hs1 : SameOutside st.data.dmem mc.dmem (InRange (fB m0 + BitVec.ofNat 64 0) 8) := fun q hq ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [hmG, List.mem_singleton] at hw
      subst hw
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [BitVec.add_zero, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have W1 : ∀ q, InRange (fB m0 + BitVec.ofNat 64 0) 8 q → Wt y S c m0 q := fun q hq ↦ .inl (h.low (by decide) hq)
  have F1 := step A.run (h.walked A.run hk1 hs1 W1) W1
  have hrdi1 : reg mc .rdi = fB m0 + BitVec.ofNat 64 8 := r1 _ _ gdi
  have pre := h.mle_pre G.acc ht F1 (hm1.df.trans A.df) hrsp1 hrdi1 ((r1 _ _ gsi).trans l40) ((r1 _ _ gdx).trans l48) ((r1 _ _ gcx).trans l216) ((r1 _ _ g8).trans l224)
  refine call_leafSR (l := mleEvalLabel) hpc1 (P := fun m ↦ MleEvalTaskPre rt (S - 80) σc y.cols[t] y.point m ∧ TaskIn ρ (S - 80) y.cols[t].length y.point.length m)
    (Q := TRet rt (S - 80) σc y.cols[t] y.point) (fun m hm ↦ task_fn G hpe hpp hpl hpf hpd (by unfold taskStack; omega) hm.1 hm.2) pre (fun st2 hpc2 hrsp2 hq ↦ ?_)
    fun st' ⟨s, hs, hf⟩ ↦ .done _ (fail s hs st' hf)
  obtain ⟨σ2, F2, hl2, hsv, hdf2, hval⟩ := hq
  rw [show reg st1.data .rdi = _ from hrdi1] at F2 hval
  set m2 := st2.data with hm2def
  have hscm : ∀ {q : BitVec 64}, scratch mc (S - 80) q → (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 80 := fun {q} hq ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by rw [hrsp1, g4]; omega), hrsp1, g4] at hq
    omega
  have W2 : ∀ q, scratch mc (S - 80) q ∨ InRange (fB m0 + BitVec.ofNat 64 8) 24 q → Wt y S c m0 q := fun q hq ↦ .inl (hq.elim (fun hq ↦ by
    have := hscm hq
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff g1]
    omega) fun hq ↦ h.low (by decide) hq)
  have F02 := step F1 F2 W2
  have hrsp2' : reg m2 .rsp = fB m0 + 8#64 := by show rspOf m2 = _; rw [hrsp2, hrsp1]
  have r2 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg mc q := fun q hq ↦ hsv.regs q (saved_six q hq)
  -- The frame above the value, and the earlier values, are as at the head.
  have keepF : ∀ o, 32 ≤ o → o < 88 → m2.dmem.get? (fB m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (fB m0 + BitVec.ofNat 64 o) := fun o h1 h2 ↦ by
    have e := g5 o h2
    have hq := h.frm h2
    have not8 : ∀ {a n : Nat}, a + n ≤ 32 → ¬ InRange (fB m0 + BitVec.ofNat 64 a) n (fB m0 + BitVec.ofNat 64 o) := fun {a n} han hi ↦ by
      obtain ⟨i, hi, e'⟩ := eq_add_of_inRange hi
      have := congrArg BitVec.toNat e'
      rw [show fB m0 + BitVec.ofNat 64 a + BitVec.ofNat 64 i = fB m0 + BitVec.ofNat 64 (a + i) from addr_ofNat_add .., e, g5 _ (by omega)] at this
      omega
    rw [F2.get_eq (ProverX64V3Clmul.Mle.FillTab.Frame.not_own F1 (mapped_of_scratchRet h.rt.1 hq) (h.rt.2.2.2.1 _ hq) id)
      (fun hw ↦ hw.elim (fun hw ↦ by have := hscm hw; omega) (not8 (by decide))) id (h.frame_kept F1 o h2)]
    exact hs1 _ (not8 (by decide))
  have keepO : ∀ {u : Nat}, c.start ≤ u → u < c.stop → ∀ i < 24, m2.dmem.get? (y.outA u + BitVec.ofNat 64 i) = st.data.dmem.get? (y.outA u + BitVec.ofNat 64 i) := fun {u} h1 h2 i hi ↦ by
    have ho := (h.place h1 h2).2 _ (inRange_ofNat hi (by decide))
    obtain ⟨o1, o2, o3, -, -⟩ := h.out _ ho
    have notS : ∀ {a n : Nat}, a + n ≤ 80 → ¬ InRange (fB m0 + BitVec.ofNat 64 a) n (y.outA u + BitVec.ofNat 64 i) := fun han hi ↦
      o2 (ProverX64V3Clmul.Mle.FillTab.scratchRet_of_scratch (h.low han hi))
    rw [F2.get_eq (ProverX64V3Clmul.Mle.FillTab.Frame.not_own F1 o1 o3 id)
      (fun hw ↦ hw.elim (fun hw ↦ o2 (by have := hscm hw; rw [h.sr]; omega)) (notS (by decide))) id (F1.kept_at o1 o3 id)]
    exact hs1 _ (notS (by decide))
  have hvalw : NoWrap (fB m0 + BitVec.ofNat 64 8) 24 := by
    show (fB m0 + BitVec.ofNat 64 8).toNat + 24 ≤ 2 ^ 64
    rw [g5 8 (by decide)]; omega
  have hE := ProverX64V3Clmul.Mle.MleEval.eAt_of_bytes hvalw hval
  -- The walk from the call's return.
  obtain ⟨hpw, hpo⟩ := h.place hge hlt
  have opb : ∀ i < 24, y.own c (y.outA t + BitVec.ofNat 64 i) := fun i hi ↦ hpo _ (inRange_ofNat hi (by decide))
  let env2 : Env := Env.ofMachine m2 [(fB m0, 88), (y.outA t, 24)] (fun _ ↦ 0) 0
  have hwf2 : env2.WF := Env.wf_of ⟨⟨h.frame_kept F02, h.fnw⟩, ⟨fun i hi ↦ F02.kept_at (h.out _ (opb i hi)).1 (h.out _ (opb i hi)).2.2.1 id, hpw⟩, trivial⟩
    (List.pairwise_pair.mpr (h.frame_apart (by simp) fun i hi ↦ (h.out _ (opb i hi)).2.1))
  have hm2 : Match env2 backS m2 := by
    refine match_ofMachine (m := m2) (regions := [(fB m0, 88), (y.outA t, 24)]) (vars := fun _ ↦ 0) (ret := 0) (sregions := [88, 24]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := [(.bin .add .W64 (.reg .r15) (.reg .rbp), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m2 .rsp = fB m0 + BitVec.ofInt 64 8
      rw [hrsp2']; rfl
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg m2 .r15 + reg m2 .rbp = y.outA t + BitVec.ofInt 64 0
      rw [r2 .r15 (by simp), r1 _ _ g15, r2 .rbp (by simp), r1 _ _ gbp]
      show env.load 3 0 8 + reg st.data .rbp = _
      rw [l30, A.rbp]
      exact (BitVec.add_zero _).symm
  have hin2 : EnvIn (ρ.Rd m2.dmem) (ρ.Wr m2.dmem) env2 := .of ⟨rwIn (h.frame_in G.acc _), rwIn fun i hi ↦ h.wr _ _ (opb i hi), trivial⟩
  obtain ⟨e0, e8, e16⟩ := ProverX64V3Clmul.Mle.FoldLadder.eAt_loads (env := env2) (r := 0) (o := 8) hE
  have stored : ∀ (T : SState) (st3 : MachineState), T.mem = stores → Match env2 T st3.data →
      SameOutside m2.dmem st3.data.dmem (InRange (y.outA t) 24) ∧ Frame rt σ σ2 (Wt y S c m0) (fun _ ↦ False) m0 st3.data ∧ BytesAt st3.data.dmem (y.outA t) (val y t) := by
    intro T st3 hT hm3
    have hs3 : SameOutside m2.dmem st3.data.dmem (InRange (y.outA t) 24) := fun q hq ↦
      hm3.get?_mem0 hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hT] at hw
        obtain ⟨hr, hwn⟩ := stores_in w hw
        rw [hr] at hb
        simp only [env2, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [ProverX64V3Clmul.Runtime.inRange_iff hpw]
        omega)
    have W3 : ∀ q, InRange (y.outA t) 24 q → Wt y S c m0 q := fun q hq ↦ .inr (hpo q hq)
    have w : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ t < 8, findWrite 1 (o + t) stores = some (v, t)) →
        WordAt st3.data.dmem (y.outA t + BitVec.ofNat 64 o) 8 (v.eval env2).toNat := fun o v ho hf ↦
      wordAt_of_find (q := 1) hm3 rfl ho fun t ht ↦ by rw [hT]; exact hf t ht
    have w0 := w 0 _ (by decide) fun t ht ↦ (stores_find t ht).1
    have w8 := w 8 _ (by decide) fun t ht ↦ (stores_find t ht).2.1
    have w16 := w 16 _ (by decide) fun t ht ↦ (stores_find t ht).2.2
    rw [Sym.eval, e0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    rw [Sym.eval, e8] at w8
    rw [Sym.eval, e16] at w16
    refine ⟨hs3, step F02 (h.walked F02 (hm3.kept hwf2) hs3 W3) W3, ?_⟩
    have := ProverX64V3Clmul.Mle.MleEval.bytes_of_eAt hpw (show EAt st3.data.dmem (y.outA t) _ from ⟨w0, w8, w16⟩)
    unfold val
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]
  have keep3 : ∀ {d : DataMem}, SameOutside m2.dmem d (InRange (y.outA t) 24) → ∀ o, 32 ≤ o → o < 88 →
      d.get? (fB m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (fB m0 + BitVec.ofNat 64 o) := fun hd o h1 h2 ↦
    (hd _ fun hq ↦ (h.out _ (hpo _ hq)).2.1 (h.frm h2)).trans (keepF o h1 h2)
  have done3 : ∀ {d : DataMem}, SameOutside m2.dmem d (InRange (y.outA t) 24) → BytesAt d (y.outA t) (val y t) → ∀ u, c.start ≤ u → u < t + 1 →
      BytesAt d (y.outA u) (val y u) := fun {d} hd hv u h1 h2 ↦ by
    by_cases hu : u = t
    · rw [hu]; exact hv
    · refine bytesAt_agree (A.done u h1 (by omega)) fun i hi ↦ ?_
      rw [show (val y u).length = 24 from toBytes_length _] at hi
      refine (hd _ fun hq ↦ hu ?_).trans (keepO h1 (by omega) i hi)
      exact stride_mine h.mem.outEnd (by omega) ht (Nat.le_refl _) (inRange_ofNat hi (by decide)) hq
  have hbx2 : reg m2 .rbx = BitVec.ofNat 64 (t + 1) := by
    rw [r2 .rbx (by simp), r1 _ _ gbx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg st.data .rbx + BitVec.ofNat 64 1 = _
    rw [A.rbx, ← BitVec.ofNat_add]
  have h142 : reg m2 .r14 = BitVec.ofNat 64 c.stop := by rw [r2 .r14 (by simp), r1 _ _ g14]; exact A.r14
  refine G.acc.walk hp wBack hwf2.toWFRo hin2 (by simp [AllOf, Stop.RetOk]) hpc2 hm2 ⟨fun st3 h' ↦ ?_, fun st3 h' ↦ ?_, trivial⟩
  · -- Another task.
    obtain ⟨hm3, hc3, hpc3⟩ := h'
    obtain ⟨bm, bsp, bbx, b12, b13, b14, bbp⟩ := back_out
    obtain ⟨hs3, F3, hv3⟩ := stored _ st3 bm hm3
    have r3 : ∀ r v, wBack.S0.reg r = some v → reg st3.data r = v.eval env2 := fun r v hv ↦ hm3.regs r v hv
    have hc := hc3.1
    change (!(reg m2 .r14 == reg m2 .rbx)) = true at hc
    have hne : t + 1 ≠ c.stop := fun e ↦ by
      rw [h142, hbx2, e] at hc
      simp at hc
    exact next σ2 st3 {
      pc := hpc3
      ge := by omega
      lt := by omega
      rsp := r3 _ _ bsp
      rbx := (r3 _ _ bbx).trans hbx2
      r12 := by
        rw [r3 _ _ b12]
        show reg m2 .r12 = _
        rw [r2 .r12 (by simp), r1 _ _ g12]
        exact BitVec.add_zero _
      r13 := by
        rw [r3 _ _ b13]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show BitVec.ofNat 64 16 + reg m2 .r13 = _
        rw [r2 .r13 (by simp), r1 _ _ g13]
        show BitVec.ofNat 64 16 + reg st.data .r13 = _
        rw [A.r13, ← BitVec.ofNat_add]
        congr 1
        omega
      r14 := (r3 _ _ b14).trans h142
      rbp := by
        rw [r3 _ _ bbp]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        show BitVec.ofNat 64 24 + reg m2 .rbp = _
        rw [r2 .rbp (by simp), r1 _ _ gbp]
        show BitVec.ofNat 64 24 + reg st.data .rbp = _
        rw [A.rbp, ← BitVec.ofNat_add]
        congr 1
        omega
      df := hm3.df.trans hdf2
      push := fun j hj ↦ (A.push j hj).of_agree fun i hi ↦ by
        rw [show fB m0 + BitVec.ofNat 64 (32 + 8 * j) + BitVec.ofNat 64 i = fB m0 + BitVec.ofNat 64 (32 + 8 * j + i) from addr_ofNat_add ..]
        exact keep3 hs3 _ (by omega) (by omega)
      ret := fun j hj ↦ by
        rw [← ProverX64V3Clmul.Calib.frame_add 80 j]
        refine (keep3 hs3 _ (by omega) (by omega)).trans ?_
        rw [ProverX64V3Clmul.Calib.frame_add 80 j]
        exact A.ret j hj
      run := F3
      live := hl2.trans A.live
      done := done3 hs3 hv3 }
  · -- The last task.
    obtain ⟨hm3, hc3, hpc3⟩ := h'
    obtain ⟨bm, bsp, bpop⟩ := ret_out
    obtain ⟨hs3, F3, hv3⟩ := stored _ st3 bm hm3
    have r3 : ∀ r v, wBack.S1.reg r = some v → reg st3.data r = v.eval env2 := fun r v hv ↦ hm3.regs r v hv
    have hc := hc3.1
    change (!(reg m2 .r14 == reg m2 .rbx)) = false at hc
    have he : t + 1 = c.stop := by
      rw [h142, hbx2, Bool.not_eq_false', beq_iff_eq] at hc
      exact (ofNat_eq (by omega) (by omega) hc).symm
    have pop : ∀ j < 6, reg st3.data (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
      rw [r3 _ _ (bpop j hj)]
      show env2.load 0 (32 + 8 * j) 8 = _
      rw [load_of_wordAt' (env := env2) (r := 0) ((A.push j hj).of_agree fun i hi ↦ by
        rw [show fB m0 + BitVec.ofNat 64 (32 + 8 * j) + BitVec.ofNat 64 i = fB m0 + BitVec.ofNat 64 (32 + 8 * j + i) from addr_ofNat_add ..]
        exact keepF _ (by omega) (by omega)), ofNat_toNat_eq]
    have hst80 : StackOk m0 80 := ⟨by omega, g2, fun i hi ↦ mapped_of_scratchRet h.rt.1 (h.frm hi)⟩
    refine last st3 ⟨?_, ?_, fun g hg ↦ ?_, hm3.df.trans hdf2, ⟨σ2, F3, hl2.trans A.live⟩, fun u h1 h2 ↦ done3 hs3 hv3 u h1 (by omega)⟩
    · rw [hpc3]
      exact ProverX64V3Clmul.Calib.load_ret (F := 80) (m := m2) (rest := [(y.outA t, 24)]) hst80 fun j hj ↦ by
        rw [← ProverX64V3Clmul.Calib.frame_add 80 j]
        refine (keepF _ (by omega) (by omega)).trans ?_
        rw [ProverX64V3Clmul.Calib.frame_add 80 j]
        exact A.ret j hj
    · show reg st3.data .rsp = _
      rw [r3 _ _ bsp]
      exact ProverX64V3Clmul.Calib.frame_rsp (m0 := m0) (m := m2) (rest := [(y.outA t, 24)]) 80 8
    · cases g <;> simp [calleeSaved] at hg
      · exact pop 0 (by decide)
      · exact pop 5 (by decide)
      · exact pop 1 (by decide)
      · exact pop 2 (by decide)
      · exact pop 3 (by decide)
      · exact pop 4 (by decide)

/-- **A claim's run**: the values of its columns in the output, or the return of an allocation that failed. -/
theorem claim_run (G : ρ.Heap rt S') (hp : NativeRustcX64.Placed code k) {km kp kl kf kd : Nat} (hpe : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEval.code km)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp) (hpl : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (h : ClaimIn ρ rt y S S' σ c m0) :
    Eventually ρ.tr (fun st ↦ EvRet rt y S σ c m0 st ∨ ∃ s ∈ mleSites km kp, FailAt ρ s st) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have loop : ∀ (n t : Nat) (σc : RtState) (st : MachineState), c.stop - t = n → At19 k rt y S σ c m0 t σc st →
      Eventually ρ.tr (fun st ↦ EvRet rt y S σ c m0 st ∨ ∃ s ∈ mleSites km kp, FailAt ρ s st) st := by
    intro n
    induction n with
    | zero => intro t σc st hn A; have := A.lt; omega
    | succ n ih =>
      intro t σc st hn A
      exact turn G hp hpe hpp hpl hpf hpd h A (fun σ' st' A' ↦ ih (t + 1) σ' st' (by omega) A') (fun st' E ↦ .done _ (.inl E)) fun s hs st' hf ↦ .inr ⟨s, hs, hf⟩
  obtain ⟨g1, g2, g3, g4, g5⟩ := h.geo
  have hle := h.le
  have hlt := h.lt
  have hfew := h.few
  have num : ∀ {x : BitVec 64} {n : Nat}, x.toNat = n → x = BitVec.ofNat 64 n := fun {x n} h ↦ by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrsi := num h.rsi
  have hrdx := num h.rdx
  have cD : (y.data, [y.w.toNat]) ∈ y.chain := by simp [EvalsJob.chain]
  have oD : Ob y y.data 8 := by
    have := h.ob (o := 0) (n' := 8) (chain_mem cD) (by simp)
    rwa [show off y.data 0 = y.data from BitVec.add_zero _] at this
  have F0 : Frame rt σ σ (Wt y S c m0) (fun _ ↦ False) m0 m0 := .refl h.rt
  let env : Env := { Env.ofMachine m0 [(fB m0, 88), (y.data, 8)] (fun _ ↦ 0) 0 with roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨h.frame_kept F0, h.fnw⟩, ⟨h.ob_kept F0 oD, oD.1⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact h.frame_apart (by decide) fun i hi ↦ (h.objs _ (oD.2 i hi)).2.1
  have hm : Match env entS m0 :=
    match_ofMachine_ro (m := m0) (regions := [(fB m0, 88), (y.data, 8)]) (vars := fun _ ↦ 0) (ret := 0) (ro := [1]) (sregions := [88, 8])
      (known := [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by show reg m0 .rsp = rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofInt 64 80
          rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl, BitVec.sub_add_cancel]; rfl,
        by show reg m0 .rdi = y.data + BitVec.ofInt 64 0
           rw [h.rdi]; exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  have hlt' : BitVec.ult (reg m0 .rsi) (reg m0 .rdx) = true := by
    unfold BitVec.ult
    rw [h.rsi, h.rdx]
    exact decide_eq_true hlt
  refine G.acc.walk hp wEnt hwf (.of ⟨rwIn (h.frame_in G.acc _), roIn (by simp [env]) fun i hi ↦ h.rd _ _ (oD.2 i hi), trivial⟩) (by simp [AllOf, Stop.RetOk]) rfl hm
    ⟨fun _ h' ↦ ?_, fun st h' ↦ ?_, trivial⟩
  · have hc := h'.2.1.1
    change (!(BitVec.ult (reg m0 .rsi) (reg m0 .rdx))) = true at hc
    rw [hlt'] at hc
    exact absurd hc (by decide)
  obtain ⟨hm1, -, hpc1⟩ := h'
  obtain ⟨em, esp, ebx, e12, e13, e14, ebp⟩ := ent_out
  have r1 : ∀ r v, wEnt.S1.reg r = some v → reg st.data r = v.eval env := fun r v hv ↦ hm1.regs r v hv
  have hs1 : SameOutside m0.dmem st.data.dmem (InRange (fB m0 + BitVec.ofNat 64 0) 80) := fun q hq ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
      rw [em] at hw
      obtain ⟨hr, -, hwn⟩ := pushes_in w hw
      rw [hr] at hb
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [BitVec.add_zero, ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
      omega)
  have W1 : ∀ q, InRange (fB m0 + BitVec.ofNat 64 0) 80 q → Wt y S c m0 q := fun q hq ↦ .inl (h.low (by decide) hq)
  refine loop _ c.start σ st rfl {
    pc := hpc1
    ge := Nat.le_refl _
    lt := hlt
    rsp := r1 _ _ esp
    rbx := (r1 _ _ ebx).trans hrsi
    r12 := by
      rw [r1 _ _ e12]
      show env.load 1 0 8 = _
      rw [load_of_wordAt' (env := env) (r := 1) (h.keepW F0 oD (by decide) (h.word (i := 0) cD rfl)), ofNat_toNat_eq]
    r13 := by
      rw [r1 _ _ e13]
      show BinOp.apply .or .W64 (BinOp.apply .shl .W64 (reg m0 .rsi) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8) = _
      rw [hrsi, ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by decide) (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_or]
      congr 1
      have := Nat.shiftLeft_add_eq_or_of_lt (show 8 < 2 ^ 4 by decide) c.start
      rw [Nat.shiftLeft_eq] at this
      omega
    r14 := (r1 _ _ e14).trans hrdx
    rbp := by
      rw [r1 _ _ ebp]
      simp only [outS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg m0 .rsi * BitVec.ofNat 64 8 + reg m0 .rsi * BitVec.ofNat 64 8 * BitVec.ofNat 64 2 = _
      rw [hrsi, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 1
      omega
    df := hm1.df.trans h.df
    push := fun j hj ↦ wordAt_of_find (q := 0) (v := .reg (pushedAt j)) hm1 rfl (by omega) fun t ht ↦ by rw [em]; exact pushes_find j hj t ht
    ret := fun j hj ↦ hs1 _ fun hq ↦ by
      have := h.low (o := 0) (by decide) hq
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff g1, Sym.toNat_add_ofNat _ _ (by omega)] at this
      omega
    run := step F0 (h.walked F0 (hm1.kept_ro hwf) hs1 W1) W1
    live := rfl
    done := fun u h1 h2 ↦ absurd h1 (Nat.not_le_of_lt h2) }

end

end

#guard_axioms claim_run

end ProverAsm.Bus.X64.Table.Evals
