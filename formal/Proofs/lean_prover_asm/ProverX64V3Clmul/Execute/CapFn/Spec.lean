module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.AllocWalk
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCallees
public import ProverX64V3Clmul.Execute.CapFn.Values
public import ProverX64V3Clmul.Execute.CapFn.Walks
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
-- The walks' states, whose registers and writes the proofs read.
import all ProverX64V3Clmul.Execute.CapFn.Walks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `fallible_with_capacity` in a claim, x86v3clmul

`capFn`: hashbrown's `RawTableInner::fallible_with_capacity::<Global>`, called by a function that runs in a claim, as `AllocFn`: from
the entry with a capacity of at most `2^34` for entries of at most 64 bytes (`CapPre`), one segment end, the call of `malloc`, and
the return with the new table in the block that `malloc` gave (`CapPost`), or a stop on an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.CapFn

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.HashTable
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Hrk (word_written inRange_at apart_of_off inRange_off)
open ProverAsm.Runtime.Topo.HashSet (Fr fr wenv Win StackAt zero64 ne64 retsTo limOk aboveOk pushedOk poppedOk)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (HeapSeen BlocksIn)
open ProverX64V3Clmul.Std.AllocGlobal (code jumpTargets entryLabel)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **`fallible_with_capacity(out, size, capacity)`'s precondition** (RDI, RSI, RDX) in a claim: the 32 bytes at `out` are `W`'s, which is
data memory off the stack; a capacity of 1 to `2^34` for entries of at most 64 bytes. It takes no block. -/
structure CapPre [Host] (S : Nat) (_R W : BitVec 64 → Prop) (cs : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  stack : StackOk m S
  df : CallRule m
  got : HeapSeen m S
  noWrap : NoWrap (reg m .rdi) 32
  out : ∀ q, InRange (reg m .rdi) 32 q → W q
  own : ∀ q, W q → (m.dmem.get? q).isSome ∧ ¬ scratchRet m S q
  pos : 1 ≤ (reg m .rdx).toNat
  cap : (reg m .rdx).toNat ≤ 2 ^ 34
  size : (reg m .rsi).toNat ≤ 64
  none : cs = []

/-- **The new table of `n` buckets** for entries of `s` bytes in the block at `p`: the header at `out`, and `EMPTY` control bytes. -/
structure NewTab (d : DataMem) (out p : BitVec 64) (s n : Nat) : Prop where
  ptr : WordAt d out 8 (p + BitVec.ofNat 64 (ctrlOff s n)).toNat
  mask : WordAt d (out + 8#64) 8 (n - 1)
  growth : WordAt d (out + 16#64) 8 (capOf (n - 1))
  items : WordAt d (out + 24#64) 8 0
  align : p.toNat % 16 = 0
  ctrl : ∀ j < n + 16, d.get? (p + BitVec.ofNat 64 (ctrlOff s n + j)) = some ctrlEmpty

/-- **Its postcondition**: a new table of `n` buckets, which holds the capacity, in the only block. -/
def CapPost (m : MachineData) (cs' : List (BitVec 64 × Nat)) (m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ (p : BitVec 64) (n : Nat), cs' = [(p, nbN (reg m .rsi).toNat n)] ∧ BkOk (reg m .rdx).toNat n ∧
    NewTab m'.dmem (reg m .rdi) p (reg m .rsi).toNat n ∧ BlocksIn m'.dmem cs'

/-- The pushed registers: every callee-saved one. -/
def pu : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- **A state of the body**: the frame, and the function's own bytes as at the entry. -/
structure Body [Host] (S : Nat) (W : BitVec 64 → Prop) (m0 m : MachineData) : Prop where
  frm : Frm S 64 8 [] pu m0 m
  same : ∀ q, W q ∨ HeapGot q → m.dmem.get? q = m0.dmem.get? q
  rbx : reg m .rbx = reg m0 .rdi

/-- The environment of the walk to `malloc`. -/
abbrev E34 [Host] (k : Nat) (m0 : MachineData) (st : MachineState) : Env :=
  wenv 64 m0 [] [(gotAddr "malloc", 8)] st.data (Host.addrOf (k + 64)).toBitVec

/-- What the function's walk ends with. -/
abbrev End (m0 : MachineData) (cs' : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    (∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g) ∧ CapPost m0 cs' st.data

/-- The rest of the walk. -/
abbrev Go [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (R W : BitVec 64 → Prop) (m0 : MachineData) (stop : MachineState → Prop)
    (k : Nat) (bs : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  AllocGo rt S tb R W m0 (fun _ _ ↦ True) stop (End m0) k bs st

end

public section

section
variable [Host] {S : Nat} {R W : BitVec 64 → Prop} {m0 m : MachineData} {bs : List (BitVec 64 × Nat)}

theorem CapPre.offStack (h : CapPre S R W [] m0) {q : BitVec 64} (hq : W q ∨ HeapGot q) : ¬ scratchRet m0 S q := by
  rcases hq with hq | ⟨l, hl, hne, hq⟩
  · exact (h.own q hq).2
  · exact (h.got l hl hne).2.2 q hq

/-- `out`, in a state of the body. -/
theorem outRng (h : CapPre S R W [] m0) (hb : Body S W m0 m) : Rng S m0 m (AllocWr S W m0 bs) (reg m0 .rdi, 32) := by
  have hW : ∀ i < 32, W (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ h.out _ (inRange_at h.noWrap hi)
  refine ⟨⟨Nat.succ_pos _, fun i hi ↦ ?_, h.noWrap, fun i hi ↦ (h.own _ (hW i hi)).2⟩, fun q hq ↦ .inl (h.out q hq)⟩
  rw [hb.same _ (.inl (hW i hi))]
  exact (h.own _ (hW i hi)).1

end

section
variable [Host] {rt : Runtime} {S Sc k : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m0 : MachineData}
  {bs : List (BitVec 64 × Nat)} {stop : MachineState → Prop} {st : MachineState} {p : BitVec 64} {n : Nat}

/-- **After `memset`**: the header is written, and the function returns. -/
theorem at97 (hp : NativeRustcX64.Placed code k) (h : CapPre S R W [] m0) (hS : 64 ≤ S) (hb : Body S W m0 st.data)
    (hn : BkOk (reg m0 .rdx).toNat n) (hB : NewBlock S R W m0 [] st.data.dmem p (nbN (reg m0 .rsi).toNat n))
    (hal : p.toNat % 16 = 0) (hc : ∀ j < n + 16, st.data.dmem.get? (p + BitVec.ofNat 64 (ctrlOff (reg m0 .rsi).toNat n + j)) =
      some ctrlEmpty) (h12 : reg st.data .r12 = p + BitVec.ofNat 64 (ctrlOff (reg m0 .rsi).toNat n))
    (h15 : (reg st.data .r15).toNat = n - 1) (hbp : (reg st.data .rbp).toNat = capOf (n - 1))
    (hpc : st.pc = Host.addrOf (k + 97)) : Go rt S tb R W m0 stop 0 [(p, nbN (reg m0 .rsi).toNat n)] st := by
  have hw := outRng (bs := [(p, nbN (reg m0 .rsi).toNat n)]) h hb
  refine goWalk hp w97 (F := 64) (Ws := [(reg m0 .rdi, 32)]) (Rs := []) h.stack hS hb.frm.stk
    (fun w hw' ↦ by rw [List.mem_singleton] at hw'; exact hw' ▸ hw) (fun _ h ↦ nomatch h) (List.pairwise_singleton _ _)
    (fun _ _ _ h ↦ nomatch h) hpc (j := 0) (by decide +kernel) rfl ⟨rfl, rfl, trivial⟩ ⟨hb.frm.fm.rsp, ?_, trivial⟩ trivial
    (fun _ h ↦ nomatch h) trivial trivial [(1, 0, 32)] (b := 0) (by decide +kernel) rfl (by decide)
    fun lf hlf st1 hh hk hs hoff ↦ goEnd ?_
  · exact hb.rbx.trans (BitVec.add_zero _).symm
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc1⟩ := hh
  obtain ⟨e1, e2, e3, e4⟩ := hb.frm.fm.back hm rfl (by decide +kernel) rfl
    (fun r hr ↦ .inr (by cases r <;> first | (cases hr; done) | simp [pu])) hpc1
  have hreg : (wenv 64 m0 [(reg m0 .rdi, 32)] [] st.data (Host.addrOf (k + 0)).toBitVec).regions[1]? =
      some (reg m0 .rdi, 32) := rfl
  have w0 := word_written hm (o := 0) (n := 8) hreg (by decide) (v := .reg .r12) (by decide +kernel) (BitVec.isLt _)
  have w8 := word_written hm (o := 8) (n := 8) hreg (by decide) (v := .reg .r15) (by decide +kernel) (BitVec.isLt _)
  have w16 := word_written hm (o := 16) (n := 8) hreg (by decide) (v := .reg .rbp) (by decide +kernel) (BitVec.isLt _)
  have w24 := word_written hm (o := 24) (n := 8) hreg (by decide) (v := .lit 0) (by decide +kernel) (BitVec.isLt _)
  rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _,
    show (Sym.reg .r12).eval _ = reg st.data .r12 from rfl, h12] at w0
  rw [show (Sym.reg .r15).eval _ = reg st.data .r15 from rfl, h15] at w8
  rw [show (Sym.reg .rbp).eval _ = reg st.data .rbp from rfl, hbp] at w16
  refine ⟨e1, e2, e3, e4, p, n, rfl, hn, ⟨w0, w8, w16, w24, hal, fun j hj ↦ ?_⟩, fun b hb' ↦ ?_⟩
  · have hin := inRange_at (i := ctrlOff (reg m0 .rsi).toNat n + j) hB.noWrap (by unfold nbN; omega)
    have hnot := hB.off _ hin
    rw [hoff _ (fun hq ↦ hnot (allocRd_stk hq)) fun w hw' hq ↦ by
      obtain rfl := List.mem_singleton.mp hw'
      exact hnot (.inr (.inl (h.out _ hq)))]
    exact hc j hj
  · rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨hB.ne, hB.pos, fun i hi ↦ hk _ (hB.mapped i hi), hB.noWrap, hB.top⟩

/-- **After `malloc`**: its failure stops the run; else the control bytes are filled. -/
theorem at64 (hp : NativeRustcX64.Placed code k) (hstop : ∀ st, AllocAbort st → stop st) (h : CapPre S R W [] m0)
    (hbu : rt.budget ≤ Sc) (hS : 64 + Sc ≤ S) (hb : Body S W m0 st.data) (hn : BkOk (reg m0 .rdx).toNat n)
    (h13 : (reg st.data .r13).toNat = n) (h14 : (reg st.data .r14).toNat = n + 16)
    (hbp : reg st.data .rbp = BitVec.ofNat 64 (ctrlOff (reg m0 .rsi).toNat n))
    (hr : reg st.data .rax = 0 ∧ bs = [] ∧ Host.refuses ∨ NewBlock S R W m0 [] st.data.dmem (reg st.data .rax) (nbN (reg m0 .rsi).toNat n) ∧
      MallocAligned (nbN (reg m0 .rsi).toNat n) (reg st.data .rax) ∧ bs = [(reg st.data .rax, nbN (reg m0 .rsi).toNat n)])
    (hpc : st.pc = Host.addrOf (k + 64)) : Go rt S tb R W m0 stop 0 bs st := by
  have hS' : 64 ≤ S := by omega
  obtain ⟨hg, hkn⟩ := gotRng (S := S) (R := R) (W := W) (bs := bs) (l := "memset") (by decide) (by decide)
    (h.got "memset" (by decide) (by decide)) fun q hq ↦ hb.same q (.inr hq)
  refine goWalk hp w64 (F := 64) (Ws := []) (Rs := [(gotAddr "memset", 8)]) h.stack hS' hb.frm.stk (fun _ h ↦ nomatch h)
    (fun r hr' ↦ by rw [List.mem_singleton] at hr'; exact hr' ▸ hg) .nil (fun _ h ↦ nomatch h) hpc (j := 97) (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ ⟨hb.frm.fm.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw i hi ↦ by
      rw [List.mem_singleton] at hw; subst hw; exact hkn i hi) trivial trivial [(0, 0, 8)] (b := 8)
    (by decide +kernel) (by decide +kernel) (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- `malloc` failed: `handle_alloc_error`.
    obtain ⟨hm, hcn, hpc1⟩ := hh
    have href : Host.refuses := by
      refine hr.elim (·.2.2) fun e ↦ absurd ?_ e.1.1
      have h0 := hcn.1
      simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply] at h0
      exact h0
    have hf1 := hb.frm.next (Ws := []) h.stack hS' (fun _ h ↦ nomatch h) hm hk hs (b := 8) rfl (by decide +kernel) (d' := 8) rfl
    refine goWalk hp w109 (F := 64) (Ws := []) (Rs := []) h.stack hS' hf1.stk (fun _ h ↦ nomatch h) (fun _ h ↦ nomatch h) .nil
      (fun _ h ↦ nomatch h) hpc1 (j := 113) (by decide +kernel) rfl ⟨rfl, trivial⟩ ⟨hf1.fm.rsp, trivial⟩ trivial
      (fun _ h ↦ nomatch h) trivial trivial [(0, 0, 8)] (b := 8) (by decide +kernel) (by decide +kernel) (by decide)
      fun lf hlf st2 hh _ _ _ ↦ goStop (hstop _ ?_)
    rw [List.mem_singleton] at hlf
    subst hlf
    exact .of_alloc hh.2.2.1 href
  · rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc, hpc1⟩ := hh
    have hne : reg st.data .rax ≠ 0 := ne64 (a := .reg .rax) hc.1
    obtain ⟨hB, hal, rfl⟩ := hr.resolve_left fun h0 ↦ hne h0.1
    have hf1 := hb.frm.next (Ws := []) h.stack hS' (fun _ h ↦ nomatch h) hm hk hs (b := 8) rfl (by decide +kernel) (d' := 0) rfl
    obtain ⟨⟨e, he, he2, he62⟩, -, -⟩ := id hn
    have hn0 : 0 < n := he ▸ Nat.two_pow_pos e
    have hcapv := cap_val (b := reg st.data .r13) (x := (reg m0 .rdx).toNat) (by rw [h13]; exact hn)
    rw [h13] at hcapv
    have hdi : reg st1.data .rdi = reg st.data .rax + BitVec.ofNat 64 (ctrlOff (reg m0 .rsi).toNat n) := by
      refine (hm.regs .rdi (.bin .add .W64 (.reg .rbp) (.reg .rax)) rfl).trans (add64.trans ?_)
      show reg st.data .rbp + reg st.data .rax = _
      rw [hbp, BitVec.add_comm]
    have hdx : (reg st1.data .rdx).toNat = n + 16 := (congrArg BitVec.toNat (hm.regs .rdx (.reg .r14) rfl)).trans h14
    have hnw := hB.noWrap
    have hN : nbN (reg m0 .rsi).toNat n = ctrlOff (reg m0 .rsi).toNat n + n + 16 := rfl
    have hblk : ∀ j < n + 16, InRange (reg st.data .rax) (nbN (reg m0 .rsi).toNat n)
        (reg st1.data .rdi + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [hdi, addr_add]
      exact inRange_at hnw (by omega)
    have hnwd : NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat := by
      rw [hdx, hdi]
      unfold NoWrap at hnw ⊢
      have := hB.top
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := ctrlOff _ _) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have hrng : Rng S m0 st1.data (AllocWr S W m0 [(reg st.data .rax, nbN (reg m0 .rsi).toNat n)])
        (reg st1.data .rdi, (reg st1.data .rdx).toNat) := by
      refine ⟨⟨by simp only; omega, fun j hj ↦ ?_, hnwd, fun j hj hq ↦ ?_⟩, fun q hq ↦ ?_⟩
      · simp only at hj ⊢
        rw [hdi, addr_add]
        exact hk _ (hB.mapped _ (by omega))
      · simp only at hj hq
        exact hB.off _ (hblk j (by omega)) (allocRd_stk hq)
      · obtain ⟨j, hj, rfl⟩ := inRange_off hq
        exact .inr (.inr ⟨_, List.mem_singleton_self _, hblk j (by omega)⟩)
    refine goMemset hf1 h.stack hbu hS (by call_rule hf1.fm.df) (by decide +kernel) hpc1.1 hrng fun st2 hpc2 hreg hf2 hfill hk2 hoff2 ↦ ?_
    have hthru : ∀ q, ¬ scratchRet m0 S q → ¬ InRange (reg st.data .rax) (nbN (reg m0 .rsi).toNat n) q →
        st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦ by
      refine (hoff2 q h1 fun w hw hq ↦ h2 ?_).trans (hoff q h1 fun _ h ↦ nomatch h)
      rw [List.mem_singleton] at hw
      subst hw
      obtain ⟨j, hj, rfl⟩ := inRange_off hq
      exact hblk j (by simp only at hj; omega)
    refine at97 hp h hS' ⟨hf2, fun q hq ↦ ?_, ?_⟩ hn ⟨hB.ne, hB.pos, fun i hi ↦ hk2 _ (hk _ (hB.mapped i hi)), hnw, hB.top,
      hB.off, hB.size, hB.hole, hB.got⟩ (hal 4 (by decide) (by omega)) (fun j hj ↦ ?_) ?_ ?_ ?_ (hpc2.trans hpc1.2)
    · refine (hthru q (h.offStack hq) fun hq' ↦ hB.off q hq' ?_).trans (hb.same q hq)
      exact hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h)))
    · exact ((hreg .rbx rfl).trans (hm.regs .rbx (.reg .rbx) rfl)).trans hb.rbx
    · have := hfill j (by omega)
      rw [hdi, addr_add, show reg st1.data .rsi = BitVec.ofNat 64 255 from hm.regs .rsi (.lit 255) rfl] at this
      exact this
    · refine (hreg .r12 rfl).trans ((hm.regs .r12 (.bin .add .W64 (.reg .rbp) (.reg .rax)) rfl).trans (add64.trans ?_))
      show reg st.data .rbp + reg st.data .rax = _
      rw [hbp, BitVec.add_comm]
    · refine (congrArg BitVec.toNat ((hreg .r15 rfl).trans
        (hm.regs .r15 (.bin .add .W64 (.reg .r13) (.lit 18446744073709551615)) rfl))).trans hcapv.2
    · exact (congrArg BitVec.toNat ((hreg .rbp rfl).trans (hm.regs .rbp (capS (.reg .r13)) rfl))).trans hcapv.1

/-- **The allocation**, from the bucket count in R13. -/
theorem at34 (hp : NativeRustcX64.Placed code k) (hstop : ∀ st, AllocAbort st → stop st) (h : CapPre S R W [] m0)
    (hbu : rt.budget ≤ Sc) (hS : 64 + Sc ≤ S) (hb : Body S W m0 st.data) (hsi : reg st.data .rsi = reg m0 .rsi)
    (hn : BkOk (reg m0 .rdx).toNat (reg st.data .r13).toNat)
    (hpc : st.pc = Host.addrOf (k + 34)) : Go rt S tb R W m0 stop 1 [] st := by
  have hS' : 64 ≤ S := by omega
  obtain ⟨hg, hkn⟩ := gotRng (S := S) (R := R) (W := W) (bs := []) (l := "malloc") (by decide) (by decide)
    (h.got "malloc" (by decide) (by decide)) fun q hq ↦ hb.same q (.inr hq)
  generalize hN : (reg st.data .r13).toNat = n at hn
  obtain ⟨⟨e, he, he2, -⟩, -, hle⟩ := id hn
  have hcap := h.cap
  have hsz := h.size
  have hn0 : 0 < n := he ▸ Nat.two_pow_pos e
  have hn36 : n ≤ 2 ^ 37 := by omega
  have hmul : (reg m0 .rsi).toNat * n ≤ 64 * 2 ^ 37 := Nat.mul_le_mul hsz hn36
  have hoffle : ctrlOff (reg m0 .rsi).toNat n ≤ 64 * 2 ^ 37 + 15 := by unfold ctrlOff; omega
  refine goWalk hp w34 (F := 64) (Ws := []) (Rs := [(gotAddr "malloc", 8)]) h.stack hS' hb.frm.stk (fun _ h ↦ nomatch h)
    (fun r hr' ↦ by rw [List.mem_singleton] at hr'; exact hr' ▸ hg) .nil (fun _ h ↦ nomatch h) hpc (j := 64) (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ ⟨hb.frm.fm.rsp, trivial⟩ ⟨rfl, trivial⟩ (fun w hw i hi ↦ by
      rw [List.mem_singleton] at hw; subst hw; exact hkn i hi) trivial trivial [(0, 0, 8)] (b := 8)
    (by decide +kernel) (by decide +kernel) (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  -- The values of the sizes.
  have es : ((Sym.reg .rsi).eval (E34 k m0 st)).toNat =
      (reg m0 .rsi).toNat := congrArg BitVec.toNat hsi
  have en : ((Sym.reg .r13).eval (E34 k m0 st)).toNat = n := hN
  have ex := x_val es en (by omega)
  have en' := n_val en (by omega)
  have et := t_val es en (by omega) (by omega) (by omega)
  have em := mul_val es en (by omega)
  have hnb : nbN (reg m0 .rsi).toNat n = ctrlOff (reg m0 .rsi).toNat n + n + 16 := rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the product overflows: dead
    exact absurd ((mulC_of (x := (Sym.reg .rsi).eval (E34 k m0 st)) (by rw [es, en]; omega)).symm.trans hh.2.1.1) (by decide)
  · exact absurd ((gt_of (n := 18446744073709551600) (by decide) (by rw [em]; omega)).symm.trans hh.2.1.1) (by decide)
  · -- a layout of 0 bytes: dead
    have h1 := congrArg BitVec.toNat (zero64 (a := tS (.reg .rsi) (.reg .r13)) hh.2.1.1)
    rw [et] at h1
    exact absurd h1 (by show ¬ nbN _ _ = 0; omega)
  · -- a layout below 16 bytes: dead
    have h1 := of_decide_eq_true ((le_eval (x := tS (.reg .rsi) (.reg .r13)) (y := .lit 15)).symm.trans hh.2.1.1)
    rw [et] at h1
    exact absurd h1 (by show ¬ nbN _ _ ≤ 15; omega)
  · -- `malloc`
    obtain ⟨hm, -, hpc1⟩ := hh
    have hf1 := hb.frm.next (Ws := []) h.stack hS' (fun _ h ↦ nomatch h) hm hk hs (b := 8) rfl (by decide +kernel) (d' := 0) rfl
    have hdi : (reg st1.data .rdi).toNat = nbN (reg m0 .rsi).toNat n :=
      (congrArg BitVec.toNat (hm.regs .rdi (tS (.reg .rsi) (.reg .r13)) rfl)).trans et
    refine goMalloc hf1 h.stack hbu hS (by call_rule hf1.fm.df) (by decide +kernel) hpc1.1 (by omega) fun st2 bs' hpc2 hreg hf2 hsame hr ↦ ?_
    rw [hdi] at hr
    refine at64 hp hstop h hbu hS ⟨hf2, fun q hq ↦ ?_, ?_⟩ hn ?_ ?_ ?_ hr (hpc2.trans hpc1.2)
    · refine (hsame q ?_ (h.offStack hq)).trans ((hoff q (h.offStack hq) fun _ h ↦ nomatch h).trans (hb.same q hq))
      exact hq.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inl h)))
    · exact ((hreg .rbx rfl).trans (hm.regs .rbx (.reg .rbx) rfl)).trans hb.rbx
    · exact (congrArg BitVec.toNat ((hreg .r13 rfl).trans (hm.regs .r13 (.reg .r13) rfl))).trans hN
    · exact (congrArg BitVec.toNat ((hreg .r14 rfl).trans (hm.regs .r14 (nS (.reg .r13)) rfl))).trans en'
    · exact ((hreg .rbp rfl).trans (hm.regs .rbp (xS (.reg .rsi) (.reg .r13)) rfl)).trans (eq_ofNat ex)
  · -- the layout overflows: dead
    have h1 : (gtS (tS (.reg .rsi) (.reg .r13)) 9223372036854775792).eval (E34 k m0 st) = false :=
      gt_of (by decide) (by rw [et]; omega)
    have h2 : (SBool.cmp .addC .W64 (xS (.reg .rsi) (.reg .r13)) (nS (.reg .r13))).eval (E34 k m0 st) = false :=
      addC_of (by rw [ex, en']; omega)
    exact absurd ((layout_of h1 h2).symm.trans hh.2.1.1) (by decide)

/-- **`fallible_with_capacity` in a claim**, with one segment end, the call of `malloc`. -/
theorem capFn (hp : NativeRustcX64.Placed code k) (hS : rt.budget + 64 ≤ S) (hstop : ∀ st, AllocAbort st → stop st) :
    AllocFn rt S tb stop 1 (Kraken.label! entryLabel) (CapPre S) CapPost := by
  intro R W cs m0 h
  obtain rfl := h.none
  have hS' : 64 ≤ S := by omega
  have hcap := h.cap
  have hstk : StackAt S m0 m0 := fun p hp ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped h.stack hp
  show Go rt S tb R W m0 stop 1 [] _
  refine goWalk (st := ⟨m0, Kraken.label! entryLabel⟩) hp w0 (F := 64) (Ws := []) (Rs := []) h.stack hS' hstk (fun _ h ↦ nomatch h)
    (fun _ h ↦ nomatch h) .nil (fun _ h ↦ nomatch h) (hp.label (j := 0) rfl) (j := 0) (by decide +kernel) rfl ⟨rfl, trivial⟩
    ⟨?_, trivial⟩ trivial (fun _ h ↦ nomatch h) trivial trivial [(0, 8, 64)] (b := 64) (by decide +kernel) (by decide +kernel)
    (by decide) fun lf hlf st1 hh hk hs hoff ↦ ?_
  · show rspOf m0 = _
    exact ((eval_ptr (sz := 72) rfl 64).trans (BitVec.sub_add_cancel _ _)).symm
  have body : ∀ {S1 : SState}, Match (wenv 64 m0 [] [] m0 (Host.addrOf (k + 0)).toBitVec) S1 st1.data →
      S1.reg .rsp = some (.ptr 0 8) → pushedOk 64 pu S1 = true → S1.reg .rbx = some (.reg .rdi) → Body S W m0 st1.data :=
    fun hm h1 h2 h3 ↦ ⟨⟨Fr.start (Ws := []) h.stack hS' (fun _ h ↦ nomatch h) h.df.df hm hs (by decide +kernel) h1 h2 rfl,
      fun p hp ↦ hk p (hstk p hp)⟩, fun q hq ↦ hoff q (h.offStack hq) (fun _ h ↦ nomatch h), hm.regs .rbx _ h3⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · -- a capacity of `2^61` or more: dead
    have h2 : ((Sym.bin .shr .W64 (.reg .rdx) (.lit 61)).eval
        (wenv 64 m0 [] [] m0 (Host.addrOf (k + 0)).toBitVec)) = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      refine (shr_nat (reg m0 .rdx) (n := 61) (by decide)).trans ?_
      exact Nat.div_eq_of_lt (by omega)
    have h1 : (!CmpOp.apply .eq .W64 ((Sym.bin .shr .W64 (.reg .rdx) (.lit 61)).eval
        (wenv 64 m0 [] [] m0 (Host.addrOf (k + 0)).toBitVec)) (BitVec.ofNat 64 0)) = true := hh.2.1.1
    rw [h2] at h1
    exact absurd h1 (by decide)
  · obtain ⟨hm, hc, hpc1⟩ := hh
    have h15 := nult_true (a := .reg .rdx) (n := 15) (by decide) hc.2.1
    refine at34 hp hstop h (Nat.le_refl _) (by omega) (body hm rfl (by decide +kernel) rfl) (hm.regs .rsi (.reg .rsi) rfl) ?_ hpc1
    rw [show reg st1.data .r13 = _ from hm.regs .r13 (bigS (.reg .rdx)) rfl]
    exact big_ok (x := .reg .rdx) h15 (by show (reg m0 .rdx).toNat < _; omega)
  · obtain ⟨hm, hc, hpc1⟩ := hh
    have h15 := nult_false (a := .reg .rdx) (n := 15) (by decide) hc.1
    refine at34 hp hstop h (Nat.le_refl _) (by omega) (body hm rfl (by decide +kernel) rfl) (hm.regs .rsi (.reg .rsi) rfl) ?_ hpc1
    rw [show reg st1.data .r13 = _ from hm.regs .r13 (smallS (.reg .rdx)) rfl]
    exact small_ok (x := reg m0 .rdx) h.pos h15

#guard_axioms capFn

end

end

end ProverX64V3Clmul.Execute.CapFn
