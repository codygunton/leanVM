module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.HashSet.Values
public import ProverAsm.Runtime.X64.Topology.Read.FinishGrowWalks
public import ProverAsm.Runtime.X64.Topology.Str.Kit
public import ProverAsm.Runtime.X64.CallRule
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Read.FinishGrowWalks
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `RawVecInner::finish_grow` of `std` meets its contract, for bytes

`Entry` is the contract's precondition, `Mid` the state after the prologue and after a call. `callR` and `callM` are the
calls of `realloc` and `malloc`, each with what the function does after it: `ret_fail` for a null pointer, `ret_ok` for
a new block. No condition on the size is needed: the code's overflow test only leads to its failure return.
-/

namespace ProverAsm.Runtime.Topo.FinishGrow

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FinishGrowStd (code jumpTargets)

@[expose] public section

/-- The buffer's block. -/
abbrev Take (m0 : MachineData) : List Blk := bufBlk (reg m0 .rdx) (reg m0 .rsi).toNat

/-- The range the function writes. -/
def Ws (m0 : MachineData) : List Blk := [(reg m0 .rdi, 24)]

/-- The ranges it only reads. -/
def Rs [Kraken.Labels] : List Blk := [(gotAddr "realloc", 8), (gotAddr "malloc", 8)]

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 24 p

/-- The pushed registers. -/
def pu : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

/-- **The entry**: the contract's precondition, `R` the other live blocks. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData) :
    Prop where
  ok : CallOk rt S σ0 (Take m0) m0
  live : σ0.live.Perm (Take m0 ++ R)
  out : OutOk σ0 S m0 (reg m0 .rdi) 24
  off : ∀ i < 24, ¬ InBlks (Take m0) (reg m0 .rdi + BitVec.ofNat 64 i)
  pos : 0 < (reg m0 .rcx).toNat
  le : (reg m0 .rsi).toNat ≤ (reg m0 .rcx).toNat
  r8 : reg m0 .r8 = 1#64
  r9 : reg m0 .r9 = 1#64

/-- **The state after the prologue**, holding the blocks `L`; `ex` further words of the frame. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 : MachineData)
    (σ : RtState) (L : List Blk) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop where
  body : Body rt σ0 (Take m0) (Wr S m0) R m0 σ L m
  frame : Fr 80 8 ex pu [] m0 m
  rbp : reg m .rbp = fr 80 m0 + 72#64
  rbx : reg m .rbx = reg m0 .rdi
  r13 : reg m .r13 = 1#64
  r14 : reg m .r14 = reg m0 .rcx

/-- **The state before a call**: the buffer's bytes as they were. -/
structure Pre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (R : List Blk) (m0 m : MachineData) : Prop
    extends Mid rt S σ0 R m0 σ0 (Take m0) [] m where
  r8 : reg m .r8 = 1#64
  r15 : reg m .r15 = reg m0 .rdx
  old : ∀ p, InBlks (Take m0) p → m.dmem.get? p = m0.dmem.get? p

/-- A walk's environment. -/
abbrev envG [Host] (k j : Nat) (m0 m : MachineData) : Env := wenv 80 m0 (Ws m0) Rs m (Host.addrOf (k + j)).toBitVec

/-- What the function's run reaches: the contract's return. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    (WordAt st.data.dmem (reg m0 .rdi) 8 1 ∧
      Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) (Take m0) (Take m0) m0 st.data ∧
      ∃ a : BitVec 64, WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 a.toNat ∧ (a = 0 → 2 ^ 63 ≤ (reg m0 .rcx).toNat)) ∨
    ∃ q, WordAt st.data.dmem (reg m0 .rdi) 8 0 ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 q.toNat ∧
      WordAt st.data.dmem (reg m0 .rdi + 16#64) 8 (reg m0 .rcx).toNat ∧
      Eff rt S σ0 σ' (InRange (reg m0 .rdi) 24) (Take m0) [(q, (reg m0 .rcx).toNat)] m0 st.data ∧
      BytesAt st.data.dmem q (NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) (reg m0 .rsi).toNat)

end

public section

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {R L : List Blk} {m0 m : MachineData}
  {ex : List (Nat × BitVec 64)}

theorem Entry.pre (he : Entry rt S σ0 R m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Entry.wr (he : Entry rt S σ0 R m0) : WrOk σ0 (Take m0) m0 (Wr S m0) := WrOk.of he.ok he.out he.off

/-- The result's bytes. -/
theorem out_win (he : Entry rt S σ0 R m0) (hk : KeptOff (Zone σ0 (Take m0) m0) m0.dmem m.dmem) : ∀ w ∈ Ws m0, Win S m0 m w := fun w hw ↦ by
  rw [Ws, List.mem_singleton] at hw
  subst hw
  exact caller_kept hk he.out.1 he.off (Nat.succ_pos _)

/-- A slot of the runtime's. -/
theorem slot_win (he : Entry rt S σ0 R m0) (hk : KeptOff (Zone σ0 (Take m0) m0) m0.dmem m.dmem) {l : Label} (hl : l ∈ runtimeSyms) :
    Win S m0 m (gotAddr l, 8) := by
  exact HashSet.slot_taken hk he.ok hl

theorem rs_syms {r : Blk} (hr : r ∈ Rs) : ∃ l ∈ runtimeSyms, r = (gotAddr l, 8) := by
  simp only [Rs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨"realloc", by simp [runtimeSyms], rfl⟩
  · exact ⟨"malloc", by simp [runtimeSyms], rfl⟩

theorem env_wf (he : Entry rt S σ0 R m0) (hS : 80 ≤ S) (hk : KeptOff (Zone σ0 (Take m0) m0) m0.dmem m.dmem) {j : Nat} :
    (envG k j m0 m).WFRo := by
  refine wenv_wf he.pre.1 hS (stack_kept hk he.pre he.ok.2.2) (fun r hr ↦ ?_) (List.pairwise_singleton _ _) fun w hw r hr ↦ ?_
  · rcases List.mem_append.mp hr with hr | hr
    · exact out_win he hk r hr
    · obtain ⟨l, hl, rfl⟩ := rs_syms hr
      exact slot_win he hk hl
  · obtain ⟨l, hl, rfl⟩ := rs_syms hr
    rw [Ws, List.mem_singleton] at hw
    subst hw
    exact (apart_of_off (Nat.succ_pos 7) (Nat.succ_pos 23) (slot_win he hk hl).2.2.1 he.out.1.2.1 fun i hi ↦
      he.out.2 l hl i hi).symm

/-- **A walk of the function.** -/
theorem walk (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 R m0) (hS : 80 ≤ S) {st : MachineState}
    (hB : Body rt σ0 (Take m0) (Wr S m0) R m0 σ L st.data) {i : Nat} (j : Nat) {regs : List (Reg64 × Sym)}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (cut regs) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (envG k j m0 st.data)) regs)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st' : MachineState, lf.Holds (envG k j m0 st.data) k st' →
      Kept st.data.dmem st'.data.dmem → SameOutside st.data.dmem st'.data.dmem (InLim (envG k j m0 st.data) lim) →
      Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st := by
  refine wstep hp hw (env_wf he hS hB.kept) hpc hj rfl ⟨rfl, rfl, rfl, rfl, trivial⟩ hr ⟨rfl, rfl, trivial⟩
    (fun w hw ↦ ?_) trivial trivial lim hlim fun lf hlf ↦ mem_of_allOf cont hlf
  have hs : ∀ l ∈ runtimeSyms, ∀ i < 8, st.data.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.label! l).toBitVec i) := fun l hl ↦ by
    refine WordAt.bytes ?_
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (hB.at_.2.2.1 l hl).1
  simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hs "realloc" (by simp [runtimeSyms])
  · exact hs "malloc" (by simp [runtimeSyms])

/-- A walk's writes keep the state. -/
theorem body_leaf (he : Entry rt S σ0 R m0) (hS : 80 ≤ S) (hB : Body rt σ0 (Take m0) (Wr S m0) R m0 σ L m)
    {m1 : MachineData} {j b : Nat} (hk : Kept m.dmem m1.dmem) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside m.dmem m1.dmem (InLim (envG k j m0 m) lim)) (hl : limOk b [24] lim = true) (hb : b ≤ 80) :
    Body rt σ0 (Take m0) (Wr S m0) R m0 σ L m1 :=
  hB.leaf he.wr he.pre.1 hS (out_win he hB.kept) hk hs hl hb (fun _ h ↦ .inl h) fun w hw p hp ↦ by
    rw [Ws, List.mem_singleton] at hw
    subst hw
    exact .inl (.inr hp)

/-- A walk's writes miss the blocks. -/
theorem blk_keep (he : Entry rt S σ0 R m0) (hS : 80 ≤ S)
    {m1 : MachineData} {j b : Nat} {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside m.dmem m1.dmem (InLim (envG k j m0 m) lim)) (hl : limOk b [24] lim = true) (hb : b ≤ 80)
    {p : BitVec 64} (hz : Zone σ0 (Take m0) m0 p) : m1.dmem.get? p = m.dmem.get? p := hs p fun hp ↦ by
  rcases inLim hl hp with h | ⟨w, hw, h⟩
  · have h1 := he.pre.1.1
    refine (he.wr.1 p (.inl ((scratch_iff h1).mpr ?_))).2 hz
    rw [fr_toNat he.pre.1 hS] at h
    omega
  · rw [Ws, List.mem_singleton] at hw
    subst hw
    exact (he.wr.1 p (.inr ((Sym.inRange_iff he.out.1.2.1).mpr h))).2 hz

omit [Host] in
theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ [] ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu]

/-- The word a return leaf writes to the result. -/
theorem out_word {S1 : SState} {m1 : MachineData} {j : Nat} (hm : Match (envG k j m0 m) S1 m1) (o : Nat) {v : Sym}
    {x : BitVec 64} (ho : o + 8 ≤ 24)
    (hw : ((List.range 8).all fun i ↦ findWrite 1 (o + i) S1.mem == some (v, i)) = true)
    (hv : v.eval (envG k j m0 m) = x) : WordAt m1.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 x.toNat := by
  have := word_written hm (r := 1) (b := reg m0 .rdi) (sz := 24) rfl ho (v := v)
    (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
    (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  rwa [hv] at this

/-- **The failure return** after a call: the buffer's block is still there, and the alignment is `1`. -/
theorem ret_fail (he : Entry rt S σ0 R m0) (hS : 80 ≤ S) {st st' : MachineState}
    (hM : Mid rt S σ0 R m0 σ (Take m0) [(16, 1#64)] st.data) {lf : Leaf} (h : lf.Holds (envG k 0 m0 st.data) k st')
    (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (InLim (envG k 0 m0 st.data) [(1, 0, 24)]))
    (h1 : lf.stop = .ret (.load 0 80 8)) (h2 : lf.S.reg .rsp = some (.ptr 0 ((80 + 8 : Nat) : Int)))
    (h3 : poppedOk pu lf.S = true)
    (h4 : ((List.range 8).all fun i ↦ findWrite 1 (0 + i) lf.S.mem == some (.reg .r13, i)) = true)
    (h5 : ((List.range 8).all fun i ↦ findWrite 1 (8 + i) lf.S.mem == some (.load 0 16 8, i)) = true) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st' := by
  obtain ⟨hm, -, hpc⟩ := h
  rw [h1] at hpc
  obtain ⟨g1, g2, g3, g4⟩ := hM.frame.back hm h2 h3 rfl saved_all hpc
  have hB := body_leaf (b := 0) he hS hM.body hk hs rfl (by decide)
  have w0 := out_word hm 0 (x := 1#64) (by decide) h4 hM.r13
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  exact .done _ ⟨g1, g2, σ, .inl ⟨w0, hB.eff he.live (List.Perm.refl _) (fun _ h ↦ h) g3 g4, 1#64,
    out_word hm 8 (by decide) h5 (hM.frame.load (List.mem_append_left _ (List.mem_singleton_self _))),
    fun h ↦ absurd h (by decide)⟩⟩

/-- **The return with a new block** `q` that holds the old bytes. -/
theorem ret_ok (he : Entry rt S σ0 R m0) (hS : 80 ≤ S) {st st' : MachineState} {q : BitVec 64}
    (hM : Mid rt S σ0 R m0 σ [(q, (reg m0 .rcx).toNat)] ex st.data) (hq : reg st.data .rax = q)
    (hb : BytesAt st.data.dmem q (NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) (reg m0 .rsi).toNat)) {lf : Leaf}
    (h : lf.Holds (envG k 0 m0 st.data) k st') (hk : Kept st.data.dmem st'.data.dmem)
    (hs : SameOutside st.data.dmem st'.data.dmem (InLim (envG k 0 m0 st.data) [(1, 0, 24)]))
    (h1 : lf.stop = .ret (.load 0 80 8)) (h2 : lf.S.reg .rsp = some (.ptr 0 ((80 + 8 : Nat) : Int)))
    (h3 : poppedOk pu lf.S = true)
    (h4 : ((List.range 8).all fun i ↦ findWrite 1 (0 + i) lf.S.mem == some (.lit 0, i)) = true)
    (h5 : ((List.range 8).all fun i ↦ findWrite 1 (8 + i) lf.S.mem == some (.reg .rax, i)) = true)
    (h6 : ((List.range 8).all fun i ↦ findWrite 1 (16 + i) lf.S.mem == some (.reg .r14, i)) = true) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st' := by
  obtain ⟨hm, -, hpc⟩ := h
  rw [h1] at hpc
  obtain ⟨g1, g2, g3, g4⟩ := hM.frame.back hm h2 h3 rfl saved_all hpc
  have hB := body_leaf (b := 0) he hS hM.body hk hs rfl (by decide)
  have w0 := out_word hm 0 (x := 0#64) (by decide) h4 rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have hqn : NoWrap q (reg m0 .rcx).toNat := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live (List.mem_singleton_self _))).2.1
  refine .done _ ⟨g1, g2, σ, .inr ⟨q, w0, out_word hm 8 (by decide) h5 hq, out_word hm 16 (by decide) h6 hM.r14,
    hB.eff he.live (List.Perm.refl _) (fun _ h ↦ h) g3 g4, fun i hi ↦ ?_⟩⟩
  have hi' : i < (reg m0 .rcx).toNat := by
    have h7 := he.le
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
    omega
  rw [blk_keep (b := 0) he hS hs rfl (by decide)
    (hM.body.zone _ ⟨_, List.mem_singleton_self _, inRange_at hqn hi'⟩)]
  exact hb i hi

/-- **After the call of an allocation function** at `m1`: the state it leaves. -/
theorem mid_call (he : Entry rt S σ0 R m0) (hS : 80 + S0 ≤ S) {m1 m2 : MachineData}
    (hB : Body rt σ0 (Take m0) (Wr S m0) R m0 σ0 (Take m0) m1) (hF : Fr 80 0 [(16, 1#64)] pu [] m0 m1)
    (h1 : reg m1 .rbp = fr 80 m0 + 72#64) (h2 : reg m1 .rbx = reg m0 .rdi) (h3 : reg m1 .r13 = 1#64)
    (h4 : reg m1 .r14 = reg m0 .rcx) {gv : List Blk} (e : Eff rt S0 σ0 σ NoG (Take m0) gv m1 m2)
    (hsp : rspOf m2 = rspOf m1 + 8#64) : Mid rt S σ0 R m0 σ gv [(16, 1#64)] m2 := by
  have hrsp : rspOf m1 = fr 80 m0 := hF.rsp.trans (BitVec.add_zero _)
  have hs := e.post.1.1
  have hB2 := hB.call e (L' := []) (by rw [List.append_nil]) fun p hp ↦ hp.elim (fun h ↦ h.elim) fun h ↦ by
    have h5 := he.pre.1.1
    have h6 : (rspOf m1).toNat = (rspOf m0).toNat - 80 := by rw [hrsp]; exact fr_toNat he.pre.1 (by omega)
    rw [scratch_iff (by omega)] at h
    exact .inl (.inl ((scratch_iff h5).mpr (by omega)))
  rw [List.append_nil] at hB2
  refine ⟨hB2, hF.call (b := 8) e.post.1.1 hsp e.df e.post.2.2.2.1 (by decide) (fun o h8 ho ↦ ?_) rfl,
    (hs .rbp rfl).trans h1,
    (hs .rbx rfl).trans h2, (hs .r13 rfl).trans h3, (hs .r14 rfl).trans h4⟩
  exact call_avoid hB he.pre he.ok.2.2 hrsp hS (fun _ h ↦ h) h8 ho fun h ↦ h

/-- A call leaf: the state at the callee's entry. -/
theorem at_call (he : Entry rt S σ0 R m0) (hS : 80 + S0 ≤ S) {st st1 : MachineState}
    (hM : Pre rt S σ0 R m0 st.data) {j : Nat} {S1 : SState} (hm : Match (envG k j m0 st.data) S1 st1.data)
    (hk : Kept st.data.dmem st1.data.dmem)
    (hs : SameOutside st.data.dmem st1.data.dmem (InLim (envG k j m0 st.data) [(0, 0, 32)]))
    (h1 : S1.reg .rsp = some (.ptr 0 ((0 : Nat) : Int)))
    (h2 : ((List.range 8).all fun i ↦ findWrite 0 (16 + i) S1.mem == some (.lit 1, i)) = true) :
    Body rt σ0 (Take m0) (Wr S m0) R m0 σ0 (Take m0) st1.data ∧ Fr 80 0 [(16, 1#64)] pu [] m0 st1.data ∧
      RtPre rt S0 σ0 st1.data := by
  have hS' : 80 ≤ S := by omega
  have hB := body_leaf (b := 32) he hS' hM.body hk hs rfl (by decide)
  have hF := (hM.frame.next (b := 32) he.pre.1 hS' (out_win he hM.body.kept) hm hs rfl (by decide) h1 rfl).add (o := 16)
    (x := 1#64) (word_written hm (r := 0) (b := fr 80 m0) (sz := 88) rfl (by decide) (v := .lit 1)
      (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp h2 i (List.mem_range.mpr hi)))
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)))
  exact ⟨hB, hF, hB.rtPre he.pre he.ok.2.2 (hF.rsp.trans (BitVec.add_zero _)) hS⟩

/-- The size as a register of a walk: the test that keeps `posix_memalign` away. -/
theorem not_small (he : Entry rt S σ0 R m0) (h : reg m .r14 = reg m0 .rcx) {j : Nat} :
    (SBool.or (.cmp .ult .W64 (.lit 1) (.reg .r14)) (.cmp .eq .W64 (.lit 1) (.reg .r14))).eval (envG k j m0 m) ≠
      false := fun hc ↦ by
  rw [show (SBool.or (.cmp .ult .W64 (.lit 1) (.reg .r14)) (.cmp .eq .W64 (.lit 1) (.reg .r14))).eval
      (envG k j m0 m) = ((SBool.cmp .ult .W64 (.lit 1) (.reg .r14)).eval (envG k j m0 m) ||
        (SBool.cmp .eq .W64 (.lit 1) (.reg .r14)).eval (envG k j m0 m)) from rfl, ult64, eq64, Bool.or_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_false_iff_not] at hc
  obtain ⟨h1, h2⟩ := hc
  have e : (Sym.reg .r14).eval (envG k j m0 m) = reg m0 .rcx := h
  rw [e] at h1 h2
  have h3 : ¬ 1 < (reg m0 .rcx).toNat := h1
  exact h2 (BitVec.eq_of_toNat_eq (show 1 = (reg m0 .rcx).toNat by have := he.pos; omega))

/-- The size is not zero. -/
theorem size_ne (he : Entry rt S σ0 R m0) (h : reg m .r14 = reg m0 .rcx) {j : Nat} :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval (envG k j m0 m) ≠ true := fun hc ↦ by
  have h1 : reg m .r14 = 0#64 := and64.symm.trans (of_eq hc)
  have h2 := he.pos
  rw [← h, h1] at h2
  exact absurd h2 (by decide)

/-- The registers before a call, in a walk's environment. -/
theorem pre_regs (hM : Pre rt S σ0 R m0 m) {j : Nat} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envG k j m0 m)) regs1 :=
  ⟨hM.frame.rsp, hM.rbp, hM.rbx.trans (BitVec.add_zero _).symm, hM.r8, trivial⟩

/-- The registers after a call. -/
theorem mid_regs (hM : Mid rt S σ0 R m0 σ L ex m) {j : Nat} :
    AllOf (fun p ↦ m.regs.get64 p.1 = p.2.eval (envG k j m0 m)) regs2 :=
  ⟨hM.frame.rsp, hM.rbp, hM.rbx.trans (BitVec.add_zero _).symm, trivial⟩

/-- **The call of `realloc`** and what follows it. -/
theorem callR (hp : NativeRustcX64.Placed code k) (hre : ReallocSpec rt S0) (he : Entry rt S σ0 R m0) (hS : 80 + S0 ≤ S)
    (hc : (reg m0 .rsi).toNat ≠ 0) {st : MachineState} (hM : Pre rt S σ0 R m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 28)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have ht : Take m0 = [(reg m0 .rdx, (reg m0 .rsi).toNat)] := ite_eq_right hc
  refine walk hp he hS' hM.body 79 w28 hpc rfl (pre_regs hM) [(0, 0, 32)] (by decide +kernel)
    ⟨fun st1 h hk hs ↦ ?_, fun st1 h _ _ ↦ absurd h.2.1.1 (not_small he hM.r14), trivial⟩
  obtain ⟨hm, -, hpc1⟩ := h
  obtain ⟨hB, hF, hpre⟩ := at_call he hS hM hm hk hs (by decide +kernel) (by decide +kernel)
  have hkeep : ∀ p, Zone σ0 (Take m0) m0 p → st1.data.dmem.get? p = st.data.dmem.get? p := fun p hz ↦
    blk_keep (b := 32) he hS' hs rfl (by decide) hz
  have hrdi : reg st1.data .rdi = reg m0 .rdx := (regV hm .rdi (.reg .r15)).trans hM.r15
  have hrsi : reg st1.data .rsi = reg m0 .rcx := (regV hm .rsi (.reg .r14)).trans hM.r14
  have hL : (reg m0 .rdx, (reg m0 .rsi).toNat) ∈ Take m0 := by rw [ht]; exact List.mem_singleton_self _
  have hb := hB.blk he.pre he.ok.2.2 (hF.rsp.trans (BitVec.add_zero _)) hS hL
  refine Eventually.bind (Spec.apply (hre σ0 (reg m0 .rsi).toNat) hpc1.1 ⟨hpre, ?_, ?_, ?_, ?_, ?_, (by call_rule hF.df)⟩)
    fun st2 ⟨g1, g2, ⟨σ1, g3, g4⟩, g5⟩ ↦ ?_
  · rw [hrdi]; exact hB.mem_live hL
  · rw [hrdi]; exact hb.1
  · rw [hrdi]; exact hb.2.1
  · rw [hrdi]; exact fun i hi ↦ (hb.2.2 i hi).2
  · rw [hrsi]; exact he.pos
  simp only [hrdi, hrsi] at g3
  have e := Eff.of_realloc (a := reg m0 .rdx) (q := reg st2.data .rax) (n0 := (reg m0 .rsi).toNat)
    (n := (reg m0 .rcx).toNat) g4 g5 (g3.imp id fun ⟨h1, h2, h3, _, _, h6⟩ ↦ ⟨h1, h2, h3, h6⟩)
  rw [← ht] at e
  have hM2 := mid_call he hS hB hF (regV hm .rbp (.ptr 0 72)) ((regV hm .rbx (.ptr 1 0)).trans (BitVec.add_zero _))
    ((regK hm .r13).trans hM.r13) ((regK hm .r14).trans hM.r14) e g2
  refine walk hp he hS' hM2.body 0 w79 (g1.trans hpc1.2) rfl (mid_regs hM2) [(1, 0, 24)] (by decide +kernel)
    ⟨fun st3 h hk hs ↦ ?_, fun st3 h hk hs ↦ ?_, trivial⟩
  · -- A new block.
    have h0 : reg st2.data .rax ≠ 0 := fun h0 ↦ of_ne (of_not_t h.2.1.1) (and64.trans h0)
    rcases g3 with ⟨h1, -⟩ | ⟨-, -, -, -, hby, -⟩
    · exact absurd h1 h0
    rw [ite_eq_right h0] at hM2
    refine ret_ok he hS' hM2 rfl ?_ h hk hs rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
    rw [Nat.min_eq_left he.le] at hby
    have hold : NativeRustcX64.bytesOf st1.data.dmem (reg m0 .rdx) (reg m0 .rsi).toNat =
        NativeRustcX64.bytesOf m0.dmem (reg m0 .rdx) (reg m0 .rsi).toNat := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hz : InBlks (Take m0) (reg m0 .rdx + BitVec.ofNat 64 i) :=
        ⟨_, hL, inRange_at hb.2.1 (List.mem_range.mp hi)⟩
      rw [hkeep _ (.inr (.inr hz)), hM.old _ hz]
    rwa [hold] at hby
  · -- The allocation failed.
    have h0 : reg st2.data .rax = 0 := and64.symm.trans (of_eq (of_not_f h.2.1.1))
    rw [ite_eq_left h0, ← ht] at hM2
    exact ret_fail he hS' hM2 h hk hs rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

/-- **The call of `malloc`** and what follows it: the buffer had no block. -/
theorem callM (hp : NativeRustcX64.Placed code k) (hma : MallocSpec rt S0) (he : Entry rt S σ0 R m0) (hS : 80 + S0 ≤ S)
    (hc : (reg m0 .rsi).toNat = 0) {st : MachineState} (hM : Pre rt S σ0 R m0 st.data)
    (hpc : st.pc = Host.addrOf (k + 56)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 80 ≤ S := by omega
  have ht : Take m0 = [] := ite_eq_left hc
  refine walk hp he hS' hM.body 88 w56 hpc rfl (pre_regs hM) [(0, 0, 32), (1, 0, 24)] (by decide +kernel)
    ⟨fun st1 h _ _ ↦ absurd h.2.1.1 (size_ne he hM.r14), fun st1 h hk hs ↦ ?_,
      fun st1 h _ _ ↦ absurd h.2.1.1 (not_small he hM.r14), trivial⟩
  obtain ⟨hm, -, hpc1⟩ := h
  have hs : SameOutside st.data.dmem st1.data.dmem (InLim (envG k 88 m0 st.data) [(0, 0, 32)]) :=
    hm.sameOutside_within (env_wf he hS' hM.body.kept) (by decide +kernel)
  obtain ⟨hB, hF, hpre⟩ := at_call he hS hM hm hk hs (by decide +kernel) (by decide +kernel)
  have hrdi : reg st1.data .rdi = reg m0 .rcx := (regV hm .rdi (.reg .r14)).trans hM.r14
  refine Eventually.bind (Spec.apply (hma σ0) hpc1.1 ⟨hpre, by rw [hrdi]; exact he.pos, (by call_rule hF.df)⟩)
    fun st2 ⟨g1, g2, ⟨σ1, g3⟩, g5⟩ ↦ ?_
  rw [hrdi] at g3
  have e : Eff rt S0 σ0 σ1 NoG (Take m0) (if reg st2.data .rax = 0 then [] else
      [(reg st2.data .rax, (reg m0 .rcx).toNat)]) st1.data st2.data := by
    rw [ht]
    exact Eff.of_allocated g3 g5
  have hM2 := mid_call he hS hB hF (regV hm .rbp (.ptr 0 72)) ((regV hm .rbx (.ptr 1 0)).trans (BitVec.add_zero _))
    ((regK hm .r13).trans hM.r13) ((regK hm .r14).trans hM.r14) e g2
  refine walk hp he hS' hM2.body 0 w88 (g1.trans hpc1.2) rfl (mid_regs hM2) [(1, 0, 24)] (by decide +kernel)
    ⟨fun st3 h hk hs ↦ ?_, fun st3 h hk hs ↦ ?_, trivial⟩
  · have h0 : reg st2.data .rax = 0 := and64.symm.trans (of_eq h.2.1.1)
    rw [ite_eq_left h0] at hM2
    exact ret_fail he hS' (by rw [ht]; exact hM2) h hk hs rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · have h0 : reg st2.data .rax ≠ 0 := fun h0 ↦ of_ne h.2.1.1 (and64.trans h0)
    rw [ite_eq_right h0] at hM2
    refine ret_ok he hS' hM2 rfl (fun i hi ↦ ?_) h hk hs rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range, hc] at hi
    exact absurd hi (Nat.not_lt_zero i)

omit [Host] in
/-- **The size's check** fails only for `2 ^ 63` bytes or more. -/
theorem size_big [Kraken.Labels] {env : Env} {x y n : Sym} (h : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x
    (.ite (.and (.not (.cmp .ult .W64 (.bin .mul .W64 (.lit 1) n) (.lit 9223372036854775807)))
      (.not (.cmp .eq .W64 (.bin .mul .W64 (.lit 1) n) (.lit 9223372036854775807)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 y (.ite (.cmp .mulC .W64 (.lit 1) n) (.lit 1) (.lit 0)))) (.lit 0)).eval env = false) :
    2 ^ 63 ≤ (n.eval env).toNat := by
  rw [HashSet.or_flags, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false'] at h
  have h1 : (Sym.bin .mul .W64 (.lit 1) n).eval env = n.eval env := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact BitVec.one_mul _
  rcases h with h | h
  · have h2 := HashSet.max_lt h
    rw [h1, show ((Sym.lit 9223372036854775807).eval env).toNat = 2 ^ 63 - 1 by
      show (BitVec.ofNat 64 9223372036854775807).toNat = _; decide] at h2
    omega
  · -- One times a word does not overflow.
    refine absurd h ?_
    rw [SBool.eval, CmpOp.apply]
    have h2 : (BinOp.apply .mul .W64 ((Sym.lit 1).eval env) (n.eval env)) = n.eval env := h1
    simp only [BinOp.apply, low_W64, ext_W64] at h2
    simp only [low_W64, h2]
    simp [Sym.eval, BitVec.unsigned]

/-- **The entry.** -/
theorem from0 (hp : NativeRustcX64.Placed code k) (hma : MallocSpec rt S0) (hre : ReallocSpec rt S0) (he : Entry rt S σ0 R m0)
    (hS : 80 + S0 ≤ S) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 80 ≤ S := by omega
  have hB0 : Body rt σ0 (Take m0) (Wr S m0) R m0 σ0 (Take m0) m0 := Body.start he.pre he.live
  -- The state at the two cuts.
  have pre : ∀ (S1 : SState) (st : MachineState), Match (envG k 0 m0 m0) S1 st.data → Kept m0.dmem st.data.dmem →
      SameOutside m0.dmem st.data.dmem (InLim (envG k 0 m0 m0) [(0, 32, 80), (1, 0, 24)]) →
      S1.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → pushedOk 80 pu S1 = true → S1.reg .rbp = some (.ptr 0 72) →
      S1.reg .rbx = some (.ptr 1 0) → S1.reg .r13 = some (.lit 1) →
      S1.reg .r14 = some (.bin .mul .W64 (.lit 1) (.reg .rcx)) → S1.reg .r8 = some (.lit 1) →
      S1.reg .r15 = some (.reg .rdx) → Pre rt S σ0 R m0 st.data :=
    fun S1 st hm hk hs h1 h2 h3 h4 h5 h6 h7 h8 ↦
    { body := body_leaf (b := 80) he hS' hB0 hk hs rfl (by decide)
      frame := Fr.start he.pre.1 hS' (out_win he kept_start) he.ok.1.2.1 hm hs rfl h1 h2 rfl
      rbp := hm.regs .rbp _ h3
      rbx := (hm.regs .rbx _ h4).trans (BitVec.add_zero _)
      r13 := hm.regs .r13 _ h5
      r14 := (hm.regs .r14 _ h6).trans (by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        exact BitVec.one_mul _)
      r8 := hm.regs .r8 _ h7
      r15 := hm.regs .r15 _ h8
      old := fun p hp ↦ blk_keep (b := 80) he hS' hs rfl (by decide) (.inr (.inr hp)) }
  refine walk (st := ⟨m0, Host.addrOf (k + 0)⟩) hp he hS' hB0 0 wEntry rfl rfl
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, he.r8, he.r9, trivial⟩ [(0, 32, 80), (1, 0, 24)]
    (by decide +kernel) ⟨fun st h hk hs ↦ ?_, fun st h hk hs ↦ ?_, fun st h hk hs ↦ ?_, trivial⟩
  · have hz : reg m0 .rsi = 0#64 := and64.symm.trans (of_eq h.2.1.1)
    exact callM hp hma he hS (by rw [hz]; rfl)
      (pre _ st h.1 hk hs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) h.2.2
  · have hz : reg m0 .rsi ≠ 0#64 := fun h0 ↦ of_ne h.2.1.1 (and64.trans h0)
    exact callR hp hre he hS (fun h0 ↦ hz (BitVec.eq_of_toNat_eq h0))
      (pre _ st h.1 hk hs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) h.2.2
  · -- The size overflows: a failure.
    obtain ⟨hm, hc, hpc⟩ := h
    have hB := body_leaf (b := 80) he hS' hB0 hk hs rfl (by decide)
    have w8 := out_word hm 8 (v := .lit 0) (x := 0#64) (by decide) (by decide +kernel) rfl
    have w0 := out_word hm 0 (v := .lit 1) (x := 1#64) (by decide) (by decide +kernel) rfl
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    have hr := (ret_word he.pre.1).2
    rw [show rspOf m0 = fr 80 m0 + BitVec.ofNat 64 80 from (BitVec.sub_add_cancel _ _).symm] at hr
    refine .done _ ⟨?_, ?_, σ0, .inl ⟨w0, hB.eff he.live (List.Perm.refl _) (fun _ h ↦ h) (regs_saved hm)
      (hm.df.trans he.ok.1.2.1), 0#64, w8, fun _ ↦ size_big hc.1⟩⟩
    · refine (show st.pc = Int64.ofBitVec _ from hpc).trans ?_
      rw [show (Sym.load 0 80 8).eval (envG k 0 m0 m0) = _ from load_word rfl hr, ofNat_self]
      exact Int64.ofBitVec_toBitVec _
    · refine (regV hm .rsp (.ptr 0 88)).trans ?_
      show rspOf m0 - 80#64 + 88#64 = _
      bv_omega

end

/-- **`finish_grow` meets its contract**, with 80 bytes of stack besides its calls' `S0`. -/
theorem finishGrow_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S S0 : Nat} (hma : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : 80 + S0 ≤ S) : FinishGrowStdSpec rt S := by
  intro σ0 m0 ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨R, hR⟩ := h1.2.1
  rw [show Kraken.label! finishGrowStdLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact (from0 hp hma hre ⟨h1, hR, h2, h3, h4, h5, h6, h7⟩ hS).mono fun st hg ↦ .inl hg

#guard_axioms finishGrow_spec

end

end ProverAsm.Runtime.Topo.FinishGrow
