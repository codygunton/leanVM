module

public import ProverAsm.Runtime.X64.Topology.KeptOff
public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.Topology.HashSet.Kit
public import ProverAsm.Runtime.X64.Topology.Read.ReserveWalks
public import ProverAsm.Runtime.X64.Topology.Str.Kit
import all Kraken.X64.Semantics
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.Read.ReserveWalks

/-!
# `RawVecInner::reserve::do_reserve_and_handle` of `std` meets its contract, for bytes

`Entry` is the contract's precondition. `from8` is the call of `finish_grow`, for `newCap` bytes, at least the bytes
asked for; `from26` what follows it: the new block's address and size are stored, or the function stops at
`handle_error`, as it does when the sum of the lengths overflows (`from36`).
-/

namespace ProverAsm.Runtime.Topo.Reserve

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.Topo.HashSet
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.ReserveStd (code jumpTargets)

@[expose] public section

/-- The range the function writes: the `Vec`'s capacity and address. -/
def Ws (m0 : MachineData) : List Blk := [(reg m0 .rdi, 16)]

/-- The function's writes. -/
def Wr (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := scratch m0 S p ∨ InRange (reg m0 .rdi) 16 p

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 40), (.r14, 48), (.rbp, 56)]

@[inherit_doc pu]
def cs : List Reg64 := [.r12, .r13, .r15]

/-- `finish_grow`'s result, in the frame. -/
abbrev res (m0 : MachineData) : BitVec 64 := fr 64 m0 + BitVec.ofNat 64 16

/-- **The entry**: the contract's precondition, `R` the other live blocks. -/
structure Entry [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (cap : Nat) (p : BitVec 64) (R : List Blk)
    (m0 : MachineData) : Prop where
  ok : CallOk rt S σ0 (bufBlk p cap) m0
  live : σ0.live.Perm (bufBlk p cap ++ R)
  out : OutOk σ0 S m0 (reg m0 .rdi) 16
  off : ∀ i < 16, ¬ InBlks (bufBlk p cap) (reg m0 .rdi + BitVec.ofNat 64 i)
  hcap : WordAt m0.dmem (reg m0 .rdi) 8 cap
  hptr : WordAt m0.dmem (reg m0 .rdi + 8#64) 8 p.toNat
  small : cap < (reg m0 .rsi).toNat + (reg m0 .rdx).toNat
  rcx : reg m0 .rcx = 1#64
  r8 : reg m0 .r8 = 1#64
  len : (reg m0 .rsi).toNat ≤ cap
  add : 2 ^ 61 ≤ (reg m0 .rdx).toNat → BigLive σ0

/-- **The state after the prologue**, holding the blocks `L`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (cap : Nat) (p : BitVec 64) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 (bufBlk p cap) (Wr S m0) R m0 σ L m
  frame : Fr 64 8 [] pu cs m0 m
  rbp : reg m .rbp = fr 64 m0 + 56#64

/-- A walk's environment. -/
abbrev envR [Host] (k j : Nat) (m0 m : MachineData) : Env := wenv 64 m0 (Ws m0) [] m (Host.addrOf (k + j)).toBitVec

/-- What the function's run reaches: the contract's return, or a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (cap : Nat) (p : BitVec 64) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' cap' p',
    Eff rt S σ0 σ' (InRange (reg m0 .rdi) 16) (bufBlk p cap) (bufBlk p' cap') m0 st.data ∧
      WordAt st.data.dmem (reg m0 .rdi) 8 cap' ∧ WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 p'.toNat ∧
      (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ cap' ∧
      BytesAt st.data.dmem p' (NativeRustcX64.bytesOf m0.dmem p cap)) ∨ TopoStop st

/-- The new capacity, as the code computes it: twice the old one `c`, at least the sum `s` and `8`. -/
def newCap (s c : BitVec 64) : BitVec 64 :=
  let a := if !BitVec.ult s (c + c) && !(s == c + c) then s else c + c
  if BitVec.ult a 8#64 || a == 8#64 then 8#64 else a

end

public section

theorem newCap_ge (s c : BitVec 64) : s.toNat ≤ (newCap s c).toNat := by
  have h1 : s.toNat ≤ (if !BitVec.ult s (c + c) && !(s == c + c) then s else c + c).toNat := by
    split
    · exact Nat.le_refl _
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', not_and, BitVec.ult, decide_eq_false_iff_not] at h
      by_cases hl : s.toNat < (c + c).toNat
      · exact Nat.le_of_lt hl
      · have := h hl
        simp only [beq_eq_false_iff_ne, ne_eq, Decidable.not_not] at this
        rw [← this]
  unfold newCap
  generalize (if !BitVec.ult s (c + c) && !(s == c + c) then s else c + c) = a at h1 ⊢
  simp only
  split
  · rename_i h
    simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · omega
    · rw [← h]
      exact h1
  · exact h1

/-- The new capacity is large only if the sum or twice the old one is. -/
theorem newCap_big {s c : BitVec 64} (h : 2 ^ 63 ≤ (newCap s c).toNat) : 2 ^ 63 ≤ s.toNat ∨ 2 ^ 63 ≤ (c + c).toNat := by
  unfold newCap at h
  generalize hA : (if !BitVec.ult s (c + c) && !(s == c + c) then s else c + c) = a at h
  simp only at h
  split at h
  · exact absurd h (by decide)
  · rw [← hA] at h
    split at h
    · exact .inl h
    · exact .inr h

/-- The low half of a small word. -/
theorem low_word {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 256 ^ 4) : WordAt d a 4 v :=
  wordAt_of_digits hv fun i hi ↦ h.byte (Nat.lt_of_lt_of_le hi (by decide))

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 :=
  h.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow d a 8) (by decide)

/-- A call of a function that may stop. -/
theorem stop_apply [Host] {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : TopoOrStop e P Q) {s : MachineState} (hpc : s.pc = e) (hP : P s.data) : Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) ∨ TopoStop st) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

section
variable [Host] {rt : Runtime} {S S0 k cap : Nat} {σ0 σ : RtState} {R L : List Blk} {m0 m : MachineData}
  {p : BitVec 64}

theorem Entry.pre (he : Entry rt S σ0 cap p R m0) : RtPre rt S σ0 m0 := he.ok.1.1

theorem Entry.wr (he : Entry rt S σ0 cap p R m0) : WrOk σ0 (bufBlk p cap) m0 (Wr S m0) :=
  WrOk.of he.ok he.out he.off

theorem hdr_win (he : Entry rt S σ0 cap p R m0) (hk : KeptOff (Zone σ0 (bufBlk p cap) m0) m0.dmem m.dmem) : ∀ w ∈ Ws m0, Win S m0 m w :=
  fun w hw ↦ by
    rw [Ws, List.mem_singleton] at hw
    subst hw
    exact caller_kept hk he.out.1 he.off (Nat.succ_pos _)

/-- **A walk of the function.** -/
theorem walk (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 cap p R m0) (hS : 64 ≤ S) {st : MachineState}
    (hk0 : KeptOff (Zone σ0 (bufBlk p cap) m0) m0.dmem st.data.dmem) {i : Nat} (j : Nat) {regs : List (Reg64 × Sym)}
    {lv : List Leaf} (hw : run code jumpTargets cuts i (cut regs) = some lv) (hpc : st.pc = Host.addrOf (k + i))
    (hj : retsTo j lv = true) (hr : AllOf (fun p ↦ st.data.regs.get64 p.1 = p.2.eval (envR k j m0 st.data)) regs)
    (lim : List (Nat × Nat × Nat)) (hlim : (lv.all fun lf ↦ writesWithin lf.S lim) = true)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st' : MachineState, lf.Holds (envR k j m0 st.data) k st' →
      Kept st.data.dmem st'.data.dmem → SameOutside st.data.dmem st'.data.dmem (InLim (envR k j m0 st.data) lim) →
      Eventually (step1 Host.exe) Q st') lv) : Eventually (step1 Host.exe) Q st :=
  wstep hp hw (wenv_wf he.pre.1 hS (stack_kept hk0 he.pre he.ok.2.2) (fun r hr ↦ hdr_win he hk0 r (by rwa [List.append_nil] at hr))
    (List.pairwise_singleton _ _) fun _ _ _ h ↦ absurd h List.not_mem_nil) hpc hj rfl ⟨rfl, rfl, trivial⟩ hr trivial
    (fun _ h ↦ nomatch h) trivial trivial lim hlim fun lf hlf ↦ mem_of_allOf cont hlf

/-- A walk's writes keep the state. -/
theorem body_leaf (he : Entry rt S σ0 cap p R m0) (hS : 64 ≤ S)
    (hB : Body rt σ0 (bufBlk p cap) (Wr S m0) R m0 σ L m) {m1 : MachineData} {j b : Nat} (hk : Kept m.dmem m1.dmem)
    {lim : List (Nat × Nat × Nat)} (hs : SameOutside m.dmem m1.dmem (InLim (envR k j m0 m) lim))
    (hl : limOk b [16] lim = true) (hb : b ≤ 64) : Body rt σ0 (bufBlk p cap) (Wr S m0) R m0 σ L m1 :=
  hB.leaf he.wr he.pre.1 hS (hdr_win he hB.kept) hk hs hl hb (fun _ h ↦ .inl h) fun w hw p hp ↦ by
    rw [Ws, List.mem_singleton] at hw
    subst hw
    exact .inl (.inr hp)

/-- A walk's writes miss the blocks. -/
theorem blk_keep (he : Entry rt S σ0 cap p R m0) (hS : 64 ≤ S) {m1 : MachineData} {j b : Nat}
    {lim : List (Nat × Nat × Nat)} (hs : SameOutside m.dmem m1.dmem (InLim (envR k j m0 m) lim))
    (hl : limOk b [16] lim = true) (hb : b ≤ 64) {q : BitVec 64} (hz : Zone σ0 (bufBlk p cap) m0 q) :
    m1.dmem.get? q = m.dmem.get? q := hs q fun hp ↦ by
  rcases inLim hl hp with h | ⟨w, hw, h⟩
  · have h1 := he.pre.1.1
    refine (he.wr.1 q (.inl ((scratch_iff h1).mpr ?_))).2 hz
    rw [fr_toNat he.pre.1 hS] at h
    omega
  · rw [Ws, List.mem_singleton] at hw
    subst hw
    exact (he.wr.1 q (.inr ((Sym.inRange_iff he.out.1.2.1).mpr h))).2 hz

/-- A word of the `Vec`'s that a walk writes only on the frame. -/
theorem hdr_keep (he : Entry rt S σ0 cap p R m0) (hS : 64 ≤ S) {m1 : MachineData} {j b : Nat}
    {lim : List (Nat × Nat × Nat)} (hs : SameOutside m.dmem m1.dmem (InLim (envR k j m0 m) lim))
    (hl : limOk b [] lim = true) (hb : b ≤ 64) {o v : Nat} (ho : o + 8 ≤ 16)
    (h : WordAt m.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v) :
    WordAt m1.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ hs _ fun ⟨q, hq, b', sz, hb', h1, h2⟩ ↦ by
    have h3 := List.all_eq_true.mp hl q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.length_nil] at h3
    rcases h3 with ⟨h3, h4⟩ | ⟨⟨h3, h4⟩, -⟩
    · rw [h3] at hb'
      have hb' : some (fr 64 m0, 72) = some (b', sz) := hb'
      cases hb'
      rw [addr_add] at h1 h2
      refine (he.out.1.2.2 (o + i) (by omega)).2 ((scratchRet_iff he.pre.1.1 he.pre.1.2.1).mpr ?_)
      have h5 := he.pre.1.1
      rw [fr_toNat he.pre.1 hS] at h1 h2
      omega
    · omega

omit [Host] in
theorem saved_all (r : Reg64) (h : calleeSaved r = true) : r ∈ cs ∨ r ∈ pu.map (·.1) := by
  cases r <;> first
    | (cases h; done)
    | simp [pu, cs]

/-- **A large size comes from a large live block**: a sum of the lengths, or twice the capacity, of `2 ^ 63` bytes or more. -/
theorem big_of (he : Entry rt S σ0 cap p R m0) (h : 2 ^ 63 ≤ (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ∨ 2 ^ 63 ≤ cap + cap) :
    BigLive σ0 := by
  have h1 := he.len
  by_cases h2 : 2 ^ 61 ≤ cap
  · exact big_buf he.live h2
  · exact he.add (by omega)

/-- **From `36`**: the sum overflowed. -/
theorem from36 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 cap p R m0) (hS : 64 ≤ S) {st : MachineState}
    (hM : Mid rt S σ0 cap p R m0 σ L st.data) (hb : BigRange st.data.dmem) (hpc : st.pc = Host.addrOf (k + 36)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 cap p m0) st :=
  walk hp he hS hM.body.kept 39 w36 hpc rfl ⟨hM.frame.rsp, trivial⟩ [(0, 0, 8)] (by decide +kernel)
    ⟨fun _ h hk _ ↦ .done _ (.inr (.of_call .reserveSum hp h.2.2 (hb.kept hk))), trivial⟩

/-- **From `26`**, `finish_grow`'s return: the result's tag is `1` and the function stops, or the new block, `n` bytes
at `q`, is stored. The word after the tag `1` is `0` only for a size that is too large. -/
theorem from26 (hp : NativeRustcX64.Placed code k) (he : Entry rt S σ0 cap p R m0) (hS : 64 ≤ S) {st : MachineState}
    (hM : Mid rt S σ0 cap p R m0 σ L st.data) (hbx : reg st.data .rbx = reg m0 .rdi)
    (hres : (WordAt st.data.dmem (res m0) 8 1 ∧ ∃ a : BitVec 64, WordAt st.data.dmem (res m0 + 8#64) 8 a.toNat ∧
      (a = 0 → BigRange st.data.dmem)) ∨ ∃ q n : BitVec 64, L = [(q, n.toNat)] ∧
      WordAt st.data.dmem (res m0 + 8#64) 8 q.toNat ∧ reg st.data .r14 = n ∧
      (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ n.toNat ∧ cap ≤ n.toNat ∧ 0 < n.toNat ∧
      BytesAt st.data.dmem q (NativeRustcX64.bytesOf m0.dmem p cap) ∧ WordAt st.data.dmem (res m0) 8 0)
    (hpc : st.pc = Host.addrOf (k + 26)) :
    Eventually (step1 Host.exe) (Goal rt S σ0 cap p m0) st := by
  refine walk hp he hS hM.body.kept 43 w26 hpc rfl
    ⟨hM.frame.rsp, hM.rbp, hbx.trans (BitVec.add_zero _).symm, trivial⟩ [(0, 0, 8), (1, 0, 16)] (by decide +kernel)
    ⟨fun st1 h hk hs ↦ ?_, fun st1 h hk hs ↦ ?_, trivial⟩
  · -- `handle_error`.
    obtain ⟨hm, hc, hpc1⟩ := h
    rcases hres with ⟨-, a, ha, hb⟩ | ⟨q, n, rfl, hq, h14, hn1, hn2, hn3, hby, h0⟩
    · refine .done _ (.inr (.of_call .reserveGrow hp hpc1 ?_))
      have hl : (Sym.load 0 24 8).eval (envR k 43 m0 st.data) = a := by
        refine (load_word (a := res m0 + 8#64) ?_ ha).trans (ofNat_self a)
        exact (addr_add _ 16 8).symm
      have hdi : reg st1.data .rdi = a := (regV hm .rdi (.load 0 24 8)).trans hl
      by_cases ha0 : a = 0
      · exact .inr ((hb ha0).kept hk)
      · exact .inl (hdi ▸ ha0)
    · -- The tag was `0`.
      have h2 : (Sym.load 0 16 4).eval (envR k 43 m0 st.data) = BitVec.ofNat 64 0 :=
        load_word (a := res m0) rfl (low_word h0 (by decide))
      have h3 : (SBool.cmp .eq .W32 (.load 0 16 4) (.lit 1)).eval (envR k 43 m0 st.data) =
          CmpOp.apply .eq .W32 ((Sym.load 0 16 4).eval (envR k 43 m0 st.data)) (BitVec.ofNat 64 1) := rfl
      rw [h2] at h3
      exact absurd (h3.symm.trans hc.1) (by decide)
  obtain ⟨hm, hc, hpc1⟩ := h
  rcases hres with ⟨h1, -⟩ | ⟨q, n, rfl, hq, h14, hn1, hn2, hn3, hby, -⟩
  · -- The tag was `1`.
    have h2 : (Sym.load 0 16 4).eval (envR k 43 m0 st.data) = BitVec.ofNat 64 1 :=
      load_word (a := res m0) rfl (low_word h1 (by decide))
    have h3 : (SBool.cmp .eq .W32 (.load 0 16 4) (.lit 1)).eval (envR k 43 m0 st.data) =
        CmpOp.apply .eq .W32 ((Sym.load 0 16 4).eval (envR k 43 m0 st.data)) (BitVec.ofNat 64 1) := rfl
    rw [h2] at h3
    exact absurd (h3.symm.trans hc.1) (by decide)
  obtain ⟨g1, g2, g3, g4⟩ := hM.frame.back hm (by decide +kernel) (by decide +kernel) (by decide +kernel) saved_all hpc1
  have hB := body_leaf (b := 8) he hS hM.body hk hs rfl (by decide)
  have hqn : NoWrap q n.toNat := (hM.body.at_.2.1.2.2 _ (hM.body.mem_live (List.mem_singleton_self _))).2.1
  have wr : ∀ (o : Nat) (v : Sym) (x : BitVec 64), o + 8 ≤ 16 →
      ((List.range 8).all fun i ↦ findWrite 1 (o + i) w26.S1.mem == some (v, i)) = true →
      v.eval (envR k 43 m0 st.data) = x → WordAt st1.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 x.toNat :=
    fun o v x ho hw hv ↦ by
      have := word_written hm (r := 1) (b := reg m0 .rdi) (sz := 16) rfl ho (v := v)
        (fun i hi ↦ beq_iff_eq.mp (List.all_eq_true.mp hw i (List.mem_range.mpr hi)))
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
      rwa [hv] at this
  have w0 := wr 0 (.reg .r14) n (by decide) (by decide +kernel) h14
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
  have hl : (Sym.load 0 24 8).eval (envR k 43 m0 st.data) = q := by
    refine (load_word (a := res m0 + 8#64) ?_ hq).trans (ofNat_self q)
    exact (addr_add _ 16 8).symm
  refine .done _ (.inl ⟨g1, g2, σ, n.toNat, q, ?_, w0, wr 8 (.load 0 24 8) q (by decide) (by decide +kernel) hl, hn1,
    fun i hi ↦ ?_⟩)
  · exact hB.eff he.live (.of_eq (by rw [bufBlk, ite_eq_right (Nat.ne_of_gt hn3)])) (fun _ h ↦ h) g3 g4
  · have hi' : i < n.toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
      omega
    rw [blk_keep (b := 8) he hS hs rfl (by decide)
      (hM.body.zone _ ⟨_, List.mem_singleton_self _, inRange_at hqn hi'⟩)]
    exact hby i hi

/-- **From `8`**: the call of `finish_grow`. -/
theorem from8 (hp : NativeRustcX64.Placed code k) (hfg : FinishGrowStdSpec rt S0) (he : Entry rt S σ0 cap p R m0) (hS : 64 + S0 ≤ S)
    {st : MachineState} (hM : Mid rt S σ0 cap p R m0 σ0 (bufBlk p cap) st.data)
    (hdi : reg st.data .rdi = reg m0 .rdi) (hcx : reg st.data .rcx = 1#64) (h8 : reg st.data .r8 = 1#64)
    (hsi : (reg st.data .rsi).toNat = (reg m0 .rsi).toNat + (reg m0 .rdx).toNat)
    (hcap : WordAt st.data.dmem (reg m0 .rdi) 8 cap) (hptr : WordAt st.data.dmem (reg m0 .rdi + 8#64) 8 p.toNat)
    (hold : ∀ q, InBlks (bufBlk p cap) q → st.data.dmem.get? q = m0.dmem.get? q)
    (hpc : st.pc = Host.addrOf (k + 8)) : Eventually (step1 Host.exe) (Goal rt S σ0 cap p m0) st := by
  have hS' : 64 ≤ S := by omega
  have hr0 := he.pre.1.1
  have hr1 := he.pre.1.2.1
  have hf := fr_toNat he.pre.1 hS'
  have hcl := word_lt hcap
  refine walk hp he hS' hM.body.kept 26 w8 hpc rfl
    ⟨hM.frame.rsp, hM.rbp, hdi.trans (BitVec.add_zero _).symm, hcx, h8, trivial⟩ [(0, 0, 8)] (by decide +kernel)
    ⟨fun st1 h hk hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc1⟩ := h
  have hB := body_leaf (b := 8) he hS' hM.body hk hs rfl (by decide)
  have hF := hM.frame.next (b := 8) (d' := 0) he.pre.1 hS' (hdr_win he hM.body.kept) hm hs rfl (by decide)
    (by decide +kernel) (by decide +kernel)
  have hrsp : rspOf st1.data = fr 64 m0 := hF.rsp.trans (BitVec.add_zero _)
  -- The arguments.
  have lc : (Sym.load 1 0 8).eval (envR k 26 m0 st.data) = BitVec.ofNat 64 cap :=
    load_word (a := reg m0 .rdi) (BitVec.add_zero _) hcap
  have lp : (Sym.load 1 8 8).eval (envR k 26 m0 st.data) = p := (load_word rfl hptr).trans (ofNat_self p)
  have adi : reg st1.data .rdi = res m0 := hm.regs .rdi (.ptr 0 16) (by decide +kernel)
  have asi : reg st1.data .rsi = BitVec.ofNat 64 cap := (hm.regs .rsi (.load 1 0 8) (by decide +kernel)).trans lc
  have asn : (reg st1.data .rsi).toNat = cap := by rw [asi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  have adx : reg st1.data .rdx = p := (hm.regs .rdx (.load 1 8 8) (by decide +kernel)).trans lp
  have a8 : reg st1.data .r8 = 1#64 := hm.regs .r8 (.lit 1) (by decide +kernel)
  have a9 : reg st1.data .r9 = 1#64 := hm.regs .r9 (.lit 1) (by decide +kernel)
  have abx : reg st1.data .rbx = reg m0 .rdi := (hm.regs .rbx (.ptr 1 0) (by decide +kernel)).trans (BitVec.add_zero _)
  have abp : reg st1.data .rbp = fr 64 m0 + 56#64 := hm.regs .rbp (.ptr 0 56) (by decide +kernel)
  have acx : reg st1.data .rcx = newCap (reg st.data .rsi) (BitVec.ofNat 64 cap) := by
    refine (regV hm .rcx capS).trans ?_
    simp only [capS, bigS, twiceS, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64] at lc ⊢
    rw [lc]
    rfl
  have a14 : reg st1.data .r14 = reg st1.data .rcx := by
    exact (regV hm .r14 capS).trans (regV hm .rcx capS).symm
  have hn : (reg m0 .rsi).toNat + (reg m0 .rdx).toNat ≤ (reg st1.data .rcx).toNat := by
    rw [acx, ← hsi]
    exact newCap_ge _ _
  have hsm := he.small
  have h64 : 64 % 16 = 0 := rfl
  have hfs : ∀ i < 24, scratchRet m0 S (res m0 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add]
    exact frame_scr he.pre.1 hS' (by omega)
  have hrn : (res m0).toNat = (rspOf m0).toNat - 48 := by
    rw [show (res m0).toNat = _ from fr_off he.pre.1 hS' (by decide)]
    omega
  have hpre : CallOk rt S0 σ0 (bufBlk p cap) st1.data := hB.callOk he.ok hrsp hS h64 hF.df
    (by rw [List.append_nil])
  have hout : OutOk σ0 S0 st1.data (res m0) 24 := by
    refine ⟨hB.frame he.pre he.ok.2.2 hrsp hS (by omega) (by omega), fun l hl i hi hin ↦ ?_⟩
    obtain ⟨j, hj, e⟩ := inRange_off hin
    exact he.pre.2.2.2.2.2 l hl i hi (e ▸ hfs j hj)
  refine Eventually.bind (stop_apply (hfg σ0) hpc1.1 ?_) fun st2 hq ↦ ?_
  · rw [adi, asn, adx]
    exact ⟨hpre, hout, fun i hi h ↦ he.ok.2.2 _ h (hfs i hi), by omega, by omega, a8, a9⟩
  rcases hq with ⟨g1, g2, σ1, hq⟩ | hstop
  swap
  · exact .done _ (.inr hstop)
  rw [adi, asn, adx] at hq
  -- The state after the call, whichever the result.
  have after : ∀ {gv : List Blk}, Eff rt S0 σ0 σ1 (InRange (res m0) 24) (bufBlk p cap) gv st1.data st2.data →
      Mid rt S σ0 cap p R m0 σ1 gv st2.data ∧ reg st2.data .rbx = reg m0 .rdi ∧
        reg st2.data .r14 = reg st1.data .rcx := fun {gv} e ↦ by
    have hsv := e.post.1.1
    have hB2 := hB.call e (L' := []) (by rw [List.append_nil]) fun q hq ↦ .inl (.inl ((scratch_iff hr0).mpr (by
      rcases hq with hq | hq
      · rw [Sym.inRange_iff (show NoWrap (res m0) 24 by unfold NoWrap; omega), hrn] at hq
        omega
      · rw [scratch_iff (by rw [hrsp]; omega), hrsp, hf] at hq
        omega)))
    rw [List.append_nil] at hB2
    refine ⟨⟨hB2, ⟨?_, fun q hq ↦ ?_, fun r hr ↦ ?_, e.df⟩, (hsv .rbp rfl).trans abp⟩, (hsv .rbx rfl).trans abx,
      (hsv .r14 rfl).trans a14⟩
    · rw [g2, hrsp]
    · obtain ⟨h1, h2⟩ := above (b := 40) (ex := []) (pu := pu) (by decide) hq
      refine (hF.saved q hq).of_agree fun i hi ↦ e.post.2.2.2.1 _ ?_
      rw [addr_add]
      refine call_avoid hB he.pre he.ok.2.2 hrsp hS (fun _ h ↦ h) (by omega) (by omega) fun h ↦ ?_
      rw [Sym.inRange_iff (show NoWrap (res m0) 24 by unfold NoWrap; omega), hrn,
        fr_off he.pre.1 hS' (by omega)] at h
      omega
    · refine (hsv r ?_).trans (hF.cs r hr)
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
  have hpc2 : st2.pc = Host.addrOf (k + 26) := g1.trans hpc1.2
  rcases hq with ⟨w0, e, a, ha, hbig⟩ | ⟨q, w0, w8, -, e, hby⟩
  · obtain ⟨hM2, hbx, -⟩ := after e
    refine from26 hp he hS' hM2 hbx (.inl ⟨w0, a, ha, fun h0 ↦ hM2.body.big he.live (big_of he ?_)⟩) hpc2
    have h1 := hbig h0
    rw [acx] at h1
    refine (newCap_big h1).imp (fun h ↦ by rwa [hsi] at h) fun h ↦ ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    omega
  · obtain ⟨hM2, hbx, h14⟩ := after e
    have e2 : NativeRustcX64.bytesOf st1.data.dmem p cap = NativeRustcX64.bytesOf m0.dmem p cap := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hi := List.mem_range.mp hi
      have hb : (p, cap) ∈ bufBlk p cap := by
        rw [bufBlk, ite_eq_right (by omega)]
        exact List.mem_singleton_self _
      have hz : InBlks (bufBlk p cap) (p + BitVec.ofNat 64 i) :=
        ⟨_, hb, inRange_at (hB.at_.2.1.2.2 _ (hB.mem_live hb)).2.1 hi⟩
      rw [blk_keep (b := 8) he hS' hs rfl (by decide) (.inr (.inr hz)), hold _ hz]
    rw [e2] at hby
    exact from26 hp he hS' hM2 hbx (.inr ⟨q, _, rfl, w8, h14, hn, by omega, by omega, hby, w0⟩) hpc2

omit [Host] in
/-- The sum of the lengths, where it does not overflow. -/
theorem sum_val {x y : BitVec 64} (h : CmpOp.apply .addC .W64 x y = false) : (x + y).toNat = x.toNat + y.toNat := by
  have h1 : ((x + y).unsigned != x.unsigned + y.unsigned) = false := by
    simpa only [CmpOp.apply, low_W64] using h
  have h2 : ((x + y).toNat : Int) = (x.toNat : Int) + (y.toNat : Int) := by
    rw [bne_eq_false_iff_eq] at h1
    exact h1
  omega

omit [Host] in
/-- The sum of the lengths, where it overflows. -/
theorem sum_big {x y : BitVec 64} (h : CmpOp.apply .addC .W64 x y = true) : 2 ^ 64 ≤ x.toNat + y.toNat := by
  refine Classical.byContradiction fun hc ↦ ?_
  have h1 : ((x + y).unsigned != x.unsigned + y.unsigned) = true := by
    simpa only [CmpOp.apply, low_W64] using h
  have h2 : (x + y).toNat = x.toNat + y.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h3 : ((x + y).toNat : Int) ≠ (x.toNat : Int) + (y.toNat : Int) := by
    rw [bne_iff_ne] at h1
    exact h1
  omega

/-- **The entry.** -/
theorem from0 (hp : NativeRustcX64.Placed code k) (hfg : FinishGrowStdSpec rt S0) (he : Entry rt S σ0 cap p R m0) (hS : 64 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal rt S σ0 cap p m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 64 ≤ S := by omega
  have hB0 : Body rt σ0 (bufBlk p cap) (Wr S m0) R m0 σ0 (bufBlk p cap) m0 := Body.start he.pre he.live
  have mid : ∀ (S1 : SState) (st : MachineState), Match (envR k 0 m0 m0) S1 st.data → Kept m0.dmem st.data.dmem →
      SameOutside m0.dmem st.data.dmem (InLim (envR k 0 m0 m0) [(0, 40, 64)]) →
      S1.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → pushedOk 64 pu S1 = true → keepsAll cs S1 = true →
      S1.reg .rbp = some (.ptr 0 56) → Mid rt S σ0 cap p R m0 σ0 (bufBlk p cap) st.data :=
    fun S1 st hm hk hs h1 h2 h3 h4 ↦
    { body := body_leaf (b := 64) he hS' hB0 hk hs rfl (by decide)
      frame := Fr.start he.pre.1 hS' (hdr_win he kept_start) he.ok.1.2.1 hm hs rfl h1 h2 h3
      rbp := hm.regs .rbp _ h4 }
  refine walk (st := ⟨m0, Host.addrOf (k + 0)⟩) hp he hS' kept_start 0 wEntry rfl rfl
    ⟨(BitVec.sub_add_cancel _ _).symm, (BitVec.add_zero _).symm, he.rcx, he.r8, trivial⟩ [(0, 40, 64)]
    (by decide +kernel) ⟨fun st h hk hs ↦ ?_, fun st h hk hs ↦ ?_, trivial⟩
  · have hM := mid _ st h.1 hk hs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact from36 hp he hS' hM (hM.body.big he.live (big_of he (.inl (by
      have h1 := sum_big (show CmpOp.apply .addC .W64 (reg m0 .rdx) (reg m0 .rsi) = true from h.2.1.1)
      omega)))) h.2.2
  · obtain ⟨hm, hc, hpc⟩ := h
    have hw : ∀ (o v : Nat), o + 8 ≤ 16 → WordAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
        WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v :=
      fun o v ho h ↦ hdr_keep (b := 64) he hS' hs rfl (by decide) ho h
    have w0 := hw 0 cap (by decide) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact he.hcap)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at w0
    refine from8 hp hfg he hS (mid _ st hm hk hs (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)) ((hm.regs .rdi (.ptr 1 0) (by decide +kernel)).trans (BitVec.add_zero _))
      (hm.regs .rcx (.lit 1) (by decide +kernel)) (hm.regs .r8 (.lit 1) (by decide +kernel)) ?_ w0
      (hw 8 _ (by decide) he.hptr) (fun q hq ↦ blk_keep (b := 64) he hS' hs rfl (by decide) (.inr (.inr hq))) hpc
    rw [show reg st.data .rsi = reg m0 .rdx + reg m0 .rsi from
      (hm.regs .rsi (.bin .add .W64 (.reg .rdx) (.reg .rsi)) (by decide +kernel)).trans add64,
      sum_val (show CmpOp.apply .addC .W64 (reg m0 .rdx) (reg m0 .rsi) = false from hc.1), Nat.add_comm]

end

/-- **`do_reserve_and_handle` meets its contract**, with 64 bytes of stack besides `finish_grow`'s `S0`. -/
theorem reserve_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S S0 : Nat}
    (hfg : FinishGrowStdSpec rt S0) (hS : 64 + S0 ≤ S) : ReserveStdSpec rt S := by
  intro σ0 cap p m0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨R, hR⟩ := h1.2.1
  rw [show Kraken.label! reserveStdLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact from0 hp hfg ⟨h1, hR, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hS

#guard_axioms reserve_spec

end

end ProverAsm.Runtime.Topo.Reserve
