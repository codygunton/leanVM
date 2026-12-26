module

public meta import ProverAsm.Runtime.X64.Spawn.Contract
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.Spawn.Kit
public import ProverAsm.Runtime.X64.Spawn.ThreadNewScan
import all Kraken.X64.Semantics

/-!
# `Thread::new` meets its contract

It looks for a zero byte in the name (`ThreadNewScan.lean`), makes the name a C string
(`CString::_from_vec_unchecked`), and puts it in a new block with the identifier, the two counts and the parker's word.
The caller gets the `Thread`'s block and the C string's.

## The walks

Regions: `0` the frame, 80 bytes below the entry's RSP and the return address; `1` the name's `String`, then the GOT
slot of `malloc`, read only, or the new `Thread`. The cuts: `13`, the name read; `79`, the search done; the calls'
returns, `85` and `90`; `106`, a zero byte found; `28`, no name.
-/

namespace ProverAsm.Runtime.Spawn.ThreadNew

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Topo
open ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Runtime.ThreadNew (code jumpTargets)

@[expose] public section

/-- The entry. -/
def entryS : SState :=
  { init [88, 24] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)] with
    known := [⟨1, 0, 8, .var 0⟩, ⟨1, 8, 8, .var 1⟩, ⟨1, 16, 8, .var 2⟩], roRegions := [1] }

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72)]

/-- A state with the frame only. -/
def frameS : SState := init [88] body

/-- Before the call of `malloc`. -/
def mallocS : SState :=
  { init [88, 8] body [(gotLabel "malloc", 1)] with known := [⟨1, 0, 8, .label "malloc"⟩], roRegions := [1] }

/-- The registers with a block. -/
def blockRegs : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rax, .ptr 1 0)]

/-- After it, with a block. -/
def blockS : SState := init [88, 48] blockRegs

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [13, 26] 0 entryS
sym_walk w79 := run code jumpTargets [] 79 frameS
sym_walk w85 := run code jumpTargets [] 85 mallocS
sym_walk w90 := run code jumpTargets [118] 90 blockS
sym_walk w90n := run code jumpTargets [92] 90 frameS
sym_walk w106 := run code jumpTargets [] 106 frameS

@[expose] public section

/-- The caller's registers and the return address, by their place in the frame. -/
def saves (m0 : MachineData) : List (Nat × BitVec 64) :=
  [(48, reg m0 .rbx), (56, reg m0 .r14), (64, reg m0 .r15), (72, reg m0 .rbp), (80, (retOf m0).toBitVec)]

/-- The name's words. -/
def vr (cap : Nat) (p : BitVec 64) (n : Nat) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 cap
  | 1 => p
  | _ => BitVec.ofNat 64 n

/-- **A state of the body**, holding the blocks `L`. -/
structure Mid [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  body : Body rt σ0 take (Wr S [] m0) R m0 σ L m
  rsp : reg m .rsp = frm 80 m0 + BitVec.ofNat 64 8
  rbp : reg m .rbp = frm 80 m0 + BitVec.ofNat 64 72
  r12 : reg m .r12 = reg m0 .r12
  r13 : reg m .r13 = reg m0 .r13
  df : m.df = false
  saved : ∀ q ∈ saves m0, WordAt m.dmem (frm 80 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (take : List Blk) (n : Nat) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ' q,
      Eff rt S σ0 σ' NoG take [(reg st.data .rax, 48), (q, n + 1)] m0 st.data ∧ (reg st.data .rax).toNat % 8 = 0 ∧
      WordAt st.data.dmem (reg st.data .rax) 8 1 ∧ WordAt st.data.dmem (reg st.data .rax + 8#64) 8 1 ∧
      WordAt st.data.dmem (reg st.data .rax + 24#64) 8 q.toNat ∧
      WordAt st.data.dmem (reg st.data .rax + 32#64) 8 (n + 1) ∧ q ≠ 0 ∧
      WordAt st.data.dmem (reg st.data .rax + 40#64) 4 0) ∨ AtStop st

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ σ' : RtState} {take R L : List Blk} {m0 m m1 : MachineData}

omit [Kraken.Labels] in
/-- The places of the saved registers. -/
theorem saves_off {q : Nat × BitVec 64} (hq : q ∈ saves m0) : 48 ≤ q.1 ∧ q.1 + 8 ≤ 88 := by
  simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The saved registers through a walk** that writes the frame below them. -/
theorem saved_step {wins rs : List Blk} {vars : Nat → BitVec 64} {ret : BitVec 64} {lim : List (Nat × Nat × Nat)}
    (h : Fn rt S 80 σ0 take [] rs m0) (hB : Body rt σ0 take (Wr S [] m0) R m0 σ L m)
    (hw : Wins L wins) (hl : LimIn ((frm 80 m0, 80) :: ([] ++ wins)) lim)
    (hs : SameOutside m.dmem m1.dmem (InLim (env 80 [] wins rs m0 vars ret m) lim)) (ho : limLow 48 lim = true)
    (hv : ∀ q ∈ saves m0, WordAt m.dmem (frm 80 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat) :
    ∀ q ∈ saves m0, WordAt m1.dmem (frm 80 m0 + BitVec.ofNat 64 q.1) 8 q.2.toNat := fun q hq ↦ by
  obtain ⟨h1, h2⟩ := saves_off hq
  refine h.keep hB hw hl hs (List.all_eq_true.mpr fun x hx ↦ ?_) (by omega) (hv q hq)
  have := List.all_eq_true.mp ho x hx
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Nat.ble_eq] at this ⊢
  omega

/-- The frame's walk state. -/
theorem frame_match (hM : Mid rt S σ0 take R m0 σ L m) {vars : Nat → BitVec 64} {ret : BitVec 64} :
    Match (env 80 [] [] [] m0 vars ret m) frameS m :=
  cut_match (sizes := [88]) (regs := body) (labs := []) (bounds := []) (aliases := []) (known := []) (ro := []) rfl
    ⟨rfl, trivial⟩ ⟨hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 72).symm, trivial⟩ trivial trivial trivial
    trivial

/-- A state that differs in the search's registers. -/
theorem Mid.kp (hM : Mid rt S σ0 take R m0 σ L m) (hk : PerfCores.Kp scanCl m m1) : Mid rt S σ0 take R m0 σ L m1 where
  body := hM.body.congr hk.mem
  rsp := (hk.regs .rsp rfl).trans hM.rsp
  rbp := (hk.regs .rbp rfl).trans hM.rbp
  r12 := (hk.regs .r12 rfl).trans hM.r12
  r13 := (hk.regs .r13 rfl).trans hM.r13
  df := hk.df.trans hM.df
  saved := by rw [hk.mem]; exact hM.saved

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {take R L : List Blk} {m0 : MachineData}

/-- **From `malloc`'s return**, the C string at `q` in R14, its length in R15. -/
theorem back90 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (hf : Fn rt S 80 σ0 take [] [] m0) (hR : σ0.live.Perm (take ++ R)) {n : Nat}
    {q : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 90))
    (hM : Mid rt S σ0 take R m0 σ ((if reg st.data .rax = 0 then [] else [(reg st.data .rax, 48)]) ++ [(q, n + 1)])
      st.data)
    (hal : reg st.data .rax ≠ 0 → (reg st.data .rax).toNat % 8 = 0) (h14 : reg st.data .r14 = q)
    (h15 : (reg st.data .r15).toNat = n + 1) :
    Eventually tr (Goal rt S σ0 take n m0) st := by
  by_cases h0 : reg st.data .rax = 0
  · -- It failed.
    refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 122)).toBitVec) hp hM.body wins_nil w90n
      ⟨rfl, trivial, trivial⟩ hpc (frame_match hM) [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
      ⟨fun st' hh _ _ ↦ ?_, fun st' hh _ _ ↦ ?_, trivial⟩
    · exact stop_done (l := "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error") (by simp [stopEntries]) hh.2.2.1
    · exact (of_decide_eq_false (eq64.symm.trans hh.2.1.1) (and64.trans h0)).elim
  -- The new `Thread`.
  rw [ite_eq_right h0] at hM
  have hB1 : Body rt σ0 take (Wr S [] m0) R m0 σ [(reg st.data .rax, 48), (q, n + 1)] st.data := hM.body
  have hL : (reg st.data .rax, 48) ∈ [(reg st.data .rax, 48), (q, n + 1)] := List.mem_cons_self
  have hLq : (q, n + 1) ∈ [(reg st.data .rax, 48), (q, n + 1)] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hnw := (hB1.at_.2.1.2.2 _ (hB1.mem_live hL)).2.1
  have hq0 : q ≠ 0 := (hB1.at_.2.1.2.2 _ (hB1.mem_live hLq)).2.2.1
  have hw : Wins [(reg st.data .rax, 48), (q, n + 1)] [(reg st.data .rax, 48)] :=
    wins_one hnw (by decide) fun i hi ↦ ⟨_, hL, inRange_at hnw hi⟩
  have hm0 : Match (env 80 [] [(reg st.data .rax, 48)] [] m0 (fun _ ↦ 0) 0 st.data) blockS st.data :=
    cut_match (sizes := [88, 48]) (regs := blockRegs) (labs := []) (bounds := []) (aliases := [])
      (known := []) (ro := []) rfl ⟨rfl, rfl, trivial⟩
      ⟨hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 72).symm, (BitVec.add_zero _).symm, trivial⟩ trivial
      trivial trivial trivial
  refine hf.step hp hB1 hw w90 ⟨trivial, trivial, trivial⟩ hpc hm0 [(1, 0, 48)] ⟨⟨_, rfl, rfl⟩, trivial⟩
    (by decide +kernel) ⟨fun st' hh _ _ ↦ ?_, fun st' hh hB _ ↦ ?_, trivial⟩
  · refine absurd ?_ h0
    have h := and64.symm.trans (of_decide_eq_true (eq64.symm.trans hh.2.1.1))
    exact (BitVec.add_zero _).symm.trans h
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have ld : ∀ q ∈ saves m0, (Sym.load 0 q.1 8).eval (env 80 [] [(reg st.data .rax, 48)] [] m0 (fun _ ↦ 0) 0 st.data) =
      q.2 := fun q hq ↦ load_frm rfl (hM.saved q hq)
  have hrax : reg st'.data .rax = reg st.data .rax := (hm.regs .rax (.ptr 1 0) rfl).trans (BitVec.add_zero _)
  have wd : ∀ (o w x : Nat), x < 256 → o + w ≤ 48 → 0 < w →
      (∀ i < w, findWrite 1 (o + i) w90.S1.mem = some (.lit x, i)) →
      WordAt st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 o) w x := fun o w x hx ho h1 hw ↦ by
    have hv : ((Sym.lit x).eval (env 80 [] [(reg st.data .rax, 48)] [] m0 (fun _ ↦ 0) 0 st.data)).toNat = x := by
      show (BitVec.ofNat 64 x).toNat = x
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h := word_written hm (r := 1) (o := o) (n := w) (b := reg st.data .rax) (sz := 48) rfl ho (v := .lit x) hw (by
      rw [hv]
      exact Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.le_of_eq (Nat.pow_one 256).symm)
        (Nat.pow_le_pow_right (by decide) h1)))
    rwa [hv] at h
  have wr : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 48 → (∀ i < 8, findWrite 1 (o + i) w90.S1.mem = some (.reg r, i)) →
      WordAt st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 o) 8 (reg st.data r).toNat := fun o r ho hw ↦
    word_written hm (r := 1) (b := reg st.data .rax) (sz := 48) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  refine .done _ (.inl ⟨ret_pc rfl (hM.saved (80, (retOf m0).toBitVec) (by simp [saves])) hpc',
    ((hm.regs .rsp (.ptr 0 88) rfl).trans (ptr_frm 88)).trans (frm_ret 80 m0), σ, q, ?_, ?_, ?_, ?_, ?_, ?_, hq0,
      ?_⟩) <;> rw [hrax]
  · refine hf.eff hB hR (List.Perm.refl _) (fun _ h ↦ absurd h not_inBlks_nil) (fun r hr ↦ ?_) (hm.df.trans hM.df)
    cases r <;> first
      | (cases hr; done)
      | exact (hm.regs .rbx (.load 0 48 8) rfl).trans (ld (48, reg m0 .rbx) (by simp [saves]))
      | exact (hm.regs .r14 (.load 0 56 8) rfl).trans (ld (56, reg m0 .r14) (by simp [saves]))
      | exact (hm.regs .r15 (.load 0 64 8) rfl).trans (ld (64, reg m0 .r15) (by simp [saves]))
      | exact (hm.regs .rbp (.load 0 72 8) rfl).trans (ld (72, reg m0 .rbp) (by simp [saves]))
      | exact (hm.regs .r12 (.reg .r12) rfl).trans hM.r12
      | exact (hm.regs .r13 (.reg .r13) rfl).trans hM.r13
  · exact hal h0
  · have h := wd 0 8 1 (by decide) (by decide) (by decide) (by decide +kernel)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  · exact wd 8 8 1 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact h14 ▸ wr 24 .r14 (by decide) (by decide +kernel)
  · exact h15 ▸ wr 32 .r15 (by decide) (by decide +kernel)
  · exact wd 40 4 0 (by decide) (by decide) (by decide) (by decide +kernel)

/-- **From `CString::_from_vec_unchecked`'s return**, the C string at `q` in RAX, its length in RDX. -/
theorem back85 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt S0) (hf : Fn rt S 80 σ0 take [] [] m0) (hS : 80 + S0 ≤ S)
    (hR : σ0.live.Perm (take ++ R)) {n : Nat} {q : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 85))
    (hM : Mid rt S σ0 take R m0 σ [(q, n + 1)] st.data) (hax : reg st.data .rax = q)
    (hdx : (reg st.data .rdx).toNat = n + 1) : Eventually tr (Goal rt S σ0 take n m0) st := by
  obtain ⟨g1, g2, g3⟩ := got_slot hf.ok (l := "malloc") (by simp [runtimeSyms])
  have hfr : Fn rt S 80 σ0 take [] [(gotAddr "malloc", 8)] m0 :=
    { hf with
      rs := fun r hr ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        exact ⟨g2, Nat.zero_lt_succ _, g3⟩
      wr := fun _ h ↦ nomatch h }
  have hslot := hfr.rs_word hM.body (r := (gotAddr "malloc", 8)) (List.mem_singleton_self _) (o := 0) (by simp)
    (at0 g1)
  have hm0 : Match (env 80 [] [] [(gotAddr "malloc", 8)] m0 (fun _ ↦ 0) (Host.addrOf (k + 90)).toBitVec st.data) mallocS
      st.data :=
    cut_match (sizes := [88, 8]) (regs := body) (labs := [(gotLabel "malloc", 1)]) (bounds := []) (aliases := [])
      (known := [⟨1, 0, 8, .label "malloc"⟩]) (ro := [1]) rfl ⟨rfl, rfl, trivial⟩
      ⟨hM.rsp.trans (ptr_frm 8).symm, hM.rbp.trans (ptr_frm 72).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
      ⟨⟨_, _, rfl, rfl, hslot⟩, trivial⟩
  have hlim : LimIn ((frm 80 m0, 80) :: (([] : List Blk) ++ [])) [(0, 0, 8)] := ⟨⟨_, rfl, rfl⟩, trivial⟩
  refine hfr.step hp hM.body wins_nil w85 ⟨rfl, trivial⟩ hpc hm0 [(0, 0, 8)] hlim (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hrsp : rspOf st'.data = frm 80 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : (reg st'.data .rdi).toNat = 48 := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.lit 48) rfl]
    rfl
  have hd := hm.df.trans hM.df
  have hok := hfr.callOk hB hrsp hS (by decide) hd (tk := []) (L' := [(q, n + 1)]) (List.Perm.refl _)
  have hsv := saved_step hfr hM.body wins_nil hlim hs rfl hM.saved
  refine Eventually.bindR (lib_apply rt (hmal σ) hpc'.1 ⟨hok.1.1, by rw [hrdi]; decide, hd⟩)
    fun st2 ⟨h1, h2, ⟨σ1, ha⟩, h4⟩ ↦ ?_
  rw [hrdi] at ha
  have hal : reg st2.data .rax ≠ 0 → (reg st2.data .rax).toNat % 8 = 0 := fun h0 ↦
    (ha.2.1.resolve_left fun h ↦ h0 h.1).2.2.1 3 (by decide) (by decide)
  have e := Eff.of_allocated ha h4
  have hB2 := hfr.back hB e hrsp hS (L' := [(q, n + 1)]) (List.Perm.refl _) fun _ h ↦ h.elim
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
  refine back90 hp hf hR (h1.trans hpc'.2) ⟨hB2, ?_, ?_, ?_, ?_, h4, fun q hq ↦ ?_⟩ hal
    ((reg2 .r14 rfl).trans ((hm.regs .r14 (.reg .rax) rfl).trans hax))
    ((congrArg BitVec.toNat ((reg2 .r15 rfl).trans (hm.regs .r15 (.reg .rdx) rfl))).trans hdx)
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72))
  · exact (reg2 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hM.r12)
  · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
  · have := saves_off hq
    exact hfr.call_frm hB e hrsp hS (L' := [(_, _)]) (List.Perm.refl _) (by omega) (fun _ _ h ↦ h) (hsv q hq)

/-- **After the search**: a stop, or the C string. -/
theorem back79 {tr : Steps} [Takes rt tr]
    (hp : NativeRustcX64.Placed code k) (hcs : CStrFromVecSpecR tr rt S0) (hmal : MallocSpec rt S0)
    (hf : Fn rt S 80 σ0 take [] [] m0) (hS : 80 + S0 ≤ S) (hR : σ0.live.Perm (take ++ R)) {p : BitVec 64} {cap n : Nat}
    (ht : take = bufBlk p cap) (hn : n ≤ cap) (h64 : cap < 2 ^ 64) {st : MachineState} (hd : Done k st)
    (hM : Mid rt S σ0 take R m0 σ take st.data) (hax : reg st.data .rax = BitVec.ofNat 64 cap)
    (hdx : reg st.data .rdx = p) (hcx : reg st.data .rcx = BitVec.ofNat 64 n) :
    Eventually tr (Goal rt S σ0 take n m0) st := by
  rcases hd with hpc | hpc
  rotate_left
  · -- A zero byte.
    refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 117)).toBitVec) hp hM.body wins_nil w106
      ⟨rfl, trivial⟩ hpc (frame_match hM) [(0, 0, 48)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
      ⟨fun st' hh _ _ ↦ ?_, trivial⟩
    exact stop_done (l := "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed") (by simp [stopEntries]) hh.2.2.1
  have hlim : LimIn ((frm 80 m0, 80) :: (([] : List Blk) ++ [])) [(0, 0, 40)] := ⟨⟨_, rfl, rfl⟩, trivial⟩
  refine hf.step (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 85)).toBitVec) hp hM.body wins_nil w79 ⟨rfl, trivial⟩ hpc
    (frame_match hM) [(0, 0, 40)] hlim (by decide +kernel) ⟨fun st' hh hB hs ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hrsp : rspOf st'.data = frm 80 m0 := (hm.regs .rsp (.ptr 0 0) rfl).trans ((ptr_frm 0).trans (BitVec.add_zero _))
  have hrdi : reg st'.data .rdi = frm 80 m0 + BitVec.ofNat 64 16 := (hm.regs .rdi (.ptr 0 16) rfl).trans (ptr_frm 16)
  have hdf := hm.df.trans hM.df
  have hok := hf.callOk hB hrsp hS (by decide) hdf (tk := take) (L' := []) (.of_eq (List.append_nil _).symm)
  have hsv := saved_step hf hM.body wins_nil hlim hs rfl hM.saved
  obtain ⟨ho1, ho2⟩ := hf.frm_out hB hrsp hS (o := 16) (n := 24) (by decide) (by decide)
  have wd : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 88 → (∀ i < 8, findWrite 0 (o + i) w79.S0.mem = some (.reg r, i)) →
      WordAt st'.data.dmem (frm 80 m0 + BitVec.ofNat 64 o) 8 (reg st.data r).toNat := fun o r ho hw ↦
    word_written hm (r := 0) (b := frm 80 m0) (sz := 88) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have w1 := wd 16 .rax (by decide) (by decide +kernel)
  have w2 := wd 24 .rdx (by decide) (by decide +kernel)
  have w3 := wd 32 .rcx (by decide) (by decide +kernel)
  rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64] at w1
  rw [hdx] at w2
  rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w3
  refine Eventually.bindR (call_orStopR (hcs σ p cap n) hpc'.1 (by
    rw [hrdi, ← ht]
    refine ⟨hok, ho1.1, ho2, w1, ?_, ?_, hn⟩
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact w2
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
      exact w3)) fun st2 h ↦ ?_
  rcases h with ⟨h1, h2, σ1, e, hlen, -⟩ | h
  rotate_left
  · exact .done _ (.inr h)
  rw [← ht] at e
  have hL0 : take.Perm (take ++ []) := .of_eq (List.append_nil _).symm
  have hB2 := hf.back hB e hrsp hS (L' := []) hL0 fun _ h ↦ h.elim
  have reg2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st'.data r := e.post.1.1
  refine back85 hp hmal hf hS hR (h1.trans hpc'.2) ⟨hB2, ?_, ?_, ?_, ?_, e.df, fun q hq ↦ ?_⟩ rfl hlen
  · exact h2.trans (by rw [hrsp])
  · exact (reg2 .rbp rfl).trans ((hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72))
  · exact (reg2 .r12 rfl).trans ((hm.regs .r12 (.reg .r12) rfl).trans hM.r12)
  · exact (reg2 .r13 rfl).trans ((hm.regs .r13 (.reg .r13) rfl).trans hM.r13)
  · have := saves_off hq
    exact hf.call_frm hB e hrsp hS (L' := []) hL0 (by omega) (fun _ _ h ↦ h) (hsv q hq)

/-- **`Thread::new` meets its contract**, with 80 bytes of stack besides its callees' `S0`. -/
theorem thread_new_specR {tr : Steps} [Takes rt tr]
    (hrd : TakesRd rt tr tnConst 16) (hp : NativeRustcX64.Placed code k) (hcs : CStrFromVecSpecR tr rt S0)
    (hmal : MallocSpec rt S0)
    (hS : 80 + S0 ≤ S) : ThreadNewSpecR tr rt S := by
  rintro σ0 p cap n m0 ⟨h1, h2, h3, ⟨v1, v2, v3, hn⟩, h5, h6, h7⟩
  rw [show Kraken.label! threadNewLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  obtain ⟨R, hR⟩ := h1.2.1
  -- The name's block.
  have hlive : (p, cap) ∈ σ0.live := hR.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _))
  obtain ⟨hmp, hnw, -, h63, hpos, -⟩ := h1.1.1.2.2.1.2.2 _ hlive
  simp only at hmp hnw h63 hpos
  have hf : Fn rt S 80 σ0 [(p, cap)] [] [(reg m0 .rsi, 24)] m0 :=
    { ok := h1, hF := by omega, ws := fun _ h ↦ (nomatch h), wsA := List.Pairwise.nil, wr := fun _ h ↦ nomatch h
      rs := fun r hr ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        exact ⟨h2, Nat.zero_lt_succ _, h3⟩ }
  have hf0 : Fn rt S 80 σ0 [(p, cap)] [] [] m0 := { hf with rs := fun _ h ↦ (nomatch h), wr := fun _ h ↦ nomatch h }
  have hB0 : Body rt σ0 [(p, cap)] (Wr S [] m0) R m0 σ0 [(p, cap)] m0 := Body.start hf.pre hR
  have e1 : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm0 : Match (env 80 [] [] [(reg m0 .rsi, 24)] m0 (vr cap p n) 0 m0) entryS m0 :=
    cut_match (sizes := [88, 24]) (regs := [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0)]) (labs := []) (bounds := [])
      (aliases := []) (known := [⟨1, 0, 8, .var 0⟩, ⟨1, 8, 8, .var 1⟩, ⟨1, 16, 8, .var 2⟩]) (ro := [1]) rfl
      ⟨rfl, rfl, trivial⟩ ⟨((ptr_frm 80).trans (frm_top 80 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      trivial ⟨⟨_, BitVec.ofNat 64 cap, rfl, rfl, by rw [e1]; exact at0 v1⟩, ⟨_, p, rfl, rfl, v2⟩,
        ⟨_, BitVec.ofNat 64 n, rfl, rfl, by rw [e2]; exact v3⟩, trivial⟩
  have hlim : LimIn ((frm 80 m0, 80) :: (([] : List Blk) ++ [])) [(0, 0, 80)] := ⟨⟨_, rfl, rfl⟩, trivial⟩
  refine hf.step hp hB0 wins_nil wEntry ⟨trivial, trivial, trivial⟩ rfl hm0 [(0, 0, 80)] hlim (by decide +kernel)
    ⟨fun st' hh hB hs ↦ ?_, fun st' hh hB hs ↦ ?_, trivial⟩
  · -- No name: the capacity would be `2 ^ 64 - 1`.
    have h := congrArg BitVec.toNat (of_decide_eq_true (eq64.symm.trans hh.2.1.1))
    have h : (BitVec.ofNat 64 cap).toNat = (BitVec.ofNat 64 18446744073709551615).toNat := h
    rw [e1, BitVec.toNat_ofNat] at h
    omega
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have pushed : ∀ (o : Nat) (r : Reg64), o + 8 ≤ 88 → (∀ i < 8, findWrite 0 (o + i) wEntry.S1.mem = some (.reg r, i)) →
      WordAt st'.data.dmem (frm 80 m0 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat := fun o r ho hw ↦
    word_written hm (r := 0) (b := frm 80 m0) (sz := 88) rfl ho (v := .reg r) hw
      (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide))
  have hM : Mid rt S σ0 [(p, cap)] R m0 σ0 [(p, cap)] st'.data := by
    refine ⟨hB, (hm.regs .rsp (.ptr 0 8) rfl).trans (ptr_frm 8), (hm.regs .rbp (.ptr 0 72) rfl).trans (ptr_frm 72),
      hm.regs .r12 (.reg .r12) rfl, hm.regs .r13 (.reg .r13) rfl, hm.df.trans h1.1.2.1, fun q hq ↦ ?_⟩
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact pushed 48 .rbx (by decide) (by decide +kernel)
    · exact pushed 56 .r14 (by decide) (by decide +kernel)
    · exact pushed 64 .r15 (by decide) (by decide +kernel)
    · exact pushed 72 .rbp (by decide) (by decide +kernel)
    · exact hf.keep hB0 wins_nil hlim hs rfl (Nat.le_refl _) hf.ret_word
  have hdx : reg st'.data .rdx = p := hm.regs .rdx (.var 1) rfl
  have hcx : reg st'.data .rcx = BitVec.ofNat 64 n := hm.regs .rcx (.var 2) rfl
  have hax : reg st'.data .rax = BitVec.ofNat 64 cap := hm.regs .rax (.var 0) rfl
  have hc : Ctx (fun q ↦ ¬ σ0.own q ∨ InRange tnConst 16 q) p.toNat n st'.data :=
    { hb := by rw [hdx], hn := by rw [hcx, e2], al := h7
      cs := ⟨fun i hi ↦ hB.kept _ (h5 i hi), h6⟩
      rd := by
        rw [hdx]
        refine ⟨fun i hi ↦ hB.kept _ (hmp i (by omega)), ?_⟩
        unfold NoWrap at hnw ⊢
        omega
      no := fun i hi ↦ .inl (by rw [hdx]; exact h1.1.1.2.2.1.1 _ hlive i (Nat.lt_of_lt_of_le hi hn))
      co := fun i hi ↦ .inr (inRange_at h6 hi) }
  refine Eventually.bindR (scan (fun s P h ↦ hrd σ0 m0.dmem h1.1.1.2.1 s P
    (Kraken.Effects.AllAcc.mono (fun _ h ↦ h) (fun _ h ↦ h.elim) h)) hp hc hpc') fun st2 ⟨hk, hd⟩ ↦ ?_
  exact back79 hp hcs hmal hf0 hS hR (p := p) (n := n) (ite_eq_right (by omega)).symm hn (by omega) hd (hM.kp hk)
    ((hk.regs .rax rfl).trans hax) ((hk.regs .rdx rfl).trans hdx) ((hk.regs .rcx rfl).trans hcx)

/-- **`Thread::new` meets its contract.** -/
theorem thread_new_spec (hp : NativeRustcX64.Placed code k) (hcs : CStrFromVecSpec rt S0) (hmal : MallocSpec rt S0)
    (hS : 80 + S0 ≤ S) : ThreadNewSpec rt S :=
  thread_new_specR (tr := step1 Host.exe) (fun _ _ _ _ _ h ↦ Kraken.Effects.AllAcc.all h) hp hcs hmal hS

#guard_axioms thread_new_spec

end

end

end ProverAsm.Runtime.Spawn.ThreadNew
