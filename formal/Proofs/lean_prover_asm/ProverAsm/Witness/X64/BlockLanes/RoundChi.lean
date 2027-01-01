module

public import ProverAsm.Witness.X64.BlockLanes.RoundWalks
public import ProverAsm.Witness.X64.Tramp.Round.Chi
public meta import ProverAsm.Witness.X64.BlockLanes.RoundWalks

/-!
# χ of a round of `block_lanes_into`'s loop on the machine

`run`'s χ (`ProverAsm.Witness.X64.Tramp.Round.Chi`) compiled again: the lane loop (`bChiAt`) reads
`u + 32` from R15 and zeroes R9; the word loop (`bChiInner`) is `run`'s, so its facts are
`InnerCore`'s (`inner_wf`, `inner_match`, `inner_mem`) with this walk's writes (`bwI_bytes`).

- `BHeadOk`, `BInnerOk`: the machine at the lane loop's head, at the word loop's head;
- `bHead_step`, `bInner_step`, `bChi_loop`: as `run`'s, to ι's entry (`bIotaEntry`) with every word
  of the state χ's (`ChiMem`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Model.KeccakGkr.Witness (Buf)

@[expose] public section

/-- The registers χ's loops change. -/
def bChiRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9]

theorem mem_bChiKept {r : Reg64} (h : r ∉ bChiRegs) : r ∈ bChiKept := by
  cases r <;> simp_all [bChiRegs, bChiKept]

/-- **At the lane loop's head**, lane `L`: RAX and RCX the lane's words of the state and of `u`
plus 32, RDX the lane, R15 `u + 32`, the lanes before it done. -/
structure BHeadOk (m : MachineData) (st u : BitVec 64) (U : Buf) (L : Nat) : Prop where
  hL : L < 25
  rax : reg m .rax = st + BitVec.ofNat 64 (32 + 4096 * L)
  rcx : reg m .rcx = u + BitVec.ofNat 64 (32 + 4096 * L)
  rdx : reg m .rdx = BitVec.ofNat 64 L
  r15 : reg m .r15 = u + 32#64
  mem : ChiMem m.dmem st u U (512 * L)

/-- **At the word loop's head**: the word loop's facts (`InnerCore`) and R15 `u + 32`. -/
structure BInnerOk (m : MachineData) (st u : BitVec 64) (U : Buf) (L c : Nat) : Prop where
  core : InnerCore m st u U L c
  r15 : reg m .r15 = u + 32#64

/-- What a piece of χ keeps of the state `m` it starts from: memory but the state's bytes, the
registers but `bChiRegs`, the mapped bytes, the direction flag. -/
def BChiFrame (st : BitVec 64) (m d : MachineData) : Prop :=
  SameOutside m.dmem d.dmem (InRange st 102400) ∧ (∀ r, r ∉ bChiRegs → reg d r = reg m r) ∧
    Kept m.dmem d.dmem ∧ d.df = m.df

section
variable [Kraken.Labels]

/-- The lane loop's head's environment: region 0 `u`. -/
def bhEnv (m : MachineData) (u : BitVec 64) (L : Nat) : Env := (bhT L).env m [(u, 102400)] fun _ ↦ 0

end

end

public section

theorem BChiFrame.trans {st : BitVec 64} {m₁ m₂ m₃ : MachineData} (h₁ : BChiFrame st m₁ m₂)
    (h₂ : BChiFrame st m₂ m₃) : BChiFrame st m₁ m₃ :=
  ⟨(h₁.1.trans h₂.1).mono fun _ h ↦ h.elim id id, fun r hr ↦ (h₂.2.1 r hr).trans (h₁.2.1 r hr),
    fun p hp ↦ h₂.2.2.1 p (h₁.2.2.1 p hp), h₂.2.2.2.trans h₁.2.2.2⟩

variable [Host] {k : Nat}

omit [Host] in
theorem bHeadOk_spec {L : Nat} {o : Option (List Leaf)} (h : bHeadOk L o = true) :
    ∃ S, o = some [⟨[], S, .at 546⟩] ∧ S.mem = [] ∧
      S.reg .rsi = some (.ptr 0 ((32 + 4096 * alongLane L 1 : Nat) : Int)) ∧
      S.reg .rdi = some (.ptr 0 ((32 + 4096 * alongLane L 2 : Nat) : Int)) ∧
      S.reg .r8 = some (.lit 0) ∧ S.reg .r9 = some (.lit 0) ∧
      ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → r ≠ .r9 → S.reg r = (bhT L).S.reg r := by
  unfold bHeadOk at h
  split at h
  · rename_i S
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hm, hsi⟩, hdi⟩, h8⟩, h9⟩, hr⟩ := h
    refine ⟨S, rfl, hm, hsi, hdi, h8, h9, fun r h1 h2 h3 h4 ↦ ?_⟩
    have := hr r (mem_allRegs r)
    simp only [decide_eq_true_eq, h1, h2, h3, h4, or_self, false_or] at this
    exact this
  · cases h

omit [Host] in
/-- The lane loop's head's template's registers. -/
theorem bhT_reg (L : Nat) (r : Reg64) : (bhT L).S.reg r = some (if r = .rdx then .lit L
    else if r = .r15 then .ptr 0 32 else .reg r) := by
  cases r <;> rfl

omit [Host] in
theorem bHead_wf {m : MachineData} {st u : BitVec 64} {U : Buf} {L : Nat} (h : BHeadOk m st u U L) :
    (bhEnv m u L).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro _ hb _ ↦ ?_)
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨h.mem.uMap, h.mem.uNw⟩
  · have : r = 0 := by
      rcases r with _ | r
      · rfl
      · simp at hb
    subst this
    simp [bhT] at hro

theorem bHead_match {m : MachineData} {st u : BitVec 64} {U : Buf} {L : Nat} (h : BHeadOk m st u U L) :
    Match (bhEnv m u L) (bhT L).S m := by
  refine Tpl.match_of (by simp [RegionsOk, bhT]) (fun p hp ↦ ?_) (by simp [bhT]) (by simp [bhT])
    (by simp [bhT]) (by simp [bhT]) (by simp [bhT])
  simp only [bhT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact h.rdx
  · show reg m .r15 = _
    rw [h.r15]
    rfl

/-- **The lane loop's head**: to the word loop's head, offset `0`, nothing written. -/
theorem bHead_step (hp : Placed code k) {m : MachineData} {st u : BitVec 64} {U : Buf} {L : Nat}
    (h : BHeadOk m st u U L) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + bChiInner) ∧
      BInnerOk s.data st u U L 0 ∧ BChiFrame st m s.data) ⟨m, Host.addrOf (k + bChiAt)⟩ := by
  obtain ⟨S, hw, hmem, hsi, hdi, h8, h9, hr⟩ := bHeadOk_spec (bHeadWalk_ok L h.hL)
  have hwf := bHead_wf h
  have hm0 := bHead_match h
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ rfl hm0 ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩,
    trivial⟩
  have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
    hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem]) p (by simp)
  have hkeep : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → r ≠ .r9 → reg s.data r = reg m r :=
    fun r h1 h2 h3 h4 ↦ Match.reg_eq hm0 hm (bhT_reg L r) ((hr r h1 h2 h3 h4).trans (bhT_reg L r))
  have hptr : ∀ N : Nat, (Sym.ptr 0 (N : Int)).eval (bhEnv m u L) = u + BitVec.ofNat 64 N := fun N ↦ by
    show u + BitVec.ofInt 64 (N : Int) = _
    rw [BitVec.ofInt_natCast]
  refine ⟨⟨⟨h.hL, by decide, rfl,
    (hkeep .rax (by decide) (by decide) (by decide) (by decide)).trans h.rax,
    (hkeep .rcx (by decide) (by decide) (by decide) (by decide)).trans h.rcx,
    (hm.regs .rsi _ hsi).trans (hptr _), (hm.regs .rdi _ hdi).trans (hptr _), hm.regs .r8 _ h8,
    (hkeep .rdx (by decide) (by decide) (by decide) (by decide)).trans h.rdx,
    h.mem.of_same (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
      fun k hk ↦ (h.mem.done k (by omega)).congr fun t _ ↦ hsame _⟩,
    (hkeep .r15 (by decide) (by decide) (by decide) (by decide)).trans h.r15⟩,
    (fun p _ ↦ hsame p), (fun r hr' ↦ hkeep r (fun e ↦ hr' (by simp [e, bChiRegs]))
      (fun e ↦ hr' (by simp [e, bChiRegs])) (fun e ↦ hr' (by simp [e, bChiRegs]))
      (fun e ↦ hr' (by simp [e, bChiRegs]))),
    hm.kept_ro hwf, hm.df⟩

/-- **An iteration of the word loop**: back to its head at the next offset; or, after the lane's
last, to the lane loop's head at the next lane; or, after the last lane's, to ι's entry. -/
theorem bInner_step (hp : Placed code k) {m : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat}
    (h : BInnerOk m st u U L c) :
    Eventually (step1 Host.exe) (fun s ↦ BChiFrame st m s.data ∧
      ((s.pc = Host.addrOf (k + bChiInner) ∧ BInnerOk s.data st u U L (c + 64)) ∨
        (s.pc = Host.addrOf (k + bChiAt) ∧ c + 64 = 4096 ∧ BHeadOk s.data st u U (L + 1)) ∨
        (s.pc = Host.addrOf (k + bIotaEntry) ∧ L = 24 ∧ c + 64 = 4096 ∧
          ChiMem s.data.dmem st u U 12800)))
      ⟨m, Host.addrOf (k + bChiInner)⟩ := by
  have hc' := h.core
  have hwf := inner_wf hc'
  have hm0 := inner_match hc'
  have hL := hc'.hL
  have hc := hc'.hc
  have hc64 := hc'.hc64
  have hv34 : (Sym.var 34).eval (iEnv m st u L c) = BitVec.ofNat 64 c := rfl
  have hv35 : (Sym.var 35).eval (iEnv m st u L c) = BitVec.ofNat 64 L := rfl
  have hc0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.var 34)) (.lit 4096)).eval
      (iEnv m st u L c) = decide (64 + c = 4096) :=
    eval_cmp_eq (eval_lit_add hv34 64) (by omega) (by omega)
  have hc1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit 25)).eval
      (iEnv m st u L c) = decide (L + 1 = 25) :=
    eval_cmp_eq (eval_add_lit hv35 1) (by omega) (by omega)
  have leaf : ∀ (S : SState) (d : MachineData), Match (iEnv m st u L c) S d → S.mem = bwI.S0.mem →
      (∀ r ∈ bChiKept, S.reg r = some (.reg r)) →
      S.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) →
      ChiMem d.dmem st u U (512 * L + c / 8 + 8) ∧ BChiFrame st m d ∧
        reg d .r15 = u + 32#64 ∧ reg d .r8 = BitVec.ofNat 64 (c + 64) :=
    fun S d hm hS hk h8 ↦ by
      obtain ⟨hmem, hsame, hkept, hdf⟩ := inner_mem hc' hm (fun i hi ↦ by
          rw [hS]; exact bwI_bytes i hi)
        (by have := bwI_within; unfold writesWithin at this ⊢; rwa [hS])
      have hkeep : ∀ r, r ∉ bChiRegs → reg d r = reg m r := fun r hr ↦
        hm.regs r _ (hk r (mem_bChiKept hr))
      refine ⟨hmem, ⟨hsame, hkeep, hkept, hdf⟩, (hkeep .r15 (by simp [bChiRegs])).trans h.r15, ?_⟩
      refine (hm.regs .r8 _ h8).trans ?_
      rw [eval_lit_add hv34 64, Nat.add_comm]
  have hS1 : ∀ r ∈ bChiKept, bwI.S1.reg r = some (.reg r) := bwI_regs1.2.2.2.2
  have h81 : bwI.S1.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) := bwI_regs1.2.2.1
  have hadd : ∀ (x : BitVec 64) {d : MachineData} {S : SState} {r : Reg64} {j : Nat},
      Match (iEnv m st u L c) S d → S.reg r = some (.bin .add .W64 (.lit 4096) (.var j)) →
      (Sym.var j).eval (iEnv m st u L c) = x + BitVec.ofNat 64 (32 + 4096 * L) →
      reg d r = x + BitVec.ofNat 64 (32 + 4096 * (L + 1)) := fun x {d S r j} hm hr hj ↦ by
    refine (hm.regs r _ hr).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.var j).eval (iEnv m st u L c) = (iEnv m st u L c).vars j from rfl] at hj
    rw [hj, addr_lit, show 4096 + (32 + 4096 * L) = 32 + 4096 * (L + 1) by omega]
  refine walk_then hp bwI hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_,
      fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · have hce : (!decide (64 + c = 4096)) = true := by rw [← hc0]; exact hcs.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hce
    obtain ⟨hmem, hf, h15, h8⟩ := leaf _ _ hm rfl bwI_regs0.2.2.2.2.2.2 bwI_regs0.2.2.2.2.1
    refine ⟨hf, .inl ⟨hpc, ⟨⟨hL, by omega, by omega, (hm.regs .rax _ bwI_regs0.1).trans hc'.rax,
      (hm.regs .rcx _ bwI_regs0.2.1).trans hc'.rcx, (hm.regs .rsi _ bwI_regs0.2.2.1).trans hc'.rsi,
      (hm.regs .rdi _ bwI_regs0.2.2.2.1).trans hc'.rdi, h8, hm.regs .rdx _ bwI_regs0.2.2.2.2.2.1,
      by rwa [show 512 * L + (c + 64) / 8 = 512 * L + c / 8 + 8 by omega]⟩, h15⟩⟩⟩
  · have hce0 : (!decide (64 + c = 4096)) = false := by rw [← hc0]; exact hcs.2.1
    have hce1 : (!decide (L + 1 = 25)) = true := by rw [← hc1]; exact hcs.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hce0
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hce1
    obtain ⟨hmem, hf, h15, -⟩ := leaf _ _ hm bwI_mem hS1 h81
    refine ⟨hf, .inr (.inl ⟨hpc, by omega, ⟨by omega, hadd st hm bwI_regs1.1 hc'.rax,
      hadd u hm bwI_regs1.2.1 hc'.rcx, ?_, h15,
      by rwa [show 512 * (L + 1) = 512 * L + c / 8 + 8 by omega]⟩⟩)⟩
    exact (hm.regs .rdx _ bwI_regs1.2.2.2.1).trans (eval_add_lit hv35 1)
  · have hce0 : (!decide (64 + c = 4096)) = false := by rw [← hc0]; exact hcs.2.1
    have hce1 : (!decide (L + 1 = 25)) = false := by rw [← hc1]; exact hcs.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hce0 hce1
    obtain ⟨hmem, hf, -⟩ := leaf _ _ hm bwI_mem hS1 h81
    exact ⟨hf, .inr (.inr ⟨hpc, by omega, by omega,
      by rwa [show 12800 = 512 * L + c / 8 + 8 by omega]⟩)⟩

/-- χ from the word loop's head, `n` iterations before the last. -/
theorem bChi_loop (hp : Placed code k) {st u : BitVec 64} {U : Buf} : ∀ (n : Nat) {m : MachineData}
    {L c : Nat}, 64 * L + c / 64 + n = 1599 → BInnerOk m st u U L c →
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + bIotaEntry) ∧
      ChiMem s.data.dmem st u U 12800 ∧ BChiFrame st m s.data) ⟨m, Host.addrOf (k + bChiInner)⟩ := by
  intro n
  induction n with
  | zero =>
    intro m L c hn h
    refine (bInner_step hp h).mono fun s ⟨hf, hs⟩ ↦ ?_
    have := h.core.hc
    have := h.core.hc64
    rcases hs with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨hpc, -, -, hmem⟩
    · exact absurd h'.core.hc (by omega)
    · exact absurd h'.hL (by omega)
    · exact ⟨hpc, hmem, hf⟩
  | succ n ih =>
    intro m L c hn h
    refine (bInner_step hp h).bind fun s ⟨hf, hs⟩ ↦ ?_
    have := h.core.hc
    have := h.core.hc64
    obtain ⟨d, pc⟩ := s
    rcases hs with ⟨hpc, h'⟩ | ⟨hpc, hc, h'⟩ | ⟨-, hL, hc, -⟩
    · simp only at hpc
      subst hpc
      exact (ih (by omega) h').mono fun s ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hf.trans h3⟩
    · simp only at hpc
      subst hpc
      refine (bHead_step hp h').bind fun s ⟨hpc2, h2, hf2⟩ ↦ ?_
      obtain ⟨d2, pc2⟩ := s
      simp only at hpc2
      subst hpc2
      exact (ih (by omega) h2).mono fun s ⟨h1, h3, h4⟩ ↦ ⟨h1, h3, hf.trans (hf2.trans h4)⟩
    · omega

end

end ProverAsm.Witness.X64.BlockLanes.Into
