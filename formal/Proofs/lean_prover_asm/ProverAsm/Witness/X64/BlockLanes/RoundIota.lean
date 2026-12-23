module

public import ProverAsm.Witness.X64.BlockLanes.RoundChi
public import ProverAsm.Witness.X64.Tramp.Round.Iota
public meta import ProverAsm.Witness.X64.BlockLanes.RoundWalks

/-!
# ι of a round of `block_lanes_into`'s loop on the machine

ι's loop (`bIotaAt`) is `run`'s (`ProverAsm.Witness.X64.Tramp.Round.Iota`) with the state's address
in R13 and the round in R14: RAX runs over the positions `0 .. 64`, `bt` tests bit RAX of the round
constant `RC[R14 - 1]`, a set bit inverts the position's 64 bytes. The bounds checks (the round
against 25, the position against 1600) never fail.

- `BIotaOk`: the machine at the loop's head, position `a`;
- `bIota_entry`: from `bIotaEntry` to the loop's head, position 0;
- `bIota_step`, `bIota_loop`: an iteration; the loop to the round's end (`bRoundEnd`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes ProverAsm.Witness.X64.Tramp.Round
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Model.KeccakGkr.Witness (Buf)
open LeanVM.Parameters (keccakRC)

@[expose] public section

section
variable [Kraken.Labels]

/-- **At ι's loop's head**, position `a`, round `r`: RAX `a`, RCX 64, R14 `r`, R13 the state; the
round constant; the state (102400 bytes) apart from it; word `k` of the state `iotaPart r a C k`. -/
structure BIotaOk (m : MachineData) (st : BitVec 64) (r a : Nat) (C : Buf) : Prop where
  ha : a ≤ 64
  hr1 : 1 ≤ r
  hr : r ≤ 24
  rax : reg m .rax = BitVec.ofNat 64 a
  rcx : reg m .rcx = 64#64
  r14 : reg m .r14 = BitVec.ofNat 64 r
  r13 : reg m .r13 = st
  rc : WordBytes m.dmem (rcWordAddr r) (keccakRC.getD (r - 1) 0).toBitVec
  rcNw : NoWrap (rcWordAddr r) 8
  stMap : Mapped m.dmem st 102400
  stNw : NoWrap st 102400
  apartRc : Apart st 102400 (rcWordAddr r) 8
  words : ∀ k < 12800, WordBytes m.dmem (st + BitVec.ofNat 64 (8 * k)) (iotaPart r a C k).toBitVec

/-- ι's loop's environment: position `a`'s 64 bytes of the state, the round constant. -/
def bRlEnv (m : MachineData) (st : BitVec 64) (r a : Nat) : Env :=
  brlT.env m [(st + BitVec.ofNat 64 (64 * a), 64), (rcWordAddr r, 8)] (rlVars st r a)

/-- ι's entry's environment. -/
def bR0Env (m : MachineData) (r : Nat) : Env := br0T.env m [] fun _ ↦ BitVec.ofNat 64 r

end

end

public section

variable [Host] {k : Nat}

/-- **ι's loop's head again**, at position `a'`. -/
theorem BIotaOk.next {m d : MachineData} {st : BitVec 64} {r a a' : Nat} {C : Buf}
    (h : BIotaOk m st r a C) (ha' : a' ≤ 64) (hs : SameOutside m.dmem d.dmem (InRange st 102400))
    (hk : Kept m.dmem d.dmem) (hrax : reg d .rax = BitVec.ofNat 64 a') (hrcx : reg d .rcx = 64#64)
    (h14 : reg d .r14 = reg m .r14) (h13 : reg d .r13 = reg m .r13)
    (hw : ∀ k < 12800, WordBytes d.dmem (st + BitVec.ofNat 64 (8 * k)) (iotaPart r a' C k).toBitVec) :
    BIotaOk d st r a' C where
  ha := ha'
  hr1 := h.hr1
  hr := h.hr
  rax := hrax
  rcx := hrcx
  r14 := h14.trans h.r14
  r13 := h13.trans h.r13
  rc := h.rc.congr fun _ ht ↦ hs _ (not_inRange_of_apart h.apartRc h.stNw h.rcNw ht)
  rcNw := h.rcNw
  stMap i hi := hk _ (h.stMap i hi)
  stNw := h.stNw
  apartRc := h.apartRc
  words := hw

theorem bIota_entry (hp : Placed code k) {m : MachineData} {r : Nat} (hr : r ≤ 24)
    (h14 : reg m .r14 = BitVec.ofNat 64 r) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + bIotaAt) ∧
      reg s.data .rax = 0#64 ∧ reg s.data .rcx = 64#64 ∧
      (∀ p, s.data.dmem.get? p = m.dmem.get? p) ∧ (∀ r, r ∉ iotaRegs → reg s.data r = reg m r) ∧
      s.data.df = m.df) ⟨m, Host.addrOf (k + bIotaEntry)⟩ := by
  have hwf : (bR0Env m r).WFRo :=
    Tpl.wf_of (fun e he ↦ by simp at he) (fun _ _ _ _ _ _ _ _ hb _ ↦ by simp at hb)
  have hv : (Sym.var 41).eval (bR0Env m r) = BitVec.ofNat 64 r := rfl
  have hm0 : Match (bR0Env m r) br0T.S m := by
    refine Tpl.match_of (by simp [RegionsOk, br0T]) (fun p hp ↦ ?_) (by simp [br0T]) (fun p hp ↦ ?_)
      (by simp [br0T]) (by simp [br0T]) (by simp [br0T])
    · simp only [br0T, List.mem_singleton] at hp
      subst hp
      exact h14
    · simp only [br0T, List.mem_singleton] at hp
      subst hp
      show (BitVec.ofNat 64 r).toNat < 25
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  refine walk_then hp bwR0 hwf ⟨trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨_, hcs, _⟩ ↦ ?_, fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩, trivial⟩
  · have hc : decide (r = 25) = true := by
      rw [← eval_cmp_eq2 hv (rfl : (Sym.lit 25).eval (bR0Env m r) = BitVec.ofNat 64 25) (by omega)
        (by omega)]
      exact hcs.1
    simp only [decide_eq_true_eq] at hc
    omega
  · obtain ⟨hax, hcx, hmem, hk⟩ := bwR0_regs
    have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem]) p (by simp)
    refine ⟨hm.regs .rax _ hax, hm.regs .rcx _ hcx, hsame, fun q hq ↦ ?_, hm.df⟩
    have hq' : q ∈ bIotaKept := by cases q <;> simp_all [iotaRegs, bIotaKept]
    have := hm.regs q _ (hk q hq')
    by_cases h14' : q = .r14
    · subst h14'
      rw [h14]
      exact this
    · simp only [h14', ↓reduceIte] at this
      exact this

theorem bRl_match {m : MachineData} {st : BitVec 64} {r a : Nat} {C : Buf} (h : BIotaOk m st r a C) :
    Match (bRlEnv m st r a) brlT.S m := by
  have hrc : rcAddr.eval (bRlEnv m st r a) = rcWordAddr r + BitVec.ofInt 64 0 := by
    simp only [rcAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, rcWordAddr, BitVec.ofInt_ofNat,
      BitVec.add_zero]
    rw [show (bRlEnv m st r a).vars 41 = BitVec.ofNat 64 r from rfl]
    apply BitVec.eq_of_toNat_eq
    -- Rewrites only: a `simp` with `BitVec.toNat_ofNat` here makes the kernel's check run out of memory.
    have h8 : (8#64).toNat = 8 := rfl
    have hr1 := h.hr1
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat r 64,
      BitVec.toNat_ofNat 18446744073709551608 64, BitVec.toNat_add, BitVec.toNat_ofNat (8 * (r - 1)) 64,
      h8]
    show (((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec.toNat + r % 2 ^ 64 * 8 % 2 ^ 64) % 2 ^ 64 +
        18446744073709551608 % 2 ^ 64) % 2 ^ 64 =
      ((Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec.toNat + 8 * (r - 1) % 2 ^ 64) % 2 ^ 64
    have := (Kraken.label! ProverAsm.Statement.Keccak.rcLabel).toBitVec.isLt
    omega
  have hpos : posAddr.eval (bRlEnv m st r a) = (st + BitVec.ofNat 64 (64 * a)) + BitVec.ofInt 64 0 := by
    simp only [posAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [show (bRlEnv m st r a).vars 50 = st from rfl,
      show (bRlEnv m st r a).vars 40 = BitVec.ofNat 64 a from rfl]
    apply congrArg (st + ·)
    apply BitVec.eq_of_toNat_eq
    rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    simp only [show Width.W64.bits = 64 from rfl]
    omega
  refine Tpl.match_of (by simp [RegionsOk, brlT]) (fun p hp ↦ ?_) (by simp [brlT])
    (by simp [brlT]) (fun p hp ↦ ?_) (by simp [brlT]) (fun p hp ↦ ?_)
  · simp only [brlT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h.r13
    · exact h.r14
    · exact h.rax
    · exact h.rcx
  · simp only [brlT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hrc
    · exact hpos
  · simp only [brlT, List.mem_singleton] at hp
    subst hp
    intro j hj
    have : j < 8 := by change 64 * j < 512 at hj; omega
    simp only [vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this,
      Option.map_some, Option.getD_some]
    rfl

theorem bIota_step (hp : Placed code k) {m : MachineData} {st : BitVec 64} {r a : Nat} {C : Buf}
    (h : BIotaOk m st r a C) :
    Eventually (step1 Host.exe) (fun s ↦ IotaFrame st m s.data ∧
      ((s.pc = Host.addrOf (k + bIotaAt) ∧ a < 64 ∧ BIotaOk s.data st r (a + 1) C) ∨
        (s.pc = Host.addrOf (k + bRoundEnd) ∧ a = 64 ∧ BIotaOk s.data st r 64 C)))
      ⟨m, Host.addrOf (k + bIotaAt)⟩ := by
  have ha := h.ha
  have hr := h.hr
  have hstnw := h.stNw
  unfold NoWrap at hstnw
  have e0 : (st + BitVec.ofNat 64 (64 * a)).toNat = st.toNat + 64 * a := toNat_add_ofNat _ _ (by omega)
  have hwf : (bRlEnv m st r a).WFRo := by
    refine Tpl.wf_of (fun e he ↦ ?_) (fun q q' b b' n n' hro hne hb hb' ↦ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨fun i hi ↦ by rw [addr_add]; exact h.stMap _ (by omega),
          show (st + BitVec.ofNat 64 (64 * a)).toNat + 64 ≤ 2 ^ 64 by omega⟩
      · exact ⟨h.rc.mapped, h.rcNw⟩
    · have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [List.length_cons, List.length_nil] at hlt
      have hq : q = 0 := by
        rcases q with _ | _ | q
        · rfl
        · exact absurd (by simp [brlT]) hro
        · omega
      subst hq
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have h1 := h.apartRc
      unfold Apart at h1 ⊢
      rw [e0]
      rcases q' with _ | _ | q'
      · exact absurd rfl hne
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        omega
      · simp at hb'
  have hv40 : (Sym.var 40).eval (bRlEnv m st r a) = BitVec.ofNat 64 a := rfl
  have hm0 := bRl_match h
  have hrc : (bRlEnv m st r a).load 1 0 8 = (keccakRC.getD (r - 1) 0).toBitVec :=
    load_of_wordBytes fun t ht ↦ by rw [Nat.zero_add]; exact h.rc t ht
  have hbit : a < 64 → (SBool.cmp .bit .W64 (.load 1 0 8) (.var 40)).eval (bRlEnv m st r a) =
      rcBitOf r a := fun ha' ↦ by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hrc, rcBitOf]
    show (keccakRC.getD (r - 1) 0).toBitVec.getLsbD ((BitVec.ofNat 64 a).toNat % 64) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : (SBool.cmp .eq .W64 (.lit 64) (.var 40)).eval (bRlEnv m st r a) = decide (64 = a) :=
    eval_cmp_eq2 rfl hv40 (by omega) (by omega)
  have h1600 : (SBool.cmp .ult .W64 (.var 40) (.lit 1600)).eval (bRlEnv m st r a) = decide (a < 1600) :=
    eval_cmp_ult hv40 rfl (by omega) (by omega)
  obtain ⟨hax0, hcx0, hax1, hcx1, hax3, hcx3, hkept⟩ := bwRL_regs
  have keep : ∀ {S : SState} {d : MachineData}, Match (bRlEnv m st r a) S d →
      (∀ q ∈ bIotaKept, S.reg q = brlT.S.reg q) → ∀ q, q ∉ iotaRegs → reg d q = reg m q :=
    fun {S d} hm hk q hq ↦ by
      have hq' : q ∈ bIotaKept := by cases q <;> simp_all [iotaRegs, bIotaKept]
      have ⟨v, hv⟩ : ∃ v, brlT.S.reg q = some v := by cases q <;> exact ⟨_, rfl⟩
      exact Match.reg_eq hm0 hm hv ((hk q hq').trans hv)
  refine walk_then hp bwRL hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_,
      fun s ⟨_, hcs, _⟩ ↦ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · -- Out: the last position.
    have hc : decide (64 = a) = true := by rw [← h64]; exact hcs.1
    simp only [decide_eq_true_eq] at hc
    subst hc
    have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, bwRL_nil.1]) p (by simp)
    have hk := keep hm fun q hq ↦ (hkept q hq).1
    refine ⟨⟨fun p _ ↦ hsame p, hk, fun p hp ↦ by rw [hsame]; exact hp, hm.df⟩, .inr ⟨hpc, rfl, ?_⟩⟩
    exact h.next (Nat.le_refl _) (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
      (hm.regs .rax _ hax0) (hm.regs .rcx _ hcx0) (hk .r14 (by simp [iotaRegs]))
      (hk .r13 (by simp [iotaRegs])) fun k hk' ↦ (h.words k hk').congr fun t _ ↦ hsame _
  · -- The bit is clear: the next position, nothing written.
    have hc64 : decide (64 = a) = false := by rw [← h64]; exact hcs.2.1
    simp only [decide_eq_false_iff_not] at hc64
    have hb : (!rcBitOf r a) = true := by rw [← hbit (by omega)]; exact hcs.1
    simp only [Bool.not_eq_true'] at hb
    have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, bwRL_nil.2]) p (by simp)
    have hk := keep hm fun q hq ↦ (hkept q hq).2.1
    refine ⟨⟨fun p _ ↦ hsame p, hk, fun p hp ↦ by rw [hsame]; exact hp, hm.df⟩, .inl ⟨hpc, by omega, ?_⟩⟩
    refine h.next (by omega) (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
      ((hm.regs .rax _ hax1).trans (eval_add_lit hv40 1)) (hm.regs .rcx _ hcx1)
      (hk .r14 (by simp [iotaRegs])) (hk .r13 (by simp [iotaRegs])) fun k hk' ↦ ?_
    have e : iotaPart r (a + 1) C k = iotaPart r a C k := by
      unfold iotaPart
      by_cases hka : k / 8 = a
      · rw [hka] at *; simp [hb]
      · simp only [show k / 8 < a + 1 ↔ k / 8 < a by omega]
    rw [e]
    exact (h.words k hk').congr fun t _ ↦ hsame _
  · -- The bounds check: the position is below 1600.
    have hc : (!decide (a < 1600)) = true := by rw [← h1600]; exact hcs.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    omega
  · -- The bit is set: the position's words inverted.
    have hc64 : decide (64 = a) = false := by rw [← h64]; exact hcs.2.2.1
    simp only [decide_eq_false_iff_not] at hc64
    have hb : (!rcBitOf r a) = false := by rw [← hbit (by omega)]; exact hcs.2.1
    simp only [Bool.not_eq_false'] at hb
    have hk := keep hm fun q hq ↦ (hkept q hq).2.2
    have hkept' : Kept m.dmem s.data.dmem := hm.kept_ro hwf
    have hsame0 : SameOutside m.dmem s.data.dmem (InRange (st + BitVec.ofNat 64 (64 * a)) 64) := by
      refine (hm.sameOutside_within hwf bwRL_within).mono fun x ⟨p, hp, b, sz, hb', h1, h2⟩ ↦ ?_
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [bRlEnv, Tpl.env, Env.ofMachine, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
    have hsame : SameOutside m.dmem s.data.dmem (InRange st 102400) := hsame0.mono fun x hx ↦ by
      rw [inRange_iff (by omega)] at hx
      rw [inRange_iff hstnw]
      omega
    have hflip : ∀ i < 64, s.data.dmem.get? (st + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 i) =
        some (byteOf (~~~ iotaPart r a C (8 * a + i / 8)).toBitVec (i % 8)) := fun i hi ↦ by
      rw [hm.mem 0 _ 64 rfl i hi]
      unfold memByte
      rw [bwRL_bytes i hi]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, onesLane_eval, BitVec.allOnes_xor]
      rw [load_of_wordBytes (x := (iotaPart r a C (8 * a + i / 8)).toBitVec) fun t ht ↦ by
        show m.dmem.get? (st + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 (8 * (i / 8) + t)) = _
        rw [addr_add]
        exact (h.words _ (by omega)).get (by omega) ht]
      rfl
    have hult65 := eval_cmp_ult (env := bRlEnv m st r a) (eval_add_lit hv40 1)
      (rfl : (Sym.lit 65).eval (bRlEnv m st r a) = BitVec.ofNat 64 65) (by omega) (by omega)
    refine ⟨⟨hsame, hk, hkept', hm.df⟩, .inl ⟨hpc, by omega, ?_⟩⟩
    refine h.next (by omega) hsame hkept' ((hm.regs .rax _ hax3).trans (eval_add_lit hv40 1)) ?_
      (hk .r14 (by simp [iotaRegs])) (hk .r13 (by simp [iotaRegs])) fun k hk' ↦ ?_
    · refine (hm.regs .rcx _ hcx3).trans ?_
      have hc : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 65))).eval
          (bRlEnv m st r a) = false := by
        show (!_) = false
        rw [hult65]
        simp only [Bool.not_eq_false', decide_eq_true_eq]
        omega
      simp only [Sym.eval, hc, Bool.false_eq_true, ↓reduceIte]
    · by_cases hka : k / 8 = a
      · have e : iotaPart r (a + 1) C k = ~~~ iotaPart r a C (8 * a + (k - 8 * a)) := by
          rw [show 8 * a + (k - 8 * a) = k by omega]
          unfold iotaPart
          simp [hka, hb]
        rw [e]
        intro t ht
        have := hflip (8 * (k - 8 * a) + t) (by omega)
        rw [show (8 * (k - 8 * a) + t) / 8 = k - 8 * a by omega,
          show (8 * (k - 8 * a) + t) % 8 = t by omega, addr_add] at this
        rw [addr_add, show 8 * k + t = 64 * a + (8 * (k - 8 * a) + t) by omega, this]
      · have e : iotaPart r (a + 1) C k = iotaPart r a C k := by
          unfold iotaPart
          simp only [show k / 8 < a + 1 ↔ k / 8 < a by omega]
        rw [e]
        refine (h.words k hk').congr fun t ht ↦ hsame0 _ fun hin ↦ ?_
        rw [inRange_iff (by omega), e0, addr_add, toNat_add_ofNat _ _ (by omega)] at hin
        omega

/-- **ι's loop**, from position `a = 64 - n`: the machine reaches the round's end with ι's
words. -/
theorem bIota_loop (hp : Placed code k) {st : BitVec 64} {r : Nat} {C : Buf} : ∀ (n : Nat)
    {m : MachineData} {a : Nat}, a + n = 64 → BIotaOk m st r a C →
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + bRoundEnd) ∧
      BIotaOk s.data st r 64 C ∧ IotaFrame st m s.data) ⟨m, Host.addrOf (k + bIotaAt)⟩ := by
  intro n
  induction n with
  | zero =>
    intro m a hn h
    refine (bIota_step hp h).mono fun s ⟨hf, hs⟩ ↦ ?_
    rcases hs with ⟨-, ha, -⟩ | ⟨hpc, -, h'⟩
    · omega
    · exact ⟨hpc, h', hf⟩
  | succ n ih =>
    intro m a hn h
    refine (bIota_step hp h).bind fun s ⟨hf, hs⟩ ↦ ?_
    obtain ⟨d, pc⟩ := s
    rcases hs with ⟨hpc, -, h'⟩ | ⟨-, ha, -⟩
    · simp only at hpc
      subst hpc
      exact (ih (by omega) h').mono fun s ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hf.trans h3⟩
    · omega

end

end ProverAsm.Witness.X64.BlockLanes.Into
