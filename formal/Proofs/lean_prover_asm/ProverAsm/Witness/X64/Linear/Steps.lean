module

public import ProverAsm.Witness.X64.Linear.Values

/-!
# `positions::linear`'s entry, zeroing loops and `d`'s loops on the machine

From the entry state `m0`, `F = frameOf m0`, `a` its RDI, `B` `a`'s words:

- `entry_spec` (`0 → 14`): the pushes and the stack probe, `Base`;
- `z_step`: a zeroing loop's iteration, writing only the frame's 20480 bytes from `lo`;
  `z1_spec` (`14 → 42`, `c`'s loop's head), `z2_spec` (`65 → 89`, `d`'s first head);
- `d_spec` (`89 → 178`): `d`'s five loops, `d`'s 2560 words `Dw B` from `c`'s, to the stores' first
  lane head (`HInv`).
-/

namespace ProverAsm.Witness.X64.Linear

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.Keccak.WitnessXor
open ProverAsm.Witness.X64.Transpose (Keeps keeps_get)
open ProverAsm.Witness.X64.Tramp (bufOf)
open ProverAsm.Witness.X64.Tramp.Round (WordBytes wordBytes_wordOf bufOf_of_wordBytes)
open ProverAsm.Statement.Keccak (LinearPre linearStack positionsBytes)
open ProverAsm.Statement (stackOf)
open ProverAsm.Model.KeccakGkr.Witness (Buf)
open LeanVM.Parameters (keccakRho keccakPi)

@[expose] public section

section
variable [Kraken.Labels]

/-- YMM0 zero. -/
def Zero0 (d : MachineData) : Prop := ∀ j, 64 * j < 512 → lane64 (d.zmms.get512 .mm0) j = 0

/-- `a`'s 12800 words `B`. -/
def AWords (d : DataMem) (a : BitVec 64) (B : Buf) : Prop :=
  ∀ k < 12800, WordBytes d (a + BitVec.ofNat 64 (8 * k)) (B k).toBitVec

/-- `a`'s words at the entry. -/
def bOf (m0 : MachineData) : Buf := bufOf m0.dmem (reg m0 .rdi)

/-- **At `c`'s loop's iteration `n = 64 x + z`** (directive `42`): RAX `a + 81952 + 4096 x`, RCX
`F + 32 + 4096 x`, RDX `x + 1`, R8 `64 z`, `c`'s first `8 n` words. -/
structure CInv (m0 : MachineData) (n : Nat) (d : MachineData) : Prop where
  base : Base m0 d
  rdi : reg d .rdi = reg m0 .rdi
  rax : reg d .rax = reg m0 .rdi + BitVec.ofNat 64 (81952 + 4096 * (n / 64))
  rcx : reg d .rcx = frameOf m0 + BitVec.ofNat 64 (32 + 4096 * (n / 64))
  rdx : reg d .rdx = BitVec.ofNat 64 (n / 64 + 1)
  r8 : reg d .r8 = BitVec.ofNat 64 (64 * (n % 64))
  c : FrameW d.dmem (frameOf m0) 0 (8 * n) (Cw (bOf m0))

/-- **At `d`'s iteration `n = 64 X + z`** (directive `dHead X`): the registers `dRegs X z`, `c`'s
words, `d`'s first `8 n` words. -/
structure DInv (m0 : MachineData) (n : Nat) (d : MachineData) : Prop where
  base : Base m0 d
  rdi : reg d .rdi = reg m0 .rdi
  regs : ∀ p ∈ dRegs (n / 64) (n % 64), reg d p.1 = p.2.eval (fEnv (dT n) d (frameOf m0))
  c : FrameW d.dmem (frameOf m0) 0 2560 (Cw (bOf m0))
  dd : FrameW d.dmem (frameOf m0) 20480 (8 * n) (Dw (bOf m0))

/-- `out`'s position the store of `n = 64 lane + z` writes: `64 PI[lane] + (z + RHO[lane]) % 64`. -/
def dstp (n : Nat) : Nat := 64 * keccakPi (n / 64) + (n % 64 + keccakRho.getD (n / 64) 0) % 64

/-- The first `n` stores done: `out`'s position `dstp n'` holds `outW B n'`. -/
def OutDone (m0 : MachineData) (n : Nat) (d : MachineData) : Prop :=
  ∀ n' < n, ∀ w < 8, WordBytes d.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * (8 * dstp n' + w)))
    (outW (bOf m0) n' w)

/-- **At the stores' lane head `L`** (directive `178`): RDX `L`, RCX `F + 20512 + 4096 L`, RDI
`a + 32 + 4096 L`, R8 `magic`, R9 and R10 the tables, `d`'s words, the first `64 L` stores done
(`OutDone`). -/
structure HInv (m0 : MachineData) (L : Nat) (d : MachineData) : Prop where
  base : Base m0 d
  rdx : reg d .rdx = BitVec.ofNat 64 L
  rcx : reg d .rcx = frameOf m0 + BitVec.ofNat 64 (20512 + 4096 * L)
  rdi : reg d .rdi = reg m0 .rdi + BitVec.ofNat 64 (32 + 4096 * L)
  r8 : reg d .r8 = BitVec.ofNat 64 magic
  r9 : reg d .r9 = (Kraken.label! rhoLabel).toBitVec
  r10 : reg d .r10 = (Kraken.label! piLabel).toBitVec
  dd : FrameW d.dmem (frameOf m0) 20480 2560 (Dw (bOf m0))
  out : OutDone m0 (64 * L) d

end

end

public section

/-! ## Facts -/

theorem zero0_vecOk [Kraken.Labels] {d : MachineData} (h : Zero0 d) (env : Env) :
    VecOk env zeroLanes (d.zmms.get512 .mm0) := fun j hj ↦ by
  rw [h j hj]
  rcases j with _ | _ | j <;> rfl

theorem zero0_of [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    (h : S.vreg .mm0 = some zeroLanes) : Zero0 d := fun j hj ↦ by
  rw [hm.vregs .mm0 _ h j hj]
  rcases j with _ | _ | j <;> rfl

theorem reg_of [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r : Reg64} {v : Sym} (h : S.reg r = some v) : reg d r = v.eval env := hm.regs r v h

section
variable [Kraken.Labels] {m0 : MachineData}

/-- `a`'s words at the entry. -/
theorem awords_m0 (hpre : Pre m0) : AWords m0.dmem (reg m0 .rdi) (bOf m0) := fun k hk ↦ by
  have hmap := hpre.pre.2.2.2.1.1
  have hw := wordBytes_wordOf (d := m0.dmem) (a := reg m0 .rdi + BitVec.ofNat 64 (8 * k))
    fun t ht ↦ by rw [addr_add]; exact hmap _ (by unfold positionsBytes; omega)
  rw [bOf, bufOf_of_wordBytes hw, UInt64.toBitVec_ofBitVec]
  exact hw

/-- `a`'s bytes are none of `W`'s. -/
theorem a_notW (hpre : Pre m0) {i : Nat} (hi : i < 102400) :
    ¬ W m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, ⟨-, hna, hapS⟩, ⟨-, hno, -⟩, hap, -⟩ := hpre.pre
  have hF := hpre.top
  have hr := hpre.rsp0
  have hS : (stackOf m0 linearStack).toNat = (frameOf m0).toNat := rfl
  rintro (h | h)
  all_goals unfold W NoWrap Apart positionsBytes linearStack at *
  · rw [inRange_iff hno, toNat_off hna hi] at h
    omega
  · rw [inRange_iff (by omega), toNat_off hna hi] at h
    omega

/-- `a`'s words stay. -/
theorem awords_base (hpre : Pre m0) {d : MachineData} (hB : Base m0 d) :
    AWords d.dmem (reg m0 .rdi) (bOf m0) := fun k hk ↦
  wordBytes_keep hB.same (awords_m0 hpre k hk) fun t ht ↦ by
    rw [addr_add]
    exact a_notW hpre (i := 8 * k + t) (by omega)

end

/-! ## The entry -/

section
variable [Kraken.Labels]

/-- The entry's environment: region 0 the frame, the pushes and the return address. -/
def eEnv (m0 : MachineData) : Env := eT.env m0 [(frameOf m0, stackSize)] fun _ ↦ 0

end

section
variable [Host] {k : Nat} {m0 : MachineData}

theorem frame_rsp0 (hpre : Pre m0) : rspOf m0 = frameOf m0 + BitVec.ofNat 64 40984 := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_off hpre.top (by decide), hpre.rsp0]

/-- **The entry** (`0 → 14`): the pushes, the probe; RAX `448`, YMM0 zero. -/
theorem entry_spec (hp : Placed code k) (hpre : Pre m0) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 14) ∧ Base m0 s.data ∧
      reg s.data .rax = BitVec.ofNat 64 448 ∧ Zero0 s.data ∧ reg s.data .rdi = reg m0 .rdi)
      ⟨m0, Host.addrOf (k + 0)⟩ := by
  obtain ⟨hrax, hrsp, hz, hk, hw, h1, h2, h3⟩ := wE_facts
  have hwf : (eEnv m0).WFRo := Tpl.wf_of (fun e he ↦ by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hpre.map, hpre.top⟩)
    (fun r r' b b' n n' _ hne hb hb' ↦ by
      rcases r with _ | r
      · rcases r' with _ | r'
        · exact absurd rfl hne
        · simp at hb'
      · simp at hb)
  have hm0 : Match (eEnv m0) eT.S m0 :=
    Tpl.match_of (by simp [RegionsOk, eT, stackSize]) (fun p hp ↦ by
        simp only [eT, List.mem_singleton] at hp
        subst hp
        show rspOf m0 = frameOf m0 + BitVec.ofInt 64 40984
        exact frame_rsp0 hpre)
      (by simp [eT]) (by simp [eT]) (by simp [eT]) (by simp [eT]) (by simp [eT])
  refine ProverAsm.Runtime.walk_thenIn hp wE hwf (.of ⟨ProverAsm.Runtime.rwIn (stack0_in
      (show stackSize ≤ 40992 by decide)), trivial⟩) ⟨trivial, trivial⟩ rfl hm0 ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_,
    reg_of hm hrax, zero0_of hm hz, reg_of hm (keeps_get hk List.mem_cons_self)⟩, trivial⟩
  have hb : (eEnv m0).regions[0]? = some (frameOf m0, stackSize) := rfl
  have hs := (hm.sameOutside_within hwf hw)
  refine ⟨?_, fun r hr ↦ reg_of hm (keeps_get hk (List.mem_cons_of_mem _ hr)),
    hs.mono fun p ⟨q, hq, b, sz, hb', h1, h2⟩ ↦ ?_, hm.kept_ro hwf, hm.df.trans hpre.pre.1,
    wordBytes_of_findWrite hm hb (by decide) h1, wordBytes_of_findWrite hm hb (by decide) h2,
    wordBytes_of_findWrite hm hb (by decide) h3⟩
  · rw [rspOf, hm.regs _ _ hrsp]
    show frameOf m0 + BitVec.ofInt 64 0 = _
    simp
  · simp only [List.mem_singleton] at hq
    subst hq
    rw [hb] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ Option.some.inj hb'
    have := hpre.top
    refine .inr ?_
    rw [inRange_iff (by unfold linearStack; omega)]
    unfold linearStack
    simp only at h1 h2
    omega

end

/-! ## Registers that are literals or frame pointers -/

/-- A literal or a pointer into the frame. -/
def isLP : Sym → Bool
  | .lit _ => true
  | .ptr r _ => r == 0
  | _ => false

theorem isLP_eval [Kraken.Labels] {s : Sym} (h : isLP s = true) (t t' : Tpl) (d d' : MachineData)
    (F : BitVec 64) : s.eval (fEnv t d F) = s.eval (fEnv t' d' F) := by
  cases s with
  | lit n => rfl
  | ptr r o =>
    simp only [isLP, beq_iff_eq] at h
    subst h
    rfl
  | _ => cases h

theorem dRegs_isLP (X z : Nat) : ∀ p ∈ dRegs X z, isLP p.2 = true := by
  unfold dRegs
  repeat' split
  all_goals simp [isLP]

/-- `dRegs`' values do not depend on the state, only on the frame. -/
theorem dRegs_eval [Kraken.Labels] {X z : Nat} {p : Reg64 × Sym} (hp : p ∈ dRegs X z) {t t' : Tpl}
    {d d' : MachineData} {F : BitVec 64} : p.2.eval (fEnv t d F) = p.2.eval (fEnv t' d' F) :=
  isLP_eval (dRegs_isLP X z p hp) t t' d d' F

/-! ## The zeroing loops -/

section
variable [Host] {k : Nat} {m0 : MachineData}

theorem frame_map (hpre : Pre m0) {d : MachineData} (hB : Base m0 d) :
    Mapped d.dmem (frameOf m0) frameSize := fun i hi ↦
  hB.kept _ (hpre.map i (by unfold frameSize at hi; omega))

theorem frame_nw (hpre : Pre m0) : NoWrap (frameOf m0) frameSize := by
  have := hpre.top
  unfold NoWrap frameSize
  omega

/-- **A zeroing loop's iteration `n`**: to the next one's head, or after the last to `exit` with the
registers `last`; memory changes only in the frame's bytes `[lo, lo + 20480)`. -/
theorem z_step (hp : Placed code k) (hpre : Pre m0) {head exit lo : Nat}
    {last : List (Reg64 × Sym)} (hok : ∀ n < zIters, zOk head exit lo last n = true)
    (hlo : lo + 20480 ≤ 40960) {n : Nat} (hn : n < zIters) {d : MachineData} (hB : Base m0 d)
    (hrax : reg d .rax = BitVec.ofNat 64 (448 + 512 * n)) (hz : Zero0 d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ Base m0 s.data ∧
      SameOutside d.dmem s.data.dmem (Within (frameOf m0) lo (lo + 20480)) ∧
      reg s.data .rdi = reg d .rdi ∧
      (n + 1 < zIters → s.pc = Host.addrOf (k + head) ∧
        reg s.data .rax = BitVec.ofNat 64 (448 + 512 * (n + 1)) ∧ Zero0 s.data) ∧
      (n + 1 = zIters → s.pc = Host.addrOf (k + exit) ∧
        ∀ p ∈ last, reg s.data p.1 = p.2.eval (fEnv (zT n) d (frameOf m0))))
      ⟨d, Host.addrOf (k + head)⟩ := by
  obtain ⟨S, hw, hrsp, hregs, hk, hlim, hex⟩ := litOk_spec (hok n hn)
  refine (frame_walk hp hw (frame_map hpre hB) (frame_nw hpre) (stack0_in (by decide)) hB.rsp (fun p hp ↦ ?_)
    (fun p hp ↦ ?_)).monoR fun s ⟨hpc, hm⟩ ↦ ?_
  · simp only [List.mem_singleton] at hp
    subst hp
    exact hrax
  · simp only [List.mem_singleton] at hp
    subst hp
    exact zero0_vecOk hz _
  obtain ⟨hB', hs⟩ := frame_base hpre hB hm hlo hlim hrsp hk
  refine ⟨hB', hs, reg_of hm (hregs _ List.mem_cons_self), fun hlt ↦ ?_, fun heq ↦ ?_⟩
  · have hnx : zNext head (exit, last) n = (head, [(.rax, .lit (448 + 512 * (n + 1)))]) := by
      simp only [zNext, hlt, ite_true]
    rw [hnx] at hpc hregs
    have hex' : (n + 1 == zIters || S.vreg .mm0 == some zeroLanes) = true := hex
    rw [show (n + 1 == zIters) = false from beq_false_of_ne (by omega), Bool.false_or,
      beq_iff_eq] at hex'
    have h1 : reg s.data .rax = (Sym.lit (448 + 512 * (n + 1))).eval (fEnv (zT n) d (frameOf m0)) :=
      reg_of hm (hregs _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have h2 : Zero0 s.data := zero0_of hm hex'
    refine ⟨hpc, ?_, h2⟩
    rw [h1]
    rfl
  · have hnx : zNext head (exit, last) n = (exit, last) := by
      simp only [zNext, show ¬ n + 1 < zIters by omega, ite_false]
    rw [hnx] at hpc hregs
    exact ⟨hpc, fun p hp ↦ reg_of hm (hregs p (List.mem_cons_of_mem _ hp))⟩

/-- **The first zeroing loop** (`14 → 42`): to `c`'s loop's first iteration. -/
theorem z1_spec (hp : Placed code k) (hpre : Pre m0) {d : MachineData} (hB : Base m0 d)
    (hrax : reg d .rax = BitVec.ofNat 64 448) (hz : Zero0 d) (hrdi : reg d .rdi = reg m0 .rdi) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 42) ∧ CInv m0 0 s.data)
      ⟨d, Host.addrOf (k + 14)⟩ := by
  refine count_loop (N := zIters) (P := fun n st ↦ st.pc = Host.addrOf (k + 14) ∧ Base m0 st.data ∧
      reg st.data .rax = BitVec.ofNat 64 (448 + 512 * n) ∧ Zero0 st.data ∧
      reg st.data .rdi = reg m0 .rdi) (fun n st hn ⟨hpc, hB, hrax, hz, hrdi⟩ ↦ ?_) 39 0 _ rfl
    ⟨rfl, hB, hrax, hz, hrdi⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine (z_step hp hpre z1_ok (by decide) hn hB hrax hz).monoR
    fun s ⟨hB', _, hrdi', hnext, hlast⟩ ↦ ?_
  by_cases hlt : n + 1 < zIters
  · obtain ⟨hpc, hrax', hz'⟩ := hnext hlt
    exact .inl ⟨hlt, hpc, hB', hrax', hz', hrdi'.trans hrdi⟩
  · obtain ⟨hpc, hregs⟩ := hlast (by unfold zIters at *; omega)
    have m1 := List.mem_cons_self (a := ((Reg64.rax, Sym.bin .add .W64 (.reg .rdi) (.lit 81952)) :
      Reg64 × Sym)) (l := z1Last.tail)
    have m2 : ((Reg64.rcx, Sym.ptr 0 32) : Reg64 × Sym) ∈ z1Last :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have m3 : ((Reg64.rdx, Sym.lit 1) : Reg64 × Sym) ∈ z1Last :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have m4 : ((Reg64.r8, Sym.lit 0) : Reg64 × Sym) ∈ z1Last :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine .inr ⟨by unfold zIters at *; omega, hpc, ⟨hB', hrdi'.trans hrdi, ?_, ?_, ?_, ?_,
      fun k hk ↦ absurd hk (by omega)⟩⟩
    · rw [hregs _ m1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d .rdi + _ = _
      rw [show reg d .rdi = reg m0 .rdi from hrdi]
    · rw [hregs _ m2]
      rfl
    · rw [hregs _ m3]
      rfl
    · rw [hregs _ m4]
      rfl

omit [Host] in
/-- A frame word of `c` is apart from the bytes from `20480` on. -/
theorem c_not_d {F : BitVec 64} (hF : F.toNat + 40992 ≤ 2 ^ 64) {k t lo : Nat} (hk : k < 2560)
    (ht : t < 8) (hlo : 20480 ≤ lo) (hi : Nat) :
    ¬ Within F lo hi (F + BitVec.ofNat 64 (0 + 8 * k) + BitVec.ofNat 64 t) :=
  not_within hF (by omega) ht (.inl (by omega))

/-- **The second zeroing loop** (`65 → 89`): to `d`'s first iteration, `c`'s words kept. -/
theorem z2_spec (hp : Placed code k) (hpre : Pre m0) {d : MachineData} (hB : Base m0 d)
    (hrax : reg d .rax = BitVec.ofNat 64 448) (hz : Zero0 d) (hrdi : reg d .rdi = reg m0 .rdi)
    (hc : FrameW d.dmem (frameOf m0) 0 2560 (Cw (bOf m0))) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 89) ∧ DInv m0 0 s.data)
      ⟨d, Host.addrOf (k + 65)⟩ := by
  refine count_loop (N := zIters) (P := fun n st ↦ st.pc = Host.addrOf (k + 65) ∧ Base m0 st.data ∧
      reg st.data .rax = BitVec.ofNat 64 (448 + 512 * n) ∧ Zero0 st.data ∧
      reg st.data .rdi = reg m0 .rdi ∧ FrameW st.data.dmem (frameOf m0) 0 2560 (Cw (bOf m0)))
    (fun n st hn ⟨hpc, hB, hrax, hz, hrdi, hc⟩ ↦ ?_) 39 0 _ rfl ⟨rfl, hB, hrax, hz, hrdi, hc⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine (z_step hp hpre z2_ok (by decide) hn hB hrax hz).monoR
    fun s ⟨hB', hs, hrdi', hnext, hlast⟩ ↦ ?_
  have hc' := hc.keep hs fun k hk t ht ↦ c_not_d hpre.top hk ht (Nat.le_refl _) _
  by_cases hlt : n + 1 < zIters
  · obtain ⟨hpc, hrax', hz'⟩ := hnext hlt
    exact .inl ⟨hlt, hpc, hB', hrax', hz', hrdi'.trans hrdi, hc'⟩
  · obtain ⟨hpc, hregs⟩ := hlast (by unfold zIters at *; omega)
    refine .inr ⟨by unfold zIters at *; omega, hpc, ⟨hB', hrdi'.trans hrdi,
      fun p hp ↦ (hregs p hp).trans (dRegs_eval hp), hc', fun k hk ↦ absurd hk (by omega)⟩⟩

/-! ## `d`'s loops -/

omit [Host] in
/-- Each of `d`'s iterations, by the kernel (`d0_ok` to `d4_ok`). -/
theorem d_ok : ∀ n < 320, dOk n = true := by
  intro n hn
  obtain ⟨X, z, hz, rfl⟩ : ∃ X z, z < 64 ∧ n = 64 * X + z := ⟨n / 64, n % 64, by omega, by omega⟩
  have hX : X < 5 := by omega
  rcases X with _ | _ | _ | _ | _ | X
  · rw [show 64 * 0 + z = z by omega]; exact d0_ok z hz
  · rw [show 64 * (0 + 1) + z = 64 + z by omega]; exact d1_ok z hz
  · rw [show 64 * (0 + 1 + 1) + z = 128 + z by omega]; exact d2_ok z hz
  · rw [show 64 * (0 + 1 + 1 + 1) + z = 192 + z by omega]; exact d3_ok z hz
  · rw [show 64 * (0 + 1 + 1 + 1 + 1) + z = 256 + z by omega]; exact d4_ok z hz
  · omega

/-- **`d`'s iteration `n`**: `d`'s position `n`, from `c`'s, to the next iteration or the stores'
first lane head. -/
theorem d_step (hp : Placed code k) (hpre : Pre m0) {n : Nat} (hn : n < 320) {d : MachineData}
    (h : DInv m0 n d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦
      (n + 1 < 320 ∧ s.pc = Host.addrOf (k + dHead ((n + 1) / 64)) ∧ DInv m0 (n + 1) s.data) ∨
      (n + 1 = 320 ∧ s.pc = Host.addrOf (k + 178) ∧ HInv m0 0 s.data))
      ⟨d, Host.addrOf (k + dHead (n / 64))⟩ := by
  obtain ⟨S, hw, hrsp, hregs, hk, hlim, hex⟩ := litOk_spec (d_ok n hn)
  have hF := hpre.top
  refine (frame_walk hp hw (frame_map hpre h.base) (frame_nw hpre) (stack0_in (by decide)) h.base.rsp (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp)).monoR fun s ⟨hpc, hm⟩ ↦ ?_
  · rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact h.regs p hp
  obtain ⟨hB', hs⟩ := frame_base hpre h.base hm (by omega) hlim hrsp hk
  -- The words written: `d`'s position `n`.
  have hex' : (List.range 64).all (fun i ↦ findWrite 0 (20480 + 64 * n + i) S.mem ==
      some (dSym n (i / 8), i % 8)) = true := hex
  have hnew : ∀ w < 8, WordBytes s.data.dmem
      (frameOf m0 + BitVec.ofNat 64 (20480 + 8 * (8 * n + w))) (Dw (bOf m0) (8 * n + w)) := by
    intro w hw'
    have hb : (fEnv (dT n) d (frameOf m0)).regions[0]? = some (frameOf m0, frameSize) := rfl
    have hwb := wordBytes_of_findWrite hm hb (o := 20480 + 64 * n + 8 * w) (by unfold frameSize; omega)
      (v := dSym n w) fun t ht ↦ by
        have := List.all_eq_true.mp hex' (8 * w + t) (List.mem_range.mpr (by omega))
        rw [beq_iff_eq, show 20480 + 64 * n + (8 * w + t) = 20480 + 64 * n + 8 * w + t by omega,
          show (8 * w + t) / 8 = w by omega, show (8 * w + t) % 8 = t by omega] at this
        exact this
    rw [dSym_eval (B := bOf m0) fun x hx z hz ↦ fEnv_load (by
        have := h.c (512 * x + 8 * z + w) (by omega)
        rwa [show 0 + 8 * (512 * x + 8 * z + w) = 4096 * x + 64 * z + 8 * w by omega,
          show 512 * x + 8 * z + w = 8 * (64 * x + z) + w by omega, Cw_eq _ hz hw'] at this)] at hwb
    rw [show 8 * n + w = 8 * (64 * (n / 64) + n % 64) + w by omega, Dw_eq _ (by omega) hw',
      show 20480 + 8 * (8 * (64 * (n / 64) + n % 64) + w) = 20480 + 64 * n + 8 * w by omega]
    exact hwb
  have hc : FrameW s.data.dmem (frameOf m0) 0 2560 (Cw (bOf m0)) :=
    h.c.keep hs fun k hk t ht ↦ c_not_d hF hk ht (by omega) _
  have hdd : FrameW s.data.dmem (frameOf m0) 20480 (8 * (n + 1)) (Dw (bOf m0)) := by
    intro k' hk'
    by_cases hlt : k' < 8 * n
    · exact wordBytes_keep hs (h.dd k' hlt) fun t ht ↦ not_within hF (by omega) ht (.inl (by omega))
    · have := hnew (k' - 8 * n) (by omega)
      rwa [show 8 * n + (k' - 8 * n) = k' by omega] at this
  by_cases hlt : n + 1 < 320
  · have hnx : dNext n = (dHead ((n + 1) / 64),
        (.rdi, .reg .rdi) :: dRegs ((n + 1) / 64) ((n + 1) % 64)) := by
      simp only [dNext, hlt, ite_true]
    rw [hnx] at hpc hregs
    exact .inl ⟨hlt, hpc, hB', (reg_of hm (hregs _ List.mem_cons_self)).trans h.rdi,
      fun p hp ↦ (reg_of hm (hregs p (List.mem_cons_of_mem _ hp))).trans (dRegs_eval hp), hc, hdd⟩
  · have hnx : dNext n = (178, fhRegs) := by
      simp only [dNext, hlt, ite_false]
    rw [hnx] at hpc hregs
    have g : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ fhRegs →
        reg s.data r = v.eval (fEnv (dT n) d (frameOf m0)) := fun hm' ↦ reg_of hm (hregs _ hm')
    have m1 : ((Reg64.rcx, Sym.ptr 0 20512) : Reg64 × Sym) ∈ fhRegs := List.mem_cons_self
    have m2 : ((Reg64.rdx, Sym.lit 0) : Reg64 × Sym) ∈ fhRegs :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have m3 : ((Reg64.r8, Sym.lit magic) : Reg64 × Sym) ∈ fhRegs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have m4 : ((Reg64.r9, Sym.label rhoLabel) : Reg64 × Sym) ∈ fhRegs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have m5 : ((Reg64.r10, Sym.label piLabel) : Reg64 × Sym) ∈ fhRegs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    have m6 : ((Reg64.rdi, Sym.bin .add .W64 (.lit 32) (.reg .rdi)) : Reg64 × Sym) ∈ fhRegs :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    refine .inr ⟨by omega, hpc, ⟨hB', ?_, ?_, ?_, g m3, g m4, g m5,
      by rwa [show n + 1 = 320 by omega] at hdd, fun n' hn' ↦ absurd hn' (by omega)⟩⟩
    · rw [g m2]
      rfl
    · rw [g m1]
      rfl
    · rw [g m6]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show _ + reg d .rdi = _
      rw [h.rdi, BitVec.add_comm]

/-- **`d`'s loops** (`89 → 178`): `d`'s 2560 words, to the stores' first lane head. -/
theorem d_spec (hp : Placed code k) (hpre : Pre m0) {d : MachineData} (h : DInv m0 0 d) :
    Eventually (step1Acc (LinRd m0) (LinWr m0) Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 178) ∧ HInv m0 0 s.data)
      ⟨d, Host.addrOf (k + 89)⟩ :=
  count_loop (N := 320) (P := fun n st ↦ st.pc = Host.addrOf (k + dHead (n / 64)) ∧ DInv m0 n st.data)
    (fun n st hn ⟨hpc, h⟩ ↦ by
      obtain ⟨d, pc⟩ := st
      simp only at hpc
      subst hpc
      exact (d_step hp hpre hn h).monoR fun s hs ↦ hs.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩)
        fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩) 319 0 _ rfl ⟨rfl, h⟩

end

end

end ProverAsm.Witness.X64.Linear
