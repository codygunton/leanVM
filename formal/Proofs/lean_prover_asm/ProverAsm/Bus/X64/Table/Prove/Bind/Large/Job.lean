module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.JobState
public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.JobWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.JobWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.Table.Prove.Join
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Runtime.X64.Reach
import Elf.X64.Sym.Div
import Elf.X64.Sym.Cfg.Div
import all ProverAsm.Bus.X64.Table.Prove.Bind.Ready
import ProverAsm.Heavy

/-!
# The fold of a large table: the job's words (3785 to 4109)

- `div_to`: one `div` by R10, of 64 or of 32 bits.
- `job_words`: from the fold's start to the allocation of the slots. The three divisions are of a quarter's vectors by a chunk's, so each gives the count of the tasks. The three checks of a length hold.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

public section

section
variable [Host]

/-- **A `div` by R10**, the high half of the dividend zero: the quotient in RAX, the remainder in RDX, and the rest as it was. -/
theorem div_to {m : MachineData} {w : Width} (hw : w = .W32 ∨ w = .W64) {k a b : Nat} (hk : [divDir w .r10].IsInfixAt Host.prog k) (h0 : reg m .rdx = BitVec.ofNat 64 0)
    (ha : low w (reg m .rax) = low w (BitVec.ofNat 64 a)) (hr : reg m .r10 = BitVec.ofNat 64 b) (hA : a < 2 ^ w.bits) (hB : b < 2 ^ w.bits) (hp : 0 < b) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ reg st.data .rax = BitVec.ofNat 64 (a / b) ∧ reg st.data .rdx = BitVec.ofNat 64 (a % b) ∧ st.data.dmem = m.dmem ∧ st.data.df = m.df ∧
      ∀ r, r ≠ .rax → r ≠ .rdx → reg st.data r = reg m r) ⟨m, Host.addrOf k⟩ := by
  refine (Host.eventually_of_interpE (env := jobT.envAt 0 (fun _ ↦ 0) m) hk ?_).step1
  have hr' : m.regs.get64 .r10 = BitVec.ofNat 64 b := hr
  have h0' : low w (m.regs.get64 .rdx) = 0 := by rw [show m.regs.get64 .rdx = BitVec.ofNat 64 0 from h0]; rcases hw with rfl | rfl <;> rfl
  have ha' : low w (m.regs.get64 .rax) = low w (BitVec.ofNat 64 a) := ha
  have key : ∀ (q rm : BitVec 64) (st : StatusFlags), q = BitVec.ofNat 64 (a / b) → rm = BitVec.ofNat 64 (a % b) → ∀ m' : MachineData, m' = { m with regs := (m.regs.set64 .rax q).set64 .rdx rm, status := st } →
      reg m' .rax = BitVec.ofNat 64 (a / b) ∧ reg m' .rdx = BitVec.ofNat 64 (a % b) ∧ m'.dmem = m.dmem ∧ m'.df = m.df ∧ ∀ r, r ≠ .rax → r ≠ .rdx → reg m' r = reg m r := by
    rintro q rm st rfl rfl m' rfl
    refine ⟨?_, show ((m.regs.set64 .rax _).set64 .rdx _).get64 .rdx = _ from get64_set64_self _ _ _, rfl, rfl, fun r h1 h2 ↦ ?_⟩
    · exact (show ((m.regs.set64 .rax _).set64 .rdx _).get64 .rax = _ from get64_set64_ne _ _ (by decide)).trans (get64_set64_self _ _ _)
    · exact (get64_set64_ne _ _ (Ne.symm h2)).trans (get64_set64_ne _ _ (Ne.symm h1))
  have la : (low w (BitVec.ofNat 64 a)).toNat = a := by rcases hw with rfl | rfl <;> simp [low, Width.bits] at hA ⊢ <;> omega
  have lb : (low w (BitVec.ofNat 64 b)).toNat = b := by rcases hw with rfl | rfl <;> simp [low, Width.bits] at hB ⊢ <;> omega
  have ha64 : a < 18446744073709551616 := Nat.lt_of_lt_of_le hA (by rcases hw with rfl | rfl <;> decide)
  have hb64 : b < 18446744073709551616 := Nat.lt_of_lt_of_le hB (by rcases hw with rfl | rfl <;> decide)
  have hn : a / b < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hA
  have hmod : a % b < 2 ^ w.bits := Nat.lt_of_le_of_lt (Nat.mod_le _ _) hA
  have hne : low w (BitVec.ofNat 64 b) ≠ 0 := fun h ↦ by have := congrArg BitVec.toNat h; rw [lb] at this; simp at this; omega
  rcases hw with rfl | rfl <;>
    simp only [Directive.interp, Instr.interp, Kraken.X64.Operation.interp, RegOrMem.interp, Kraken.Effects.AllAcc, get_low, h0', ha', hr']
  all_goals
    rw [ite_eq_right (by simp only [la, lb]; simp; exact ⟨hne, by simpa [Width.bits] using hn⟩)]
    intro st
    refine ⟨rfl, key _ _ st ?_ ?_ _ rfl⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp [Width.bits, la, lb] at hn hA hmod ⊢
    simp only [Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hmod]

omit [Host] in
/-- A quarter's vectors by a chunk's, rounded up, as the code computes it from a quotient and a remainder. -/
theorem ceil_eval {b w : Nat} (hb : b < 2 ^ 58) (hw : 0 < w) (hq : b * w < 2 ^ 58) :
    BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (b * w / (32 * w))) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.ult.apply .W64 (BitVec.ofNat 64 (b * w % (32 * w))) (BitVec.ofNat 64 1) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (taskCount b foldBlocks) := by
  have h1 : b * w / (32 * w) = b / 32 := Nat.mul_div_mul_right b 32 hw
  have h2 : b * w % (32 * w) = b % 32 * w := Nat.mul_mod_mul_right w b 32
  have h3 : b % 32 * w ≤ b * w := Nat.mul_le_mul_right _ (Nat.mod_le _ _)
  have h4 : b % 32 = 0 ∨ 1 ≤ b % 32 * w := (Nat.eq_zero_or_pos (b % 32)).imp_right fun h ↦ Nat.mul_pos h hw
  have h5 : b % 32 = 0 → b % 32 * w = 0 := fun h ↦ by rw [h, Nat.zero_mul]
  rw [h1, h2, ult64, ofNat_word (by omega), ofNat_word (by decide), sub64, sub64]
  unfold taskCount foldBlocks
  apply BitVec.eq_of_toNat_eq
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

omit [Host] in
/-- The code's test whether two words have 32 bits. -/
theorem both32 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = decide (a < 2 ^ 32 ∧ b < 2 ^ 32) := by
  rw [eq64, or64, shr64 _ (by decide)]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, ofNat_word ha, ofNat_word hb, Nat.shiftRight_eq_div_pow] at this
    have h1 : a ≤ a ||| b := Nat.left_le_or
    have h2 : b ≤ a ||| b := Nat.right_le_or
    simp at this
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, ofNat_word ha, ofNat_word hb, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.or_lt_two_pow h1 h2)]
    rfl

omit [Host] in
theorem trunc32 {n : Nat} (hn : n < 2 ^ 32) : UnOp.trunc.apply .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := ProverAsm.Commit.X64.Absorb.trunc32_apply hn

variable {c : TCall} {k r i : Nat} {X : State} {v : BitVec 64 × Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **What the three divisions have in common**: the job's words, and the registers, with RSI `si` and RDI `di`. -/
structure Around [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (w : Width) (si di : BitVec 64) (m : MachineData) : Prop where
  at_ : JobAt c r i X v σ' lines P d rk sp bytes pv m
  regs : Regs i P m
  r10 : reg m .r10 = BitVec.ofNat 64 (32 * widthOf c r i d)
  rcx : reg m .rcx = BitVec.ofNat 64 (quarterOf c r i d)
  rsi : reg m .rsi = si
  rdi : reg m .rdi = di
  fits : quarterOf c r i d < 2 ^ w.bits ∧ 32 * widthOf c r i d < 2 ^ w.bits

/-- **At a division.** -/
structure PreDiv [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (w : Width) (si di : BitVec 64) (m : MachineData) : Prop extends Around c r i X v σ' lines P d rk sp bytes pv w si di m where
  rdx : reg m .rdx = BitVec.ofNat 64 0
  rax : low w (reg m .rax) = low w (BitVec.ofNat 64 (quarterOf c r i d))

/-- **After it.** -/
structure PostDiv [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (w : Width) (si di : BitVec 64) (m : MachineData) : Prop extends Around c r i X v σ' lines P d rk sp bytes pv w si di m where
  rax : reg m .rax = BitVec.ofNat 64 (quarterOf c r i d / (32 * widthOf c r i d))
  rdx : reg m .rdx = BitVec.ofNat 64 (quarterOf c r i d % (32 * widthOf c r i d))

omit [Host] in
theorem JobAt.width_pos [Kraken.Labels] : 0 < widthOf c r i d := by show 0 < 1 + 2 * _; omega

/-- The table of the machine's threads, set up. -/
theorem topo_seen (H : HomeC c) {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC c (depth c.m0) σ' lines own m) :
    Seen c.S c.m0 m.dmem (addrOf topologyLabel, 20) ∧ ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0#64 := by
  obtain ⟨perf, eff, t0, t8, t16, -⟩ := hk.ready.1.1
  refine ⟨⟨Nat.succ_pos 19, H.wraps.1, fun j hj ↦ ?_, fun q hq ↦ (H.poolByte (.inl (.inr (.inl hq)))).1⟩, .of (v := 0#64) t16 rfl⟩
  simp only at hj
  rcases Nat.lt_or_ge j 8 with h1 | h1
  · exact t0.1 j h1
  rcases Nat.lt_or_ge j 16 with h2 | h2
  · have := t8.1 (j - 8) (by omega)
    rwa [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  · have := t16.1 (j - 16) (by omega)
    rwa [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 16 + (j - 16) = j by omega] at this

/-- **A division.** -/
theorem div_st (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat} (hj : tableCode[j]? = some (divDir w .r10)) {si di : BitVec 64} :
    Stretch k j (PreDiv c r i X v σ' lines P d rk sp bytes pv w si di) (At k (j + 1) (PostDiv c r i X v σ' lines P d rk sp bytes pv w si di)) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.at_.held.keptC H
  refine (div_to hw (placed_infix hp hj) h.rdx h.rax h.r10 h.fits.1 h.fits.2 (Nat.mul_pos (by decide) JobAt.width_pos)).mono fun st ⟨a1, a2, a3, a4, a5, a6⟩ ↦ .inl ⟨a1, ?_⟩
  have sm : ∀ q, st.data.dmem.get? q = m.dmem.get? q := fun q ↦ by rw [a4]
  have k1 : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st.data := hk.congr H (by omega) ((a6 .rsp (by decide) (by decide)).trans hk.rsp) a5 sm
  exact ⟨⟨h.at_.stay he H (L := []) (stay_eq (a6 .rbp (by decide) (by decide)) sm) k1, ⟨(a6 _ (by decide) (by decide)).trans h.regs.r14, (a6 _ (by decide) (by decide)).trans h.regs.r15, (a6 _ (by decide) (by decide)).trans h.regs.r12⟩,
    (a6 _ (by decide) (by decide)).trans h.r10, (a6 _ (by decide) (by decide)).trans h.rcx, (a6 _ (by decide) (by decide)).trans h.rsi, (a6 _ (by decide) (by decide)).trans h.rdi, h.fits⟩, a2, a3⟩

/-- **Between the first two divisions.** -/
theorem div_one (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {di : BitVec 64} {w : Width} {j : Nat} (hj : w = .W64 ∧ j = 3851 ∨ w = .W32 ∧ j = 4055) :
    Stretch k j (PostDiv c r i X v σ' lines P d rk sp bytes pv w (BitVec.ofNat 64 (quarterOf c r i d)) di) fun st ↦
      At k 4065 (PreDiv c r i X v σ' lines P d rk sp bytes pv .W64 (BitVec.ofNat 64 (quarterOf c r i d)) (BitVec.ofNat 64 (tasksN c r))) st ∨
      At k 4071 (PreDiv c r i X v σ' lines P d rk sp bytes pv .W32 (BitVec.ofNat 64 (quarterOf c r i d)) (BitVec.ofNat 64 (tasksN c r))) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.at_.held.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.at_.sizes he H
  have hw0 : widthOf c r i d ≤ quarterOf c r i d := Nat.le_mul_of_pos_left _ z2
  have hb0 : blocksOf c r ≤ quarterOf c r i d := Nat.le_mul_of_pos_right _ z3
  obtain ⟨t1, t2⟩ := topo_seen H hk
  have hce := ceil_eval (b := blocksOf c r) (w := widthOf c r i d) (by omega) z3 (show quarterOf c r i d < _ by omega)
  have hdl : quarterOf c r i d / (32 * widthOf c r i d) ≤ quarterOf c r i d := Nat.div_le_self _ _
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (quarterOf c r i d / (32 * widthOf c r i d)), BitVec.ofNat 64 (quarterOf c r i d % (32 * widthOf c r i d)),
    BitVec.ofNat 64 (quarterOf c r i d), BitVec.ofNat 64 (quarterOf c r i d), BitVec.ofNat 64 (32 * widthOf c r i d), di, 0, addrOf topologyLabel]
  have hrs : ∀ n, (divT n).regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20)] := fun _ ↦ rfl
  have trunc : low .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 (quarterOf c r i d))) = low .W32 (BitVec.ofNat 64 (quarterOf c r i d)) := by simp [UnOp.apply, low, ext, Width.bits]
  have c32 := both32 (a := quarterOf c r i d) (b := 32 * widthOf c r i d) (by omega) (by omega)
  have fin : ∀ (S : SState) (st1 : MachineState) (w' : Width), Match ((divT j).envAt k (gh c vs) m) S st1.data → (S.reg .r14 = some (.lit 10293942005418276) ∧ S.reg .r15 = some (.var 19) ∧ S.reg .r12 = some (.var 20) ∧
      S.reg .r10 = some (.var 25) ∧ S.reg .rcx = some (.var 23) ∧ S.reg .rsi = some (.var 24) ∧ S.reg .rdx = some (.lit 0)) → reg st1.data .rdi = BitVec.ofNat 64 (tasksN c r) →
      low w' (reg st1.data .rax) = low w' (BitVec.ofNat 64 (quarterOf c r i d)) → (quarterOf c r i d < 2 ^ w'.bits ∧ 32 * widthOf c r i d < 2 ^ w'.bits) → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data →
      Stay c [] (P.blocks c.a.n ++ pv.block 1) m st1.data → PreDiv c r i X v σ' lines P d rk sp bytes pv w' (BitVec.ofNat 64 (quarterOf c r i d)) (BitVec.ofNat 64 (tasksN c r)) st1.data := by
    intro S st1 w' hM ⟨a1, a2, a3, a4, a5, a6, a7⟩ hdi hax hf k1 s1
    exact ⟨⟨h.at_.stay he H s1 k1, ⟨(hM.regs .r14 (.lit 10293942005418276) a1).trans (show BitVec.ofNat 64 10293942005418276 = _ from rfl), hM.regs .r15 (.var 19) a2, hM.regs .r12 (.var 20) a3⟩, hM.regs .r10 (.var 25) a4, hM.regs .rcx (.var 23) a5, hM.regs .rsi (.var 24) a6, hdi, hf⟩, (hM.regs .rdx (.lit 0) a7).trans (show BitVec.ofNat 64 0 = _ from rfl), hax⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine table_walk (A := divT 3851) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wDiv1 (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.rax, h.rdx, h.rcx, h.rsi, h.r10, h.rdi, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
    · have ec := hl.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BitVec.ofNat 64 _) (BitVec.ofNat 64 _)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at ec
      rw [c32, decide_eq_true_eq] at ec
      refine .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ?_ ?_ ec k1 s1⟩))
      · exact (hl.1.regs .rdi (.bin .sub .W64 (.bin .sub .W64 (.var 21) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0))) (by decide +kernel)).trans hce
      · rw [show reg st1.data .rax = _ from hl.1.regs .rax (.un .trunc .W32 (.var 24)) (by decide +kernel)]; exact trunc
    · refine .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ?_ (congrArg _ (hl.1.regs .rax (.var 24) (by decide +kernel))) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))
      exact (hl.1.regs .rdi (.bin .sub .W64 (.bin .sub .W64 (.var 21) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0))) (by decide +kernel)).trans hce
  · have ht := trunc32 (Nat.lt_of_le_of_lt hdl h.fits.1)
    have hdi : ∀ st1 : MachineState, reg st1.data .rdi = (Sym.bin .sub .W64 (.bin .sub .W64 (.un .trunc .W32 (.var 21)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0))).eval
        ((divT 4055).envAt k (gh c vs) m) → reg st1.data .rdi = BitVec.ofNat 64 (tasksN c r) := fun st1 e ↦ by
      refine e.trans (Eq.trans ?_ hce)
      show BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 _)) _) _ = _
      rw [ht]
      rfl
    refine table_walk (A := divT 4055) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wDiv1s (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.rax, h.rdx, h.rcx, h.rsi, h.r10, h.rdi, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
    · refine .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) (hdi st1 (hl.1.regs .rdi _ (by decide +kernel))) ?_ h.fits k1 s1⟩))
      rw [show reg st1.data .rax = _ from hl.1.regs .rax (.un .trunc .W32 (.var 24)) (by decide +kernel)]; exact trunc
    · exact .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) (hdi st1 (hl.1.regs .rdi _ (by decide +kernel))) (congrArg _ (hl.1.regs .rax (.var 24) (by decide +kernel))) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))

/-- The greater of RDI and `x`, as the code computes it. -/
@[expose] def maxE (x : Sym) (y : Nat := 26) : Sym := .ite (.and (.not (.cmp .ult .W64 (.var y) x)) (.not (.cmp .eq .W64 (.var y) x))) (.var y) x

omit [Host] in
theorem max_eval [Kraken.Labels] {env : Env} {x : Sym} {y : Nat} {n : BitVec 64} (h1 : env.vars y = n) (h2 : x.eval env = n) : (maxE x y).eval env = n := by
  simp only [maxE, Sym.eval, h1, h2, ite_self]

/-- **Between the last two divisions.** -/
theorem div_two (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {w : Width} {j : Nat} (hj : w = .W64 ∧ j = 4066 ∨ w = .W32 ∧ j = 4072) :
    Stretch k j (PostDiv c r i X v σ' lines P d rk sp bytes pv w (BitVec.ofNat 64 (quarterOf c r i d)) (BitVec.ofNat 64 (tasksN c r))) fun st ↦
      At k 4084 (PreDiv c r i X v σ' lines P d rk sp bytes pv .W64 (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 (tasksN c r))) st ∨
      At k 4090 (PreDiv c r i X v σ' lines P d rk sp bytes pv .W32 (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 (tasksN c r))) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.at_.held.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.at_.sizes he H
  have hw0 : widthOf c r i d ≤ quarterOf c r i d := Nat.le_mul_of_pos_left _ z2
  have hb0 : blocksOf c r ≤ quarterOf c r i d := Nat.le_mul_of_pos_right _ z3
  obtain ⟨t1, t2⟩ := topo_seen H hk
  have hce := ceil_eval (b := blocksOf c r) (w := widthOf c r i d) (by omega) z3 (show quarterOf c r i d < _ by omega)
  have hdl : quarterOf c r i d / (32 * widthOf c r i d) ≤ quarterOf c r i d := Nat.div_le_self _ _
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (quarterOf c r i d / (32 * widthOf c r i d)), BitVec.ofNat 64 (quarterOf c r i d % (32 * widthOf c r i d)),
    BitVec.ofNat 64 (quarterOf c r i d), BitVec.ofNat 64 (quarterOf c r i d), BitVec.ofNat 64 (32 * widthOf c r i d), BitVec.ofNat 64 (tasksN c r), 0, addrOf topologyLabel]
  have hrs : ∀ n, (divT n).regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20)] := fun _ ↦ rfl
  have trunc : low .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 (quarterOf c r i d))) = low .W32 (BitVec.ofNat 64 (quarterOf c r i d)) := by simp [UnOp.apply, low, ext, Width.bits]
  have c32 := both32 (a := quarterOf c r i d) (b := 32 * widthOf c r i d) (by omega) (by omega)
  have fin : ∀ (S : SState) (st1 : MachineState) (w' : Width), Match ((divT j).envAt k (gh c vs) m) S st1.data → (S.reg .r14 = some (.lit 10293942005418276) ∧ S.reg .r15 = some (.var 19) ∧ S.reg .r12 = some (.var 20) ∧
      S.reg .r10 = some (.var 25) ∧ S.reg .rcx = some (.var 23) ∧ S.reg .rdi = some (.var 26) ∧ S.reg .rdx = some (.lit 0)) → reg st1.data .rsi = BitVec.ofNat 64 (tasksN c r) →
      low w' (reg st1.data .rax) = low w' (BitVec.ofNat 64 (quarterOf c r i d)) → (quarterOf c r i d < 2 ^ w'.bits ∧ 32 * widthOf c r i d < 2 ^ w'.bits) → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data →
      Stay c [] (P.blocks c.a.n ++ pv.block 1) m st1.data → PreDiv c r i X v σ' lines P d rk sp bytes pv w' (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 (tasksN c r)) st1.data := by
    intro S st1 w' hM ⟨a1, a2, a3, a4, a5, a6, a7⟩ hdi hax hf k1 s1
    exact ⟨⟨h.at_.stay he H s1 k1, ⟨(hM.regs .r14 (.lit 10293942005418276) a1).trans (show BitVec.ofNat 64 10293942005418276 = _ from rfl), hM.regs .r15 (.var 19) a2, hM.regs .r12 (.var 20) a3⟩, hM.regs .r10 (.var 25) a4, hM.regs .rcx (.var 23) a5, hdi, hM.regs .rdi (.var 26) a6, hf⟩, (hM.regs .rdx (.lit 0) a7).trans (show BitVec.ofNat 64 0 = _ from rfl), hax⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine table_walk (A := divT 4066) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wDiv2 (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.rax, h.rdx, h.rcx, h.rsi, h.r10, h.rdi, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
    · have ec := hl.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BitVec.ofNat 64 _) (BitVec.ofNat 64 _)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at ec
      rw [c32, decide_eq_true_eq] at ec
      refine .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ?_ ?_ ec k1 s1⟩))
      · exact (hl.1.regs .rsi (maxE (.bin .sub .W64 (.bin .sub .W64 (.var 21) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0)))) (by decide +kernel)).trans (max_eval rfl hce)
      · rw [show reg st1.data .rax = _ from hl.1.regs .rax (.un .trunc .W32 (.var 23)) (by decide +kernel)]; exact trunc
    · refine .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ?_ (congrArg _ (hl.1.regs .rax (.var 23) (by decide +kernel))) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))
      exact (hl.1.regs .rsi (maxE (.bin .sub .W64 (.bin .sub .W64 (.var 21) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0)))) (by decide +kernel)).trans (max_eval rfl hce)
  · have ht := trunc32 (Nat.lt_of_le_of_lt hdl h.fits.1)
    have hdi : ∀ st1 : MachineState, reg st1.data .rsi = (maxE (.bin .sub .W64 (.bin .sub .W64 (.un .trunc .W32 (.var 21)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0)))).eval
        ((divT 4072).envAt k (gh c vs) m) → reg st1.data .rsi = BitVec.ofNat 64 (tasksN c r) := fun st1 e ↦ by
      refine e.trans (max_eval rfl (Eq.trans ?_ hce))
      show BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 _)) _) _ = _
      rw [ht]
      rfl
    refine table_walk (A := divT 4072) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wDiv2s (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.rax, h.rdx, h.rcx, h.rsi, h.r10, h.rdi, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
    · refine .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) (hdi st1 (hl.1.regs .rsi _ (by decide +kernel))) ?_ h.fits k1 s1⟩))
      rw [show reg st1.data .rax = _ from hl.1.regs .rax (.un .trunc .W32 (.var 23)) (by decide +kernel)]; exact trunc
    · exact .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) (hdi st1 (hl.1.regs .rsi _ (by decide +kernel))) (congrArg _ (hl.1.regs .rax (.var 23) (by decide +kernel))) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))


/-- **After the last division**: the count of the tasks, and the last words. -/
theorem div_last (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {w : Width} {j : Nat} (hj : w = .W64 ∧ j = 4085 ∨ w = .W32 ∧ j = 4091) :
    Stretch k j (PostDiv c r i X v σ' lines P d rk sp bytes pv w (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 (tasksN c r))) (At k 4109 (JobSet c r i X v σ' lines P d rk sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.at_.held.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.at_.sizes he H
  have hb0 : blocksOf c r ≤ quarterOf c r i d := Nat.le_mul_of_pos_right _ z3
  obtain ⟨t1, t2⟩ := topo_seen H hk
  have hce := ceil_eval (b := blocksOf c r) (w := widthOf c r i d) (by omega) z3 (show quarterOf c r i d < _ by omega)
  have hdl : quarterOf c r i d / (32 * widthOf c r i d) ≤ quarterOf c r i d := Nat.div_le_self _ _
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (quarterOf c r i d / (32 * widthOf c r i d)), BitVec.ofNat 64 (quarterOf c r i d % (32 * widthOf c r i d)),
    BitVec.ofNat 64 (quarterOf c r i d), BitVec.ofNat 64 (tasksN c r), BitVec.ofNat 64 (32 * widthOf c r i d), BitVec.ofNat 64 (tasksN c r), 0, addrOf topologyLabel]
  have hrs : ∀ n, (divT n).regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20)] := fun _ ↦ rfl
  have hlim : (heldClear [(1064, 1088), (1472, 1488)] && clearAll [(1064, 1088), (1472, 1488)] jobOs && clearAll [(1064, 1088), (1472, 1488)] laneOs && clear [(1064, 1088), (1472, 1488)] 1016 1) = true := by decide
  have fin : ∀ (lf : Leaf) (st1 : MachineState), lf.Holds ((divT j).envAt k (gh c vs) m) k st1 → (lf.S.reg .r14 = some (.lit 10293942005418276) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .r12 = some (.var 20)) →
      (hasWord (divT j) lf.S 0 1088 (.ptr 0 (1472 + 8 : Nat)) = true ∧ hasWord (divT j) lf.S 0 1480 (.ptr 0 (1488 + 8 : Nat)) = true ∧ hasWord (divT j) lf.S 0 1488 (.ptr 0 (1152 + 8 : Nat)) = true) →
      reg st1.data .r13 = BitVec.ofNat 64 (tasksN c r) → KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data → Stay c [(1064, 1088), (1472, 1488)] (P.blocks c.a.n ++ pv.block 1) m st1.data →
      JobSet c r i X v σ' lines P d rk sp bytes pv st1.data := by
    intro lf st1 hl ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h13 k1 s1
    have w := fun {o n : Nat} (hx : hasWord (divT j) lf.S 0 (o + 8) (.ptr 0 (n + 8 : Nat)) = true) ↦ (frame_ptr H (hrs j) (k := k) (st := ⟨m, st1.pc⟩) n) ▸ tmpl_word H (st := ⟨m, st1.pc⟩) (hrs j) hl hx
    exact ⟨h.at_.stay he H s1 k1 hlim, ⟨w (o := 1080) b1, w (o := 1472) b2, w (o := 1480) b3, trivial⟩, ⟨(hl.1.regs .r14 (.lit 10293942005418276) a1).trans (show BitVec.ofNat 64 10293942005418276 = _ from rfl), hl.1.regs .r15 (.var 19) a2, hl.1.regs .r12 (.var 20) a3⟩, h13⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine table_walk (A := divT 4085) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wDiv3 (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.rax, h.rdx, h.rcx, h.rsi, h.r10, h.rdi, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(1064, 1088), (1472, 1488)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl ⟨hl.2.2, fin _ st1 hl (by decide +kernel) (by decide +kernel) ?_ k1 s1⟩)⟩, trivial⟩
    exact (hl.1.regs .r13 (maxE (.bin .sub .W64 (.bin .sub .W64 (.var 21) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0))) 24) (by decide +kernel)).trans (max_eval rfl hce)
  · have ht := trunc32 (Nat.lt_of_le_of_lt hdl h.fits.1)
    refine table_walk (A := divT 4091) (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wDiv3s (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.rax, h.rdx, h.rcx, h.rsi, h.r10, h.rdi, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(1064, 1088), (1472, 1488)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl ⟨hl.2.2, fin _ st1 hl (by decide +kernel) (by decide +kernel) ?_ k1 s1⟩)⟩, trivial⟩
    refine (hl.1.regs .r13 (maxE (.bin .sub .W64 (.bin .sub .W64 (.un .trunc .W32 (.var 21)) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 22) (.lit 1)) (.lit 1) (.lit 0))) 24) (by decide +kernel)).trans (max_eval rfl (Eq.trans ?_ hce))
    show BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 _)) _) _ = _
    rw [ht]
    rfl


omit [Host] in
/-- A word of products and sums. -/
theorem natE (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) ∧ BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := ⟨(BitVec.ofNat_mul ..).symm, (BitVec.ofNat_add ..).symm⟩

omit [Host] in
theorem shlE (a : Nat) {n : Nat} (hn : n < 64) : BinOp.shl.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (a * 2 ^ n) := by
  rw [shl64 _ hn]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

omit [Host] in
theorem subE {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have h1 := (natE (a - b) b).2
  rw [Nat.sub_add_cancel h] at h1
  rw [← h1, BitVec.add_sub_cancel]

/-- The values that the walk of `jobT` leaves, by the offset of their word. -/
@[expose] def jobS : List (Nat × Sym) :=
  let w : Sym := (.bin .add .W64 (.bin .mul .W64 (.var 21) (.lit 2)) (.lit 1))
  let q : Sym := .bin .mul .W64 w (.var 22)
  let h : Sym := .bin .mul .W64 w (.var 23)
  let t : Sym := .bin .shl .W64 w (.lit 5)
  let z : Sym := .bin .shl .W64 q (.lit 6)
  let y : Sym := .bin .add .W64 z (.bin .mul .W64 z (.lit 2))
  let x : Sym := .bin .add .W64 (.var 28) (.bin .shl .W64 (.bin .add .W64 h (.bin .mul .W64 h (.lit 2))) (.lit 6))
  [(160, h), (1152, .var 28), (1160, t), (1168, q), (1176, .bin .add .W64 y (.var 28)), (1184, t), (1192, .bin .sub .W64 h q), (1200, x), (1208, t), (1216, q), (1224, .bin .add .W64 x y), (1232, t),
    (1240, .bin .sub .W64 (.bin .sub .W64 (.var 27) h) q), (1488, .ptr 0 (1808 + 8 : Nat)), (1496, .ptr 0 (1792 + 8 : Nat)), (1504, .ptr 0 (704 + 8 : Nat)), (1512, .var 29), (1520, .var 30),
    (1528, .ptr 0 (1016 + 8 : Nat)), (1792, .var 22), (1808, w)]

/-- The ranges that it writes. -/
@[expose] def jobL : List (Nat × Nat) := [(160, 168), (704, 896), (1152, 1248), (1488, 1536), (1792, 1800), (1808, 1816)]

/-- **From the start of the fold to the first division.** -/
theorem job_head (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3785 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ 4 ≤ varAt c.a r) fun st ↦
      At k 3850 (fun m ↦ ∃ X v di, PreDiv c r i X v σ' lines P d rk sp bytes pv .W64 (BitVec.ofNat 64 (quarterOf c r i d)) di m) st ∨
      At k 4054 (fun m ↦ ∃ X v di, PreDiv c r i X v σ' lines P d rk sp bytes pv .W32 (BitVec.ofNat 64 (quarterOf c r i d)) di m) st := by
  rintro m ⟨h, hm4⟩
  have H : HomeC c := he.home hS
  have hk := h.held.keptC H
  obtain ⟨-, -, hst⟩ := he.active h.held.words.lt h.held.run h.held.lt
  obtain ⟨X, hX⟩ := hst h.active
  obtain ⟨v, hv⟩ := h.held.buffer he (X := X) hX
  have hsz : ∀ m', JobAt c r i X v σ' lines P d rk sp bytes pv m' → _ := fun m' h ↦ h.sizes he H
  let b := blocksOf c r
  let w := widthOf c r i d
  have e16 : 2 ^ varAt c.a r = 16 * b := by
    obtain ⟨t, ht⟩ : 2 ^ 4 ∣ 2 ^ varAt c.a r := Nat.pow_dvd_pow 2 hm4
    show _ = 16 * (2 ^ varAt c.a r / 16)
    rw [ht]
    omega
  have hb0 : 0 < b := by have := Nat.pow_pos (n := varAt c.a r) (a := 2) (by decide); omega
  have hw0 : 0 < w := JobAt.width_pos
  have hV : stateVecs w (rowsAt c.a r) = 4 * (b * w) := by
    unfold stateVecs rowsAt
    rw [Nat.pow_succ, e16, show max 1 (16 * b * 2 / 8) = 4 * b by omega, Nat.mul_assoc]
  obtain ⟨⟨a1, -, a3, a4, a5, a6⟩, -⟩ := h.held.vecs he H hv (X := X) hX
  change stateVecs w _ ≤ _ at a1
  change UsizeAt _ _ (stateVecs w _) at a5
  rw [hV] at a1 a5
  have hwq : w ≤ b * w := Nat.le_mul_of_pos_left _ hb0
  obtain ⟨hT, -⟩ := h.held.table he
  obtain ⟨s1, s2⟩ := h.held.rec_seen H
  have gz : ∀ o j : Nat, gf c.m0 o + BitVec.ofNat 64 j = gf c.m0 (o + j) := fun o j ↦ (gf_add c.m0 o j).symm
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 (tabOf c.a r i d).form.groups.length, BitVec.ofNat 64 b, BitVec.ofNat 64 (2 * b), (F192.ofE rk).c0, (F192.ofE rk).c1,
    (F192.ofE rk).c2, BitVec.ofNat 64 (4 * (b * w)), v.1, P.eqr.1, BitVec.ofNat 64 (2 ^ varAt c.a r / 2), reg m .r13]
  have hrs : jobT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224)] := rfl
  have as : ∀ a b : Nat, off (off (recOf P i) a) b = recOf P i + BitVec.ofNat 64 (a + b) := fun a b ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have g96 : UsizeAt m.dmem (recOf P i + BitVec.ofNat 64 96) (tabOf c.a r i d).form.groups.length := by
    obtain ⟨⟨⟨_, _, _, x, -⟩, -⟩, -⟩ := hT.form.groups
    rw [off_off] at x
    rw [as] at x
    exact x
  let env := jobT.envAt k (gh c vs) m
  have e21 : env.vars 21 = BitVec.ofNat 64 (tabOf c.a r i d).form.groups.length := rfl
  have e22 : env.vars 22 = BitVec.ofNat 64 b := rfl
  have e23 : env.vars 23 = BitVec.ofNat 64 (2 * b) := rfl
  have e27 : env.vars 27 = BitVec.ofNat 64 (4 * (b * w)) := rfl
  have e28 : env.vars 28 = v.1 := rfl
  have hW : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 (tabOf c.a r i d).form.groups.length) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 w := by
    rw [mul64, add64, (natE _ _).1, (natE _ _).2]
    exact congrArg _ (show _ = 1 + 2 * _ by omega)
  have hA2 : BinOp.mul.apply .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 (2 * b)) = BitVec.ofNat 64 (2 * (b * w)) := by rw [mul64, (natE _ _).1, Nat.mul_comm w, Nat.mul_assoc]
  have hA1 : BinOp.mul.apply .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (b * w) := by rw [mul64, (natE _ _).1, Nat.mul_comm w]
  generalize hqq : b * w = q at *
  have hS : BinOp.sub.apply .W64 (BitVec.ofNat 64 (2 * q)) (BitVec.ofNat 64 q) = BitVec.ofNat 64 q := by rw [sub64, subE (by omega), show 2 * q - q = q by omega]
  have hR : BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (4 * q)) (BitVec.ofNat 64 (2 * q))) (BitVec.ofNat 64 q) = BitVec.ofNat 64 q := by
    rw [sub64, sub64, subE (by omega), subE (by omega), show 4 * q - 2 * q - q = q by omega]
  have h5 : BinOp.shl.apply .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * w) := by 
    rw [shlE _ (by decide)]
    exact congrArg _ (by omega)
  have hZ : BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 6)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 q) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (192 * (1 * q)) := by
    rw [shlE _ (by decide), mul64, add64, (natE _ _).1, (natE _ _).2]
    exact congrArg _ (by omega)
  have hX2 : BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 (2 * q)) (BinOp.mul.apply .W64 (BitVec.ofNat 64 (2 * q)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (192 * (2 * q)) := by
    rw [mul64, add64, (natE _ _).1, (natE _ _).2, shlE _ (by decide)]
    exact congrArg _ (by omega)
  have e29 : env.vars 29 = P.eqr.1 := rfl
  have e30 : env.vars 30 = BitVec.ofNat 64 (2 ^ varAt c.a r / 2) := rfl
  have hP1 : BinOp.add.apply .W64 (BitVec.ofNat 64 (192 * (1 * q))) v.1 = off v.1 (192 * (1 * q)) := by rw [add64, BitVec.add_comm]
  have hP2 : BinOp.add.apply .W64 v.1 (BitVec.ofNat 64 (192 * (2 * q))) = off v.1 (192 * (2 * q)) := add64 _ _
  have hP3 : BinOp.add.apply .W64 (off v.1 (192 * (2 * q))) (BitVec.ofNat 64 (192 * (1 * q))) = off v.1 (192 * (3 * q)) := by
    rw [add64]
    exact (off_off v.1 _ _).trans (congrArg _ (by omega))
  have hp' : ∀ n : Nat, (Sym.ptr 0 ((n + 8 : Nat) : Int)).eval env = gf c.m0 n := frame_ptr (k := k) (st := ⟨m, Host.addrOf 0⟩) H hrs
  have key : jobWs c P v.1 b w (2 ^ varAt c.a r / 2) = jobS.map fun p ↦ (p.1, p.2.eval env) := by
    simp only [jobWs, jobS, List.map_cons, List.map_nil, hqq, hp']
    simp only [Sym.eval, e21, e22, e23, e27, e28, e29, e30, hW, hA2, hA1, hS, hR, h5, hZ, hX2, hP1, hP2, hP3]
  have fin : ∀ (lf : Leaf) (st1 : MachineState) (w' : Width), lf.Holds env k st1 → (lf.S.reg .r14 = some (.lit 10293942005418276) ∧ lf.S.reg .r15 = some (.ptr 1 0) ∧ lf.S.reg .r12 = some (.var 20)) →
      (lf.S.reg .r10 = jobS[2]?.map (·.2) ∧ lf.S.reg .rcx = jobS[12]?.map (·.2) ∧ lf.S.reg .rsi = jobS[6]?.map (·.2) ∧ lf.S.reg .rdx = some (.lit 0) ∧ lf.S.reg .rax = jobS[3]?.map (·.2)) →
      (jobS.all fun p ↦ hasWord jobT lf.S 0 (p.1 + 8) p.2) = true → ((List.range 24).all fun j ↦ hasWord jobT lf.S 0 (704 + 8 * j + 8) (.var (24 + j / 4 % 3))) = true → (q < 2 ^ w'.bits ∧ 32 * w < 2 ^ w'.bits) →
      KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) st1.data → Stay c jobL (P.blocks c.a.n ++ pv.block 1) m st1.data →
      ∃ X v di, PreDiv c r i X v σ' lines P d rk sp bytes pv w' (BitVec.ofNat 64 (quarterOf c r i d)) di st1.data := by
    intro lf st1 w' hl ⟨a1, a2, a3⟩ ⟨b1, b2, b3, b4, b5⟩ hw1 hw2 hf k1 s1
    have hel : ∀ {j : Nat} {o : Nat} {x : BitVec 64} {g : Reg64}, (jobWs c P v.1 b w (2 ^ varAt c.a r / 2))[j]? = some (o, x) → lf.S.reg g = jobS[j]?.map (·.2) → reg st1.data g = x := fun {j o x g} h1 h2 ↦ by
      rw [key, List.getElem?_map] at h1
      obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp h1
      rw [hp] at h2
      exact (hl.1.regs g _ h2).trans (Prod.mk.inj e).2
    have hb1 := s1.frame.byte (o := 1016) (n := 1) (i := 0) (by decide) (by decide) Nat.one_pos
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb1
    refine ⟨X, v, _, ⟨⟨h.held.stay he H s1 k1 (by decide), hm4, h.active, hX, hv, ?_, ?_, hb1.trans h.byte⟩, ⟨(hl.1.regs .r14 (.lit 10293942005418276) a1).trans (show BitVec.ofNat 64 10293942005418276 = _ from rfl),
      (hl.1.regs .r15 (.ptr 1 0) a2).trans (add_ofInt_zero _), hl.1.regs .r12 (.var 20) a3⟩, hel (j := 2) rfl b1, (hel (j := 12) rfl b2), (hel (j := 6) rfl b3), rfl, by
        show b * w < _ ∧ _; rw [hqq]; exact hf⟩, (hl.1.regs .rdx (.lit 0) b4).trans (show BitVec.ofNat 64 0 = _ from rfl), congrArg _ ((hel (j := 3) rfl b5))⟩
    · show WordsIn c (jobWs c P v.1 b w _) _
      rw [key]
      exact allOf_mk fun _ hp ↦ let ⟨p, hp, e⟩ := List.mem_map.mp hp; e ▸ tmpl_word (st := ⟨m, st1.pc⟩) H hrs hl (List.all_eq_true.mp hw1 p hp)
    · refine allOf_mk fun _ hp ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have := tmpl_word (st := ⟨m, st1.pc⟩) H hrs hl (List.all_eq_true.mp hw2 j hj)
      have hj3 : j / 4 % 3 < 3 := Nat.mod_lt _ (by decide)
      have e : ∀ t < 3, (Sym.var (24 + t)).eval env = limb (F192.ofE rk) t := fun t ht ↦ by interval_cases t <;> rfl
      rw [show (jobT.envAt k (gh c vs) m) = env from rfl, e _ hj3] at this
      exact this
  have c32 := both32 (a := q) (b := 32 * w) (by omega) (by omega)
  obtain ⟨ch0, ch1, ch2⟩ := h.chal
  have no : ∀ {x y : Nat}, CmpOp.ult.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true → x < 2 ^ 64 → y < 2 ^ 64 → y ≤ x → False := fun h h1 h2 h3 ↦ by
    rw [ult64, ofNat_word h1, ofNat_word h2, decide_eq_true_eq] at h
    omega
  refine table_walk (st := ⟨m, _⟩) H hk h.held.rounds.body.rbp hp wJob hrs ⟨s1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15.trans (add_ofInt_zero _).symm, h.regs.r12, h.r8, h.r9, rfl, trivial⟩
    ⟨.ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt g96), frame_in H hrs (.ofNat h.held.bind.blocks.1), frame_in H hrs (.ofNat h.held.bind.blocks.2), frame_in H hrs (.of ch0 rfl), frame_in H hrs (.of (gz 976 8 ▸ ch1) rfl),
      frame_in H hrs (.of (gz 976 16 ▸ ch2) rfl), .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt (hqq ▸ a5)), .of (ProverAsm.Bus.X64.wordAt_of_usizeAt a4) rfl, trivial⟩ trivial trivial (fun _ h ↦ by cases h)
    (bs := [(704, 32), (736, 32), (768, 32), (800, 32), (832, 32), (864, 32)]) rfl (by decide) ⟨rfl, rfl, rfl, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨0, jobL, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩, ⟨0, jobL, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩, ⟨0, jobL, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩,
      ⟨8, jobL, depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, jobL, depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
  all_goals have ec := hl.2.1.1
  · simp only [SBool.eval, Sym.eval, e21, e23, e27, hW, hA2, show (jobT.envAt k (gh c vs) m) = env from rfl] at ec
    exact (no ec (by omega) (by omega) (by omega)).elim
  · simp only [SBool.eval, Sym.eval, e21, e22, e23, hW, hA2, hA1, show (jobT.envAt k (gh c vs) m) = env from rfl] at ec
    exact (no ec (by omega) (by omega) (by omega)).elim
  · have hS2 : BinOp.sub.apply .W64 (BitVec.ofNat 64 (4 * q)) (BitVec.ofNat 64 (2 * q)) = BitVec.ofNat 64 (2 * q) := by rw [sub64, subE (by omega), show 4 * q - 2 * q = 2 * q by omega]
    simp only [SBool.eval, Sym.eval, e21, e22, e23, e27, hW, hA2, hA1, hS2, show (jobT.envAt k (gh c vs) m) = env from rfl] at ec
    exact (no ec (by omega) (by omega) (by omega)).elim
  · simp only [SBool.eval, Sym.eval, e21, e22, hW, hA1, h5, c32, show (jobT.envAt k (gh c vs) m) = env from rfl, decide_eq_true_eq] at ec
    exact .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 .W32 hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ec k1 s1⟩))
  · exact .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 .W64 hl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))

omit [Host] in
theorem div64_at : tableCode[3850]? = some (divDir .W64 .r10) ∧ tableCode[4065]? = some (divDir .W64 .r10) ∧ tableCode[4084]? = some (divDir .W64 .r10) := by decide +kernel
omit [Host] in
theorem div32_at : tableCode[4054]? = some (divDir .W32 .r10) ∧ tableCode[4071]? = some (divDir .W32 .r10) ∧ tableCode[4090]? = some (divDir .W32 .r10) := by decide +kernel

/-- **The job's words** (3785 to 4109). -/
public theorem job_words (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 3785 (fun m ↦ Ready c r i σ' lines P d rk sp bytes pv m ∧ 4 ≤ varAt c.a r) (At k 4109 fun m ↦ ∃ X v, JobSet c r i X v σ' lines P d rk sp bytes pv m) := by
  have t3 : ∀ {X v} {w : Width} {j : Nat}, (w = .W64 ∧ j = 4084 ∨ w = .W32 ∧ j = 4090) → Stretch k j (PreDiv c r i X v σ' lines P d rk sp bytes pv w (BitVec.ofNat 64 (tasksN c r)) (BitVec.ofNat 64 (tasksN c r)))
      (At k 4109 fun m ↦ ∃ X v, JobSet c r i X v σ' lines P d rk sp bytes pv m) := fun {X v w j} hj ↦ by
    have last := fun {w j} hj ↦ stretch_then (div_last (X := X) (v := v) he hp hS (w := w) (j := j) hj) fun st h ↦ stretch_end (R := At k 4109 fun m ↦ ∃ X v, JobSet c r i X v σ' lines P d rk sp bytes pv m) ⟨h.1, X, v, h.2⟩
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact stretch_then (div_st he hp hS (.inr rfl) div64_at.2.2) fun st h ↦ from_at (last (.inl ⟨rfl, rfl⟩)) h
    · exact stretch_then (div_st he hp hS (.inl rfl) div32_at.2.2) fun st h ↦ from_at (last (.inr ⟨rfl, rfl⟩)) h
  have t2 : ∀ {X v} {w : Width} {j : Nat}, (w = .W64 ∧ j = 4065 ∨ w = .W32 ∧ j = 4071) → Stretch k j (PreDiv c r i X v σ' lines P d rk sp bytes pv w (BitVec.ofNat 64 (quarterOf c r i d)) (BitVec.ofNat 64 (tasksN c r)))
      (At k 4109 fun m ↦ ∃ X v, JobSet c r i X v σ' lines P d rk sp bytes pv m) := fun {X v w j} hj ↦ by
    have two := fun {w j} hj ↦ stretch_then (div_two (X := X) (v := v) he hp hS (w := w) (j := j) hj) fun st h ↦ h.elim (from_at (t3 (.inl ⟨rfl, rfl⟩))) (from_at (t3 (.inr ⟨rfl, rfl⟩)))
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact stretch_then (div_st he hp hS (.inr rfl) div64_at.2.1) fun st h ↦ from_at (two (.inl ⟨rfl, rfl⟩)) h
    · exact stretch_then (div_st he hp hS (.inl rfl) div32_at.2.1) fun st h ↦ from_at (two (.inr ⟨rfl, rfl⟩)) h
  refine stretch_then (job_head he hp hS) fun st h ↦ ?_
  rcases h with ⟨hpc, X, v, di, h⟩ | ⟨hpc, X, v, di, h⟩
  · exact from_at (stretch_then (div_st he hp hS (.inr rfl) div64_at.1) fun st h ↦ from_at (stretch_then (div_one he hp hS (.inl ⟨rfl, rfl⟩)) fun st h ↦ h.elim (from_at (t2 (.inl ⟨rfl, rfl⟩))) (from_at (t2 (.inr ⟨rfl, rfl⟩)))) h) ⟨hpc, h⟩
  · exact from_at (stretch_then (div_st he hp hS (.inl rfl) div32_at.1) fun st h ↦ from_at (stretch_then (div_one he hp hS (.inr ⟨rfl, rfl⟩)) fun st h ↦ h.elim (from_at (t2 (.inl ⟨rfl, rfl⟩))) (from_at (t2 (.inr ⟨rfl, rfl⟩)))) h) ⟨hpc, h⟩

end

end

#guard_axioms job_words

end ProverAsm.Bus.X64.Table.Prove.Bind
